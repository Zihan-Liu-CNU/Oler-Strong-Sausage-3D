module

public import Packing.ChamberAngles
public import Packing.TriangleUnion

/-! # Geometric inputs from the upstream results, with numerical checks at the final step. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Layers Flux

/-- Flux integrals at two heights. -/
structure FluxData (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  low : 12-kappa X p ≤ 7 → ∀ V, Bridged X p V → Singletons X p V →
    BoundaryFlux X p V r 0.521 (perimeter V angle₀)
  quarter : 12-kappa X p ≤ 7 → ∀ V, Bridged X p V → ¬ Singletons X p V →
    High X p V r (perimeter V (π/4))
  heavy : 8 ≤ X.card → 7 < 12-kappa X p → 12-kappa X p ≤ 11 →
    High X p (neighbours X p) r (perimeter (neighbours X p) (π/4))

/-- Keep the same range of configurations as in the induction. -/
def CriticalFlux : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X,
      ¬ (closedBall (site X i) R ⊆ parallel X r) → FluxData X (site X i) r

def NorthCriterion : Prop :=
  ∀ (X : Finset Space), UnitSet X → 8 ≤ X.card →
    ∀ i ∉ deep X, 7 < 12-kappa X (site X i) → 12-kappa X (site X i) ≤ 11 →
      (pieces (neighbours X (site X i)) (π/4)).card = 1 → Triangle.NorthCover X (site X i)

theorem from_flux_and_north (f : CriticalFlux) (g : NorthCriterion) : BoundaryCriterion := by
  intro X hx hn hd r hr i hi hb
  have h := f X hx hn hd r hr i hi hb
  exact ⟨h.low,h.quarter,h.heavy,fun n hl hu hc =>
    (g X hx n i hi hl hu hc).refined hx (site_mem i)⟩

theorem Results.boundary (H : Results) (v : ParallelLaw) (f : CriticalFlux)
    (g : NorthCriterion) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  H.sites ((from_flux_and_north f g).geometry v).sites hx hne hr

end Liu.Link
