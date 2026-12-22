module

public import Packing.IsoPrimitive

/-! # Geometric and real-valued checks for Theorem B -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Layers

/--
Two remaining checks at nondeep sites in critical configurations. Light weights use the direct,
one-component and two-component cases. Heavy weights use the connected and split cases.
-/
def SiteCriterion : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X,
      ¬ (closedBall (site X i) R ⊆ parallel X r) →
      (12-kappa X (site X i) ≤ 7 → LightTest X (site X i) r) ∧
      (8 ≤ X.card → 7 < 12-kappa X (site X i) → 12-kappa X (site X i) ≤ 11 →
        HeavyTest X (site X i) r)

theorem SiteCriterion.cases (h : SiteCriterion) : CaseInputs where
  light X hx hn hd r hr i hi hb hm := by
    have ht := (h X hx hn hd r hr i hi hb).1 hm
    exact ⟨ht.direct,ht.multi hx (site_mem i) hn hr⟩
  heavy X hx hn hd r hr i hi hb hm hm' :=
    ((h X hx (by omega) hd r hr i hi hb).2 hn hm hm').pay hx (site_mem i) hn hr

theorem SiteCriterion.angular (h : SiteCriterion) (hw : WeightedKissing) :
    AngularFlux := h.cases.angular hw

theorem sausage_of_sites (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (h : SiteCriterion) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  sausage_of_cases hw hs h.cases hx hne hr

end Liu.Link
