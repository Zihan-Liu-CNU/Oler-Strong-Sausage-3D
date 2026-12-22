module

public import Packing.ChamberMove
public import Packing.SiteCriterion

/-!
# Applications of the two upstream estimates

The declaration from_prior uses the original upstream types. Complete supplies both inputs from
Full.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link
open Oler Oler.Local Real MeasureTheory

structure Results : Prop where
  laws : ∀ {X : Finset Space} (hx : UnitSet X), (actual X hx).Laws
  balls : ∀ {X : Finset Space}, UnitSet X → DeepBalls X
  large : ∀ {X : Finset Space}, UnitSet X → X.Nonempty → ∀ {r : ℝ}, R ≤ r →
    (X.card:ℝ)/√2 < volume.real (parallel X r)
  polytope : ∀ K, Body K → Polytope K → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t
  linear : ∀ {r s : ℝ}, Fold.Family r s → ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K →
    Roundness r s K → ∀ t : ℝ, 1 ≤ t → (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t
  flat : ∀ {r s : ℝ}, 0 < r → r < s → Fold.Flat.Construction r s →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t
  sausage : LocalFlux → ∀ {X : Finset Space}, UnitSet X → X.Nonempty →
    ∀ {r : ℝ}, 0 < r →
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r)

  angular : AngularFlux → ∀ {X : Finset Space}, UnitSet X → X.Nonempty →
    ∀ {r : ℝ}, 0 < r →
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r)

  sites : SiteCriterion → ∀ {X : Finset Space}, UnitSet X → X.Nonempty →
    ∀ {r : ℝ}, 0 < r →
      B.chain X.card r ≤ volume.real (parallel X r) ∨
        (X.card:ℝ)/√2 < volume.real (parallel X r)

theorem from_prior (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) : Results where
  laws := mesh_laws hw hs
  balls := deep_balls hw
  large := parallel_lower hw hs
  polytope := (theorem11_iff_max.mp (Power.of_scores hw hs)).2.2
  linear := Fold.linear
  flat := Fold.Flat.linear
  sausage f := Liu.Link.sausage hw hs f
  angular h := sausage_of_angular hw hs h
  sites h := sausage_of_sites hw hs h

end Liu.Link
