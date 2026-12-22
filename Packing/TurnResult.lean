module

public import Packing.TurnBending
public import Packing.SphereResult

/-! # The strong sausage bound from the two upstream estimates. Complete supplies the full instance. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace Liu.Link
open Oler Real MeasureTheory Metric

theorem parallel_law : Layers.ParallelLaw := parallel_of_bending Bend.bending

theorem Results.theoremB (H : Results)
    {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  H.bending Bend.bending hx hne hr

/-- Equation (1.2) with the strict inequality in the second branch. -/
def TheoremB : Prop :=
  ∀ {X : Finset Space}, X.Nonempty →
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) → ∀ {r : ℝ}, 0 < r →
    let W := volume.real (convexHull ℝ (X : Set Space) + closedBall 0 r)
    π*r^2*((X.card:ℝ)-1+4*r/3) ≤ W ∨ (X.card:ℝ)/√2 < W

theorem Results.paperB (H : Results) : TheoremB := by
  intro X hne hx r hr
  refine H.theoremB ?_ hne hr
  intro p hp q hq hn
  have hd := hx p hp q hq hn
  rw [dist_eq_norm] at hd
  nlinarith

theorem prior_B (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) : TheoremB :=
  (from_prior hw hs).paperB

end Liu.Link
