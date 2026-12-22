module

public import Packing.LayerConclude
public import Packing.TurnResult

/-! # Both main inequalities from the two upstream local estimates -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace Liu.Link
open Oler MeasureTheory Real Metric

/-- For fixed radii the linear remainder constant is uniform in the convex body and scale. -/
def TheoremA : Prop :=
  ∀ {r s : ℝ}, 0 < r → r < s →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t

theorem prior_A (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) : TheoremA := by
  intro r s hr hrs
  obtain ⟨C,hC,h⟩ := Fold.Align.layer_estimate hw hs hr hrs
  refine ⟨C,hC,fun K hk hc hf => h K ?_ hf⟩
  obtain ⟨x,hx,_⟩ := hf
  exact ⟨hk,hc,x,interior_maximal (ball_subset_closedBall.trans hx) isOpen_ball (mem_ball_self hr)⟩

theorem prior_AB (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) :
    TheoremA ∧ TheoremB :=
  ⟨prior_A hw hs,prior_B hw hs⟩

end Liu.Link
