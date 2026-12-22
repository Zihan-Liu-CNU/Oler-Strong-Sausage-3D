module

public import Packing

/-! Intermediate versions of (1.1) and (1.2) with the remaining hypotheses as explicit parameters. -/
@[expose] public section
noncomputable section
open scoped Pointwise
open Oler MeasureTheory Real Metric
namespace Liu.Paper

theorem body_of_sandwich {r s : ℝ} (hr : 0 < r) {K : Set Space}
    (hk : IsCompact K) (hc : Convex ℝ K) (h : ∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) :
    Body K := by
  obtain ⟨x,hx,_⟩ := h
  exact ⟨hk,hc,x,interior_maximal (ball_subset_closedBall.trans hx) isOpen_ball (mem_ball_self hr)⟩

theorem unit_of_dist {X : Finset Space}
    (h : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) : UnitSet X := by
  intro p hp q hq hn
  have hd := h p hp q hq hn
  rw [dist_eq_norm] at hd
  nlinarith

/-- Earlier entry point for the window construction. -/
theorem formula_1_1_windows {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (windows : Fold.Flat.Construction r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Flat.linear hr hrs windows
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

/-- Equation (1.1) with the window comparison criterion as a parameter. -/
theorem formula_1_1 {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Rim.Matching hr hrs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Rim.linear hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

theorem formula_1_1_local (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Align.Criterion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.linear hw hs hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

theorem formula_1_1_rooms (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Align.GeometricCriterion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.from_rooms hw hs hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

theorem formula_1_1_regular (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Align.RegularCriterion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.from_regular hw hs hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

theorem formula_1_1_shells (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Align.ShellCriterion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.from_shells hw hs hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

theorem formula_1_1_diagonals (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (m : Fold.Align.DiagonalCriterion) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.from_diagonals hw hs hr hrs m
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

/-- Equation (1.1) with the same two upstream inputs as Theorem B. -/
theorem formula_1_1_layers (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t := by
  obtain ⟨C,hC,h⟩ := Fold.Align.layer_estimate hw hs hr hrs
  exact ⟨C,hC,fun K hk hc hf => h K (body_of_sandwich hr hk hc hf) hf⟩

/-- Equation (1.2) from the two upstream inputs. -/
theorem formula_1_2 (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {X : Finset Space} (hne : X.Nonempty)
    (hx : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) {r : ℝ} (hr : 0 < r) :
    let W := volume.real (convexHull ℝ (X : Set Space) + closedBall 0 r)
    π*r^2*((X.card:ℝ)-1+4*r/3) ≤ W ∨ (X.card:ℝ)/√2 < W :=
  Link.prior_B hw hs hne hx hr

#print Fold.Align.Probe
#print Fold.Align.Exact
#print Fold.Align.Covered
#print Fold.Align.Twelve
#print Fold.Align.Crowded
#print Fold.Align.LocalLaw
#print Fold.Align.Criterion
#print Fold.Align.Section
#print Fold.Align.Track
#print Fold.Align.Rooms
#print Fold.Align.Plan
#print Fold.Align.RoomLaw
#print Fold.Align.GeometricCriterion
#print Fold.Align.MetricCell
#print Fold.Align.Clique
#print Fold.Align.RegularBlock
#print Fold.Align.regularCover
#print Fold.Align.RegularCriterion
#print Fold.Align.LinkedShell
#print Fold.Align.BlockedPoint
#print Fold.Align.ShellData
#print Fold.Align.Profiles
#print Fold.Align.SparseEdges
#print Fold.Align.Surrounds
#print Fold.Align.Supports
#print Fold.Align.MutuallyTouching
#print Fold.Align.MirrorPair
#print Fold.Align.MirrorLaw
#print Fold.Align.Candidates
#print Fold.Align.ShellCriterion
#print Fold.Align.shared
#print Fold.Align.LongPair
#print Fold.Align.DiagonalLaw
#print Fold.Align.DiagonalCriterion
#print Fold.Rim.Clean
#print Fold.Rim.Matching
#check formula_1_1_windows
#check formula_1_1
#check formula_1_1_local
#check formula_1_1_rooms
#print axioms formula_1_1_local
#print axioms formula_1_1_rooms
#check formula_1_1_regular
#print axioms formula_1_1_regular
#check formula_1_1_shells
#print axioms formula_1_1_shells
#check formula_1_1_diagonals
#print axioms formula_1_1_diagonals
#check formula_1_2
#print axioms formula_1_1
#print axioms formula_1_2

end Liu.Paper

#print Liu.Link.TheoremA
#print Liu.Link.TheoremB
#check Liu.Link.prior_AB
#print axioms Liu.Link.prior_AB
#check Liu.Paper.formula_1_1_layers
#print axioms Liu.Paper.formula_1_1_layers
#print Liu.Fold.Align.FirstLayer
#print Liu.Fold.Align.HasDisk
#check Liu.Fold.Align.layer_estimate
