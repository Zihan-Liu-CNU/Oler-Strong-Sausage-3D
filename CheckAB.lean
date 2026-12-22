import Complete

open Oler MeasureTheory Real Metric
open scoped Pointwise

example {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Space, IsCompact K → Convex ℝ K →
      (∃ x, closedBall x r ⊆ K ∧ K ⊆ closedBall x s) →
      ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
        √2 * volume.real K * t^3 + (surfaceMeasure K).real Set.univ / √3 * t^2 + C*t :=
  Liu.Link.both.1 hr hrs

example {X : Finset Space} (hne : X.Nonempty)
    (hx : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) {r : ℝ} (hr : 0 < r) :
    let W := volume.real (convexHull ℝ (X : Set Space) + closedBall 0 r)
    π*r^2*((X.card:ℝ)-1+4*r/3) ≤ W ∨ (X.card:ℝ)/√2 < W :=
  Liu.Link.both.2 hne hx hr

#check Liu.Link.both
#print axioms Liu.Paper.linear_oler
#print axioms Liu.Paper.strong_sausage
