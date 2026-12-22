module

public import Packing.LightCases

/-! # Theorem B from the three remaining inputs of Section 11 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Flux Graph

/-- Global induction needs local bounds only at these critical radii. -/
structure CaseInputs : Prop where
  light : ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X, ¬ (closedBall (site X i) R ⊆ parallel X r) →
    12-kappa X (site X i) ≤ 7 →
    DirectInputs X (site X i) r ∧ MultiInputs X (site X i) r
  heavy : ∀ (X : Finset Space), UnitSet X → 8 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X, ¬ (closedBall (site X i) R ⊆ parallel X r) →
    7 < 12-kappa X (site X i) → 12-kappa X (site X i) ≤ 11 →
    B.p X.card ≤ Q X r (site X i) (neighbours X (site X i)) + Sector.bonus X (site X i)

theorem heavy_card {X : Finset Space} {p : Space} (hx : UnitSet X)
    (hp : p ∈ X) (hm : 7 ≤ 12-kappa X p) : 8 ≤ X.card := by
  have ht : (weighted X p).card ≤ (X.erase p).card := card_le_card (filter_subset ..)
  rw [card_erase_of_mem hp] at ht
  have hh := (Two.weight_bounds hx hp (Finset.Subset.refl (weighted X p))).2
  rw [total_weight] at hh
  have hd : 7 ≤ (weighted X p).card := by exact_mod_cast hm.trans hh
  omega

theorem CaseInputs.angular (D : CaseInputs) (hw : WeightedKissing) : AngularFlux := by
  intro X hx hn hd r hr i hi hb
  have hp := site_mem i
  have hl := (B.threshold_above_star (by omega) hr).le
  have hu := (B.radius_four hn hr).le
  rcases le_or_gt (12-kappa X (site X i)) 7 with hm|hm
  · obtain ⟨ha,ht⟩ := D.light X hx hn hd r hr i hi hb hm
    refine ⟨fun _ => direct_zero hx hp hl hu ha (ht.pay hx hp hn hr (B.target_bounds _).1),?_⟩
    intro j hj
    have he : site X j ≠ site X i := by
      intro h
      have he : j = i := X.equivFin.symm.injective (Subtype.ext h)
      exact hi (he ▸ hj)
    exact direct_deep hx hp (site_mem j) he (deep_balls hw hx j hj) hn hr ha
      (ht.pay hx hp hn hr (min_le_left ..))
  have h₁ : 12-kappa X (site X i) ≤ 11 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,by linarith⟩)
  have hh := D.heavy X hx (heavy_card hx hp hm.le) hd r hr i hi hb hm h₁
  exact ⟨fun _ => .inr ⟨hm.le,h₁,(B.target_bounds _).1.trans hh⟩,
    fun _ _ => .inr ⟨hm.le,h₁,(min_le_left ..).trans hh⟩⟩

theorem sausage_of_cases (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (D : CaseInputs) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/√2 < volume.real (parallel X r) :=
  sausage_of_angular hw hs (D.angular hw) hx hne hr

end Liu.Link
