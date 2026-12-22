module

public import Packing.Three
public import Packing.Interior
public import Packing.Isoperimetry

/-!
# Theorem B from short-edge estimates

LocalFlux records the required estimate at nondeep sites. The configuration determines all scores
and volumes.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace Liu.Link
open Oler Oler.Local MeasureTheory Real Metric Finset Sector

/-- Equation (11.1) at the threshold radius uses only the nearest deep site when one exists. -/
def LocalFlux : Prop :=
  ∀ (X : Finset Space) (hx : UnitSet X), 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ a, B.Threshold X.card a → ∀ i ∉ deep X, ¬ (closedBall (site X i) R ⊆ parallel X a) →
      (deep X = ∅ → 0 ≤ localScore hx a i) ∧
      ((deep X).Nonempty → ∃ j ∈ deep X,
        (∀ k ∈ deep X, dist (site X i) (site X j) ≤ dist (site X i) (site X k)) ∧
        min (B.p X.card) (0.062/dist (site X i) (site X j)) ≤ localScore hx a i)

variable {X : Finset Space} {a : ℝ}

/-- The deep subset is proper since thickening the entire hull would strictly increase its volume. -/
theorem proper_core (hne : X.Nonempty) (h : DeepBalls X) : (core X).card < X.card := by
  have sub : core X ⊆ X := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact site_mem i
  by_contra! hh
  have he := eq_of_subset_of_card_le sub hh
  have hv := core_thickening h (show (0:ℝ) ≤ 1 by norm_num)
  rw [he,add_comm (1/2:ℝ)] at hv
  obtain ⟨hw,hc⟩ := B.cubeRoot_spec (show 0 ≤ mass X 1 from
    mul_nonneg B.rho_pos.le measureReal_nonneg)
  have hu := (grow brunn hne zero_le_one (show (0:ℝ) ≤ 1/2 by norm_num) hw hc.le).trans hv
  have hu := hu.trans_eq hc.symm
  have h₀ := (pow_le_pow_iff_left₀ (by positivity) hw (by decide : 3 ≠ 0)).mp hu
  linarith

theorem site_dist {i j : Fin X.card} (hi : i ∉ deep X) (hj : j ∈ deep X) :
    0 < dist (site X i) (site X j) :=
  dist_pos.mpr (Lens.distinct (fun h => hi (h.symm ▸ hj)))

theorem close_payment {d : ℝ} (hd : 0 < d) (hu : d < 2*R) (n : ℕ) :
    B.p n ≤ min (B.p n) (0.062/d) := by
  have hl : d < 2 := by unfold R at hu; linarith [rho_bounds.2]
  exact le_min le_rfl ((B.target_bounds n).2.trans ((le_div_iff₀ hd).mpr (by linarith)))

def built (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (f : LocalFlux) (hx : UnitSet X)
    (hn : 4 ≤ X.card) (ha : B.Threshold X.card a)
    (hdia : ∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1)
    (hc : (deep X).Nonempty → Critical (core X)) : NewEstimates X hx a := by
  have hne := card_pos.mp (show 0 < X.card by omega)
  have hl := mesh_laws hw hs hx
  have hr := B.threshold_above_star (show 1 ≤ X.card by omega) ha
  have hu : a < 3/4 := by linarith [B.radius_four hn ha]
  have hloc (i : Fin X.card) (hi : i ∉ deep X) :
      0 ≤ localScore hx a i ∧ ∀ j ∈ deep X,
        min (B.p X.card) (0.062/dist (site X i) (site X j)) ≤ localScore hx a i := by
    by_cases hu : closedBall (site X i) R ⊆ parallel X a
    · have hp := interior_score hx hl hn ha hi hu
      exact ⟨(B.target_bounds _).1.trans hp,fun _ _ => (min_le_left _ _).trans hp⟩
    obtain ⟨he,hp⟩ := f X hx hn hdia a ha i hi hu
    rcases (deep X).eq_empty_or_nonempty with hz|hd
    · exact ⟨he hz,fun _ hj => by simp [hz] at hj⟩
    obtain ⟨j,hj,hmin,hh⟩ := hp hd
    refine ⟨(le_min (B.target_bounds _).1 (div_nonneg (by norm_num) dist_nonneg)).trans hh,
      fun k hk => ?_⟩
    exact (min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num)
      (site_dist hi hj) (hmin k hk))).trans hh
  refine {
    Q := (distribution hx a).score
    area := Cells.exposedArea X
    area_nonneg := fun _ _ => Cells.area_nonneg _
    cells := ?_
    ordinary := fun i hi => (hloc i hi).1.trans (retain_le hx hl hr.le i)
    close := ?_
    inside := fun h _ hi => deep_score hx hl h hr.le hu.le hi
    admissible := fun h hd bad => (admissible_bound brunn h hd (hc hd) hr.le bad).le
    far := ?_
    surface := Cells.two_layers hx hw }
  · intro law
    have h₁ := (distribution hx a).threshold law hne ha
    have h₂ := scalar (actual X hx)
    unfold mass at h₁
    rw [normalization.1,normalization.2.2.1] at h₂
    rw [normalization.1] at h₁
    linarith only [h₁,h₂]
  · intro i hi
    obtain ⟨hi,j,hj,hd⟩ := (mem_filter.mp hi).2
    exact (close_payment (site_dist hi hj) hd X.card).trans
      (((hloc i hi).2 j hj).trans (retain_le hx hl hr.le i))
  · intro h hd bad _ i hi
    obtain ⟨j,hj⟩ := hd
    have hb := diameter_bound brunn hne h ⟨j,hj⟩ (hc ⟨j,hj⟩) hr.le bad
      (subset_convexHull ℝ (X:Set Space) (site_mem i))
      (subset_convexHull ℝ (X:Set Space) (site_mem j))
    exact (min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (site_dist hi hj) hb.le)).trans
      (((hloc i hi).2 j hj).trans (retain_le hx hl hr.le i))

/-- Move the inductive bound for the subset from its threshold radius to rStar. -/
theorem critical_from_threshold (hne : X.Nonempty) (ha : B.Threshold X.card a)
    (h : (X.card:ℝ) ≤ mass X a) : Critical X := by
  obtain ⟨v,s,m,hv,hs,_,he⟩ := steiner hne
  have hr : 0 < B.rStar := by linarith [B.rStar_bounds.1]
  have hc : B.chain X.card a ≤ B.W v s m a := by
    rw [← he a ha.1]
    exact (mul_le_mul_iff_right₀ B.rho_pos).mp (ha.2.le.trans h)
  have hh := mul_le_mul_of_nonneg_left
    (B.small_radius hv hs hr (B.threshold_above_star (card_pos.mpr hne) ha).le hc) B.rho_pos.le
  rw [← he _ hr,B.chain,← mul_assoc,← mul_assoc,B.critical_scale] at hh
  unfold Critical mass
  linarith [B.rStar_bounds.1]

theorem threshold_by_card (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (f : LocalFlux) (hx : UnitSet X) (hne : X.Nonempty) (ha : B.Threshold X.card a) :
    (X.card:ℝ) ≤ mass X a := by
  induction hn : X.card using Nat.strong_induction_on generalizing X a with
  | ind n ih =>
    subst n
    by_cases hn : X.card ≤ 3
    · have hu : B.chain X.card a ≤ volume.real (parallel X a) := by
        by_cases h₀ : X.card ≤ 2
        · exact small_card hx hne h₀ ha.1
        apply up_to_three hx hne hn ha.1
        apply le_of_lt
        apply B.threshold_upper (by omega) ha (by norm_num)
        rw [show X.card = 3 by omega]
        unfold B.chain
        norm_num
        linarith [B.density_bounds.1]
      exact ha.2.ge.trans (mul_le_mul_of_nonneg_left hu B.rho_pos.le)
    by_cases h : ∃ p ∈ X, ∃ q ∈ X, (X.card:ℝ)-1 ≤ dist p q
    · obtain ⟨p,hp,q,hq,hd⟩ := h
      have he := long_segment (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) hd ha.1
      exact ha.2.ge.trans (mul_le_mul_of_nonneg_left he B.rho_pos.le)
    push Not at h
    have hc (hd : (deep X).Nonempty) : Critical (core X) := by
      have hne' : (core X).Nonempty := image_nonempty.mpr hd
      obtain ⟨r,hr,_⟩ := B.threshold_unique (card_pos.mpr hne')
      exact critical_from_threshold hne' hr
        (ih _ (proper_core hne (deep_balls hw hx)) (core_unit hx) hne' hr rfl)
    exact B.at_threshold ha (assemble hw hs hx (built hw hs f hx (by omega) ha h hc))

theorem sausage (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (f : LocalFlux) (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
    (X.card:ℝ)/√2 < volume.real (parallel X r) := by
  obtain ⟨a,ha,_⟩ := B.threshold_unique (card_pos.mpr hne)
  obtain ⟨v,s,m,hv,hs',hm,he⟩ := steiner hne
  have h := threshold_by_card hw hs f hx hne ha
  rw [mass,he a ha.1] at h
  rw [he r hr]
  exact B.all_radii hv hs' hm ha h r hr

end Liu.Link
