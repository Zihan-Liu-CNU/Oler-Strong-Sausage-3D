module

public import Packing.Shares

/-!
## Retention — Volume losses in Section 7.1

Projection to the hull excludes supports of three sites by the variance identity and long edges by
the triangle inequality.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace Topology
namespace Liu.Link.Sector
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset

def short (s : Finset Space) : Prop :=
  s.card ≤ 2 ∧ ∀ p ∈ s, ∀ q ∈ s, ‖p-q‖ ≤ 1.10

variable {X : Finset Space} {r : ℝ}

theorem spread_three (p q w : Space) :
    ‖p-q‖^2+‖p-w‖^2+‖q-w‖^2 ≤ 3*(‖p‖^2+‖q‖^2+‖w‖^2) := by
  have h := sq_nonneg ‖p+q+w‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left] at h
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real]
  linarith

theorem small_support {s : Finset Space} (hx : UnitSet X) (hs : s ⊆ X)
    {y : Space} (h : ∀ p ∈ s, ‖p-y‖^2 < 0.28) : short s := by
  constructor
  · by_contra! hn
    obtain ⟨p,hp,q,hq,w,hw,hpq,hpw,hqw⟩ := two_lt_card.mp hn
    have he := spread_three (p-y) (q-y) (w-y)
    simp only [sub_sub_sub_cancel_right] at he
    linarith only [he,h p hp,h q hq,h w hw,hx (hs hp) (hs hq) hpq,
      hx (hs hp) (hs hw) hpw,hx (hs hq) (hs hw) hqw]
  · intro p hp q hq
    have h₁ : ‖p-y‖ < 0.55 := by nlinarith [h p hp]
    have h₂ : ‖q-y‖ < 0.55 := by nlinarith [h q hq]
    rw [← sub_sub_sub_cancel_right p q y]
    linarith [norm_sub_le (p-y) (q-y)]

theorem confined (hx : UnitSet X) (hr : B.rStar ≤ r) {s : Finset Space}
    (hn : s.Nonempty) (hl : ¬short s) : region X s ⊆ parallel X r := by
  rintro x ⟨_,z,a,ha,rfl⟩
  have sub := supp_sub X a
  have cv : Convex ℝ (Tube.hull X) := convex_convexHull _ _
  have hp : 0 < r := by linarith [B.rStar_bounds.1]
  have hb : Tube.hull X ⊆ parallel X r :=
    fun p hh => ball_in_parallel hh r (mem_closedBall_self hp.le)
  by_cases hm : (∑ p ∈ X, a p) = 1
  · exact hb (Tube.hull_sub sub (ha.1.convex hm))
  have hz : z ∈ parallel X r := by
    obtain ⟨p,hp'⟩ := hn
    obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex
      (show (Tube.hull X).Nonempty from ⟨p,subset_convexHull ℝ _ (sub hp')⟩)
      (X.finite_toSet.isCompact_convexHull ℝ).isComplete cv z
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp he
    by_contra hmiss
    have hd : r < ‖z-y‖ := lt_of_not_ge fun h =>
      hmiss (ball_in_parallel hy r (by rwa [mem_closedBall,dist_eq_norm]))
    apply hl
    refine small_support (y := y) hx sub ?_
    intro q hq
    have hi := hproj q (subset_convexHull ℝ _ (sub hq))
    have hq' := (mem_filter.mp (ha.1.supp_ties hq)).2.trans_le (small X x z)
    rw [R_sq,norm_sub_rev q z,← sub_sub_sub_cancel_right z q y,norm_sub_sq_real] at hq'
    nlinarith [B.rStar_bounds.1]
  exact convexHull_min (Set.insert_subset hz (fun _ h => hb (subset_convexHull ℝ _ (sub h))))
    (cv.add (convex_closedBall _ _)) (ha.1.with_center (ha.1.boundary hm))

theorem debit_zero (hx : UnitSet X) (hr : B.rStar ≤ r) {c : Index X}
    (hl : ¬ short (points X c)) (p : Space) : volume (debit X r c p) = 0 := by
  have hk := idx_valid hx c
  apply measure_mono_null (show debit X r c p ⊆ outside X r c from Set.inter_subset_left)
  have he : outside X r c ≤ᵐ[volume] (∅ : Set Space) := by
    filter_upwards [hk.ae_region hx] with x h
    exact fun hu => (hu.2 (confined hx hr hk.data.2.1 hl (h hu.1))).elim
  exact nonpos_iff_eq_zero.mp ((measure_mono_ae he).trans_eq measure_empty)

theorem pool_nn (hx : UnitSet X) (hl : (mesh X hx).Laws) (c : Index X) :
    0 ≤ pool hx c :=
  (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
    ((mesh X hx).exposed.nonneg c MeasurableSet.univ)).trans (hl.cells c)

def retained (X : Finset Space) (p : Space) :=
  univ.filter fun c : Index X => short (points X c) ∧ p ∈ points X c

/-- Only singletons and pairs of length at most 1.10 contribute here. -/
def localScore (hx : UnitSet X) (r : ℝ) (i : Fin X.card) :=
  b*kappa X (site X i) - B.excess r +
    (∑ c ∈ retained X (site X i), give hx r c (site X i)) +
      factorR r * delta r * exterior X i

theorem retain_le (hx : UnitSet X) (hl : (mesh X hx).Laws) (hr : B.rStar ≤ r)
    (i : Fin X.card) : localScore hx r i ≤ (distribution hx r).score i := by
  apply add_le_add_left
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro c _ hc
  change 0 ≤ give hx r c (site X i)
  unfold give
  split
  next hm =>
    have hs : ¬ short (points X c) := fun h => hc (mem_filter.mpr ⟨mem_univ _,h,hm⟩)
    rw [measureReal_def,debit_zero hx hr hs,ENNReal.toReal_zero,mul_zero,sub_zero]
    exact div_nonneg (pool_nn hx hl c) (by positivity)
  exact le_rfl

end Liu.Link.Sector
end
end

/-! ## Interior — Nondeep sites without truncation loss -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace
namespace Liu.Link.Sector
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter

variable {X : Finset Space} {a : ℝ} {i : Fin X.card}

theorem excess_comp {n : ℕ} (hn : 4 ≤ n) (ha : B.Threshold n a) :
    (n:ℝ)*B.excess a < 0.371 := by
  have hr := ha.1
  have hu := B.radius_four hn ha
  have hp : a^2*(1-4*a/3) ≤ 0.496^2*(1-4*0.496/3) := by
    have h : a^2 ≤ 0.496*a := by nlinarith
    have h' : 0 ≤ (0.496+a)-4/3*(0.496^2+0.496*a+a^2) := by linarith
    linarith [mul_nonneg (show 0 ≤ 0.496-a by linarith) h']
  have hh := ha.2
  unfold B.chain at hh
  unfold B.excess
  linarith only [hh,mul_le_mul_of_nonneg_left hp (mul_pos B.rho_pos pi_pos).le,
    B.density_bounds.2]

theorem enough_deficit {n : ℕ} (hn : 4 ≤ n) (ha : B.Threshold n a) {κ : ℝ}
    (hk : 1 ≤ κ) (hl : 13-(n:ℝ) ≤ κ) : B.p n ≤ b*κ - B.excess a := by
  have h₀ := excess_comp hn ha
  have hb := mul_le_mul_of_nonneg_right b_bounds.1.le (show 0 ≤ κ by linarith)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hu (c d : ℝ) (hc : c ≤ n) (hd : 0 ≤ d) (he : 0.371 ≤ c*d) : B.excess a < d := by
    by_contra! h'
    linarith only [h₀,he,mul_le_mul hc h' hd (show (0:ℝ) ≤ n by positivity)]
  rw [B.p_formula]
  split
  next h =>
    by_cases h' : n ≤ 10
    · have hh : (n:ℝ) ≤ 10 := by exact_mod_cast h'
      linarith [hu 4 0.093 hn' (by norm_num) (by norm_num)]
    linarith [hu 11 0.034 (by exact_mod_cast (show 11 ≤ n by omega)) (by norm_num) (by norm_num)]
  next h =>
    split
    · linarith [hu 13 0.029 (by exact_mod_cast (show 13 ≤ n by omega)) (by norm_num) (by norm_num)]
    split <;> linarith [hu 17 0.022 (by exact_mod_cast (show 17 ≤ n by omega)) (by norm_num) (by norm_num)]

theorem interior_score (hx : UnitSet X) (hl : (mesh X hx).Laws)
    (hn : 4 ≤ X.card) (ha : B.Threshold X.card a) (hi : i ∉ deep X)
    (hc : closedBall (site X i) R ⊆ parallel X a) : B.p X.card ≤ localScore hx a i := by
  have hk : 1 ≤ kappa X (site X i) :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hb : 13-(X.card:ℝ) ≤ kappa X (site X i) := by
    have h := sum_le_card_nsmul univ (weights X i) 1 (fun v _ => weights_le hx i v)
    rw [← deficit_eq,B.deficit]
    simpa using sub_le_sub_left h (13:ℝ)
  have h₁ := enough_deficit hn ha hk hb
  have hg : ∀ c ∈ retained X (site X i), 0 ≤ give hx a c (site X i) := by
    intro c h
    have hz : debit X a c (site X i) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ hh => hh.1.2 (hc hh.2.1))
    rw [give,ite_eq_left (mem_filter.mp h).2.2,hz,measureReal_empty,mul_zero,sub_zero]
    exact div_nonneg (pool_nn hx hl c) (by positivity)
  have he : 0 ≤ factorR a * delta a * exterior X i := by
    have hp : 0 ≤ delta a := by unfold delta; linarith [B.radius_four hn ha]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_pos B.rho_pos pi_pos).le (sq_nonneg _))
      hp) (exterior_nn _ _)
  unfold localScore
  exact le_trans h₁ (le_trans (le_add_of_nonneg_right (sum_nonneg hg)) (le_add_of_nonneg_right he))

end Liu.Link.Sector
end
end
