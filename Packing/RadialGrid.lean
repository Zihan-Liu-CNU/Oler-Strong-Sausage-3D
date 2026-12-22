module

public import Oler.Tetrahedron
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Logic.Equiv.Fintype
public import Oler.PowerMesh
public import Packing.WallRooms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RadialThin — Reducing conical combinations in three dimensions to at most three generators -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


def represents (V : Finset Space) (o x : Space) (w : Space → ℝ) :=
  (∀ p ∈ V, 0 ≤ w p) ∧ ∑ p ∈ V, w p • (p-o) = x

theorem dependence (h : 3 < V.card) (o : Space) :
    ∃ c : Space → ℝ, (∑ p ∈ V, c p • (p-o)) = 0 ∧ ∃ p ∈ V, 0 < c p := by
  have hn : ¬ LinearIndependent ℝ (fun p : ↥V => p.val-o) := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [finrank_euclideanSpace_fin,Fintype.card_coe] at ht
    exact h.not_ge ht
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨d,hd,p,hp⟩ := hn
  let c : Space → ℝ := fun q => if hq : q ∈ V then d ⟨q,hq⟩ else 0
  have he : (∑ q ∈ V, c q • (q-o)) = 0 := by
    rw [← sum_coe_sort V (fun q => c q • (q-o))]
    have hval (q : ↥V) : c q.val = d q := by simp only [c,dite_eq_left q.property]
    simpa only [hval] using hd
  have hp' : c p.val ≠ 0 := by simpa only [c,dite_eq_left p.property] using hp
  rcases hp'.lt_or_gt with ht|ht
  · refine ⟨fun q => -c q,?_,p.val,p.property,neg_pos.mpr ht⟩
    simp only [neg_smul,sum_neg_distrib,he,neg_zero]
  exact ⟨c,he,p.val,p.property,ht⟩

theorem drop_one (h : represents V o x w) (hc : 3 < V.card) :
    ∃ p ∈ V, ∃ v, represents (V.erase p) o x v := by
  obtain ⟨c,he,q,hq,hq'⟩ := dependence hc o
  let P := V.filter fun p => 0 < c p
  obtain ⟨p,hp,hmin⟩ := exists_min_image P (fun p => w p / c p) ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  let t := w p / c p
  have ht : 0 ≤ t := div_nonneg (h.1 p hp) hp'.le
  let v := fun p => w p - t*c p
  have ha : v p = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp'.ne').symm
  refine ⟨p,hp,v,?_,?_⟩
  · intro a ha
    have hv := mem_of_mem_erase ha
    apply sub_nonneg.mpr
    rcases le_or_gt (c a) 0 with h₁|h₁
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h₁).trans (h.1 a hv)
    exact (le_div_iff₀ h₁).mp (hmin a (mem_filter.mpr ⟨hv,h₁⟩))
  have hsum := sum_erase_add V (fun a => v a • (a-o)) hp
  rw [ha,zero_smul,add_zero] at hsum
  rw [hsum]
  simp only [v,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,he,smul_zero,sub_zero,h.2]

theorem thin {V : Finset Space} {w : Space → ℝ} (h : represents V o x w) :
    ∃ T ⊆ V, T.card ≤ 3 ∧ ∃ v, represents T o x v := by
  by_cases hc : V.card ≤ 3
  · exact ⟨V,Subset.refl V,hc,w,h⟩
  obtain ⟨p,hp,v,hv⟩ := drop_one h (not_le.mp hc)
  obtain ⟨T,ht,hm⟩ := thin hv
  exact ⟨T,ht.trans (erase_subset p V),hm⟩
termination_by V.card
decreasing_by exact card_erase_lt_of_mem hp

end Liu.Fold.Align

/-! ## RadialSpread — Variance of sparse barycenters and a distance bound for missing vertices -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


structure Blend (T : Finset Space) (w : Space → ℝ) (y : Space) : Prop where
  nn : ∀ p ∈ T, 0 ≤ w p
  mass : ∑ p ∈ T, w p = 1
  center : ∑ p ∈ T, w p • p = y

def spread (T : Finset Space) (w : Space → ℝ) (z : Space) :=
  ∑ p ∈ T, w p * ‖p-z‖^2

theorem Blend.shift (h : Blend T w y) (z : Space) :
    spread T w z = spread T w y + ‖y-z‖^2 := by
  have hu : (∑ p ∈ T, w p • (p-y)) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h.mass,one_smul,h.center,sub_self]
  have ht (p : Space) :
      w p * ‖p-z‖^2 = w p * ‖p-y‖^2 + 2 * ⟪w p • (p-y),y-z⟫ + w p * ‖y-z‖^2 := by
    rw [show p-z = p-y+(y-z) by abel,norm_add_sq_real,real_inner_smul_left]
    ring
  unfold spread
  simp only [ht,sum_add_distrib,← mul_sum,← sum_inner,hu,inner_zero_left,← sum_mul,h.mass,
    one_mul,mul_zero,add_zero]

theorem Blend.concentrated (h : Blend T w y) (hc : T.card ≤ 3) :
    1/3 ≤ ∑ p ∈ T, (w p)^2 := by
  have ht : (T.card : ℝ) ≤ 3 := by exact_mod_cast hc
  have hh := sum_nonneg (s := T) (fun p _ => sq_nonneg (w p-1/3))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h.mass,
    sum_const,nsmul_eq_mul] at hh
  linarith

def Narrow (V : Finset Space) := ∀ p ∈ V, ∀ q ∈ V, ‖p-q‖ ≤ 1.417

theorem Blend.near (h : Blend T w y) (hc : T.card ≤ 3) (hd : Narrow T) :
    spread T w y ≤ 0.67 := by
  have hb (z) (hz : z ∈ T) : spread T w z ≤ 2.01 * (1 - w z) := by
    unfold spread
    rw [← sum_erase_add T _ hz,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,← h.mass,← sum_erase_add T w hz,add_sub_cancel_right,mul_sum]
    apply sum_le_sum
    intro p hp
    have hn := mem_of_mem_erase hp
    rw [mul_comm (2.01 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hd p hn z hz,norm_nonneg (p-z)]) (h.nn p hn)
  have hh : (∑ p ∈ T, (w p * spread T w y + w p * ‖p-y‖^2)) ≤
      ∑ p ∈ T, 2.01 * (w p - (w p)^2) := by
    apply sum_le_sum
    intro p hp
    have he := mul_le_mul_of_nonneg_left (hb p hp) (h.nn p hp)
    rw [h.shift p,norm_sub_rev y p] at he
    linarith
  rw [sum_add_distrib,← sum_mul,h.mass,one_mul,← mul_sum,sum_sub_distrib,h.mass] at hh
  change spread T w y + spread T w y ≤ _ at hh
  linarith [h.concentrated hc]

theorem Blend.missing (h : Blend T w y) (hc : T.card ≤ 3) (hd : Narrow V) (ht : T ⊆ V)
    (hx : UnitSet V) (hp : p ∈ V) (ha : p ∉ T) : 0.55 < ‖p-y‖ := by
  have hu : 1 ≤ spread T w p := by
    calc
      1 = ∑ z ∈ T, w z := h.mass.symm
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        exact le_mul_of_one_le_right (h.nn z hz) (hx (ht hz) hp (fun he => ha (he ▸ hz)))
  rw [h.shift p,norm_sub_rev y p] at hu
  by_contra! hn
  nlinarith [norm_nonneg (p-y),h.near hc (fun a ha b hb => hd a (ht ha) b (ht hb))]

end Liu.Fold.Align

/-! ## RadialErase — Removing an endpoint when starting from a vertex or an edge midpoint -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


theorem erase_zero (h : represents V o x w) (hp : p ∈ V) (hz : w p • (p-o) = 0) :
    represents (V.erase p) o x w := by
  refine ⟨fun z hz => h.1 z (mem_of_mem_erase hz),?_⟩
  have hs := sum_erase_add V (fun a => w a • (a-o)) hp
  rw [hz,add_zero,h.2] at hs
  exact hs

theorem erase_lighter (h : represents V o x w) (hp : p ∈ V) (hq : q ∈ V)
    (hn : p ≠ q) (hle : w p ≤ w q) (ho : o = (1/2 : ℝ) • (p+q)) :
    ∃ v, represents (V.erase p) o x v := by
  let v := fun z => w z - (if z = p then w p else 0) - (if z = q then w p else 0)
  have hz : v p = 0 := by simp [v,hn]
  refine ⟨v,erase_zero ?_ hp (by rw [hz,zero_smul])⟩
  constructor
  · intro z hZ
    by_cases he : z = p
    · rw [he,hz]
    by_cases he' : z = q
    · subst z
      simp [v,hn.symm,hle]
    simpa [v,he,he'] using h.1 z hZ
  have he : p-o+(q-o) = 0 := by rw [ho];module
  simp only [v,sub_smul,ite_smul,zero_smul,sum_sub_distrib,sum_ite_eq',ite_eq_left hp,
    ite_eq_left hq,h.2]
  rw [sub_sub,← smul_add,he,smul_zero,sub_zero]

theorem omit_endpoint (h : represents V o x w) (ho : o = (1/2 : ℝ) • (p+q)) :
    ∃ T ⊆ V, (p ∉ T ∨ q ∉ T) ∧ ∃ v, represents T o x v := by
  by_cases hp : p ∈ V
  · by_cases hq : q ∈ V
    · by_cases hn : p = q
      · subst q
        refine ⟨_,erase_subset p V,.inl (notMem_erase p V),w,erase_zero h hp ?_⟩
        rw [show p-o = 0 by rw [ho];module,smul_zero]
      rcases le_total (w p) (w q) with hle|hle
      · exact ⟨_,erase_subset p V,.inl (notMem_erase p V),erase_lighter h hp hq hn hle ho⟩
      exact ⟨_,erase_subset q V,.inr (notMem_erase q V),erase_lighter h hq hp (Ne.symm hn) hle
        (by rwa [add_comm q p])⟩
    exact ⟨V,Subset.refl V,.inr hq,w,h⟩
  exact ⟨V,Subset.refl V,.inl hp,w,h⟩

theorem normalize_ray (h : represents T o (t • x) w) (ht : 0 < t) (hx : x ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ ∃ v, Blend T v (u • x + o) := by
  let m := ∑ z ∈ T, w z
  have hm : 0 < m := by
    refine (sum_nonneg h.1).lt_of_ne ?_
    intro hh
    have hw := (sum_eq_zero_iff_of_nonneg h.1).mp hh.symm
    exact smul_ne_zero ht.ne' hx (h.2.symm.trans (sum_eq_zero fun z hz => by rw [hw z hz,zero_smul]))
  let v := fun z => m⁻¹*w z
  have he : ∑ z ∈ T, v z = 1 := by
    rw [show (∑ z ∈ T, v z) = m⁻¹*m from (mul_sum _ _ _).symm,inv_mul_cancel₀ hm.ne']
  refine ⟨m⁻¹*t,by positivity,v,fun z hz => mul_nonneg (by positivity) (h.1 z hz),he,?_⟩
  have hb : ∑ z ∈ T, v z • (z-o) = (m⁻¹*t) • x := by
    simp only [v,mul_smul,← smul_sum,h.2]
  simp only [smul_sub,sum_sub_distrib,← sum_smul,he,one_smul] at hb
  exact sub_eq_iff_eq_add.mp hb

end Liu.Fold.Align

/-! ## RadialReach — Uniform radial cuts at vertices and short-edge midpoints of unit-separated sets -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


abbrev poly (V : Finset Space) := convexHull ℝ (V : Set Space)

theorem outwards (hx : x ≠ 0) (ht : 0 < t) (hm : t • x + o ∈ poly V)
    (ho : o = (1/2 : ℝ) • (p+q)) :
    ∃ T ⊆ V, T.card ≤ 3 ∧ (p ∉ T ∨ q ∉ T) ∧
      ∃ u : ℝ, 0 < u ∧ ∃ v, Blend T v (u • x + o) := by
  obtain ⟨w,hw,h₁,h₂⟩ := Finset.mem_convexHull'.mp hm
  have h : represents V o (t • x) w := by
    refine ⟨hw,?_⟩
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h₁,h₂,one_smul,add_sub_cancel_right]
  obtain ⟨S,hs,hc,v,hv⟩ := thin h
  obtain ⟨T,ha,hb,u,hu⟩ := omit_endpoint hv ho
  exact ⟨T,ha.trans hs,(card_le_card ha).trans hc,hb,normalize_ray hu ht hx⟩

theorem at_mid (hp : p ∈ V) (hq : q ∈ V) (ho : o = (1/2 : ℝ) • (p+q)) :
    o ∈ poly V := by
  rw [ho,smul_add]
  exact (convex_convexHull ℝ (V : Set Space)) (subset_convexHull ℝ _ hp)
    (subset_convexHull ℝ _ hq) (by norm_num) (by norm_num) (by norm_num)

theorem mid_dist (ho : o = (1/2 : ℝ) • (p+q)) (hl : ‖p-q‖ ≤ 1.002) :
    ‖p-o‖ ≤ 0.501 := by
  rw [show p-o = (1/2 : ℝ) • (p-q) by rw [ho];module,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith

theorem radial (hv : UnitSet V) (hd : Narrow V)
    (hp : p ∈ V) (hq : q ∈ V) (ho : o = (1/2 : ℝ) • (p+q)) (hl : ‖p-q‖ ≤ 1.002)
    (hx : ‖x‖ ≤ 1) (ht : 0 < t) (hm : t • x + o ∈ poly V) :
    (0.04 : ℝ) • x + o ∈ poly V := by
  have ha := at_mid hp hq ho
  by_cases hn : x = 0
  · rwa [hn,smul_zero,zero_add]
  obtain ⟨T,hs,hc,hb,u,hu,w,hw⟩ := outwards hn ht hm ho
  have hg (z) (hz : z ∈ V) (hnz : z ∉ T) (hnear : ‖z-o‖ ≤ 0.501) : 0.04 ≤ u := by
    have hh := hw.missing hc hd hs hv hz hnz
    rw [show z-(u • x+o) = z-o-u • x by abel] at hh
    have he := hh.trans_le (norm_sub_le ..)
    rw [norm_smul,Real.norm_of_nonneg hu.le] at he
    nlinarith
  have hmin : 0.04 ≤ u := by
    rcases hb with h|h
    · exact hg p hp h (mid_dist ho hl)
    exact hg q hq h (mid_dist (by rwa [add_comm q p]) (by rwa [norm_sub_rev]))
  have hy : u • x + o ∈ poly V := convexHull_mono (coe_subset.mpr hs)
    (Finset.mem_convexHull'.mpr ⟨w,hw.nn,hw.mass,hw.center⟩)
  have he := (convex_convexHull ℝ (V : Set Space)).add_smul_sub_mem ha hy
    (t := (0.04:ℝ)/u) ⟨by positivity,(div_le_one hu).mpr hmin⟩
  rwa [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ hu.ne',add_comm] at he

end Liu.Fold.Align

/-! ## RadialBall — Inscribed balls under perturbation of finite hulls and in their sections -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


/-- A one-sided support bound on difference vectors suffices. -/
theorem ball_stays (h : closedBall o (2*r) ⊆ poly V) (hr : 0 < r)
    (hm : ∀ p ∈ poly V, ∃ q ∈ poly T, dist p q ≤ r) :
    closedBall o r ⊆ poly T := by
  obtain ⟨a,ha,_⟩ := hm o (h (mem_closedBall_self (by positivity)))
  have hc := convex_convexHull ℝ (T : Set Space)
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨a,ha⟩
    (T.finite_toSet.isCompact_convexHull ℝ).isComplete hc y
  have hd : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl;exact hn hz))
  let p := (r / ‖y-z‖) • (y-z) + y
  have he : dist p y = r := by
    unfold p
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd.ne']
  obtain ⟨q,hq,hpq⟩ := hm p (h (mem_closedBall.mpr
    (by linarith [mem_closedBall.mp hy,dist_triangle p y o])))
  have ht := (norm_eq_iInf_iff_real_inner_le_zero hc hz).mp hmin q hq
  have hl := (real_inner_le_norm (y-z) (p-q)).trans
    (mul_le_mul_of_nonneg_left (dist_eq_norm p q ▸ hpq : ‖p-q‖ ≤ r) hd.le)
  have hh : ⟪y-z,p-z⟫ ≤ ‖y-z‖ * r := by
    rw [show p-z = p-q+(q-z) by abel,inner_add_right]
    linarith
  rw [show p-z = (r/‖y-z‖) • (y-z)+(y-z) by unfold p;abel,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    div_mul_cancel₀ _ hd.ne'] at hh
  nlinarith

theorem poly_radius (hd : Narrow V) (hy : y ∈ poly V) (ho : o ∈ poly V) : ‖y-o‖ ≤ 2 := by
  have ha (p : Space) (hp : p ∈ V) : poly V ⊆ closedBall p 2 := by
    refine convexHull_min ?_ (convex_closedBall p 2)
    exact fun q hq => mem_closedBall.mpr ((dist_eq_norm q p).trans_le (by linarith [hd q hq p hp]))
  have hb : poly V ⊆ closedBall o 2 := by
    refine convexHull_min ?_ (convex_closedBall o 2)
    intro p hp
    exact mem_closedBall.mpr ((dist_comm ..).trans_le (mem_closedBall.mp (ha p hp ho)))
  rw [← dist_eq_norm,← mem_closedBall]
  exact hb hy

theorem slice_ball (hd : Narrow V) (ho : o ∈ poly V)
    (hr : 0 < r) (hi : closedBall y r ⊆ poly V) :
    ∃ z : Space, ‖z‖ ≤ 1 ∧ closedBall ((0.04 : ℝ) • z + o) (r/50) ⊆ poly V := by
  let z := (1/2:ℝ) • (y-o)
  refine ⟨z,?_,?_⟩
  · unfold z
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [poly_radius hd (hi (mem_closedBall_self hr.le)) ho]
  intro p hp
  let q := (50:ℝ) • (p - ((0.04:ℝ) • z + o)) + y
  have hq : q ∈ poly V := by
    apply hi
    unfold q
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (by norm_num),← dist_eq_norm]
    linarith [mem_closedBall.mp hp]
  rw [show p = (0.98:ℝ) • o + (0.02:ℝ) • q by unfold q z;module]
  exact (convex_convexHull ℝ (V : Set Space)) ho hq (by norm_num) (by norm_num) (by norm_num)

end Liu.Fold.Align

/-! ## RadialMatch — Matching configurations over a common finite index set -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}


variable {N : ℕ} {J : Finset (Finset (Fin N))} {u v' : Fin N → Space}

def coords {X : Finset Space} (a : Fin N ≃ ↥X) (i : Fin N) := (a i).val

def houses (J : Finset (Finset (Fin N))) (u : Fin N → Space) :=
  J.image (fun I => I.image u)

theorem extend_coords (a : Fin N ≃ ↥X) (b : Fin N ≃ ↥Y) :
    ∃ g : Equiv.Perm Space, ∀ i, g (coords a i) = coords b i :=
  Equiv.Perm.exists_extending_pair _ _ (Subtype.val_injective.comp a.injective)
    (Subtype.val_injective.comp b.injective)

theorem houses_move (J : Finset (Finset (Fin N))) (hg : ∀ i, g (u i) = v' i) :
    (houses J u).image (fun V => V.image g) = houses J v' := by
  have he : g ∘ u = v' := funext hg
  simp only [houses,image_image,he,Function.comp_def]

theorem fixed_sizes (J : Finset (Finset (Fin N))) (u : Fin N → Space)
    (hi : ∀ I ∈ J, (interior (poly (I.image u))).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ I ∈ J, ∃ c, closedBall c (2*r) ⊆ poly (I.image u) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert I J hn ih =>
    obtain ⟨r,hr,hh⟩ := ih (fun S hs => hi _ (mem_insert_of_mem hs))
    obtain ⟨p,hp⟩ := hi I (mem_insert_self ..)
    obtain ⟨s,hs,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    refine ⟨min r (s/2),lt_min hr (by positivity),?_⟩
    intro S hS
    rcases mem_insert.mp hS with he|he
    · subst S
      exact ⟨p,(closedBall_subset_closedBall (by linarith [min_le_right r (s/2)])).trans hb⟩
    obtain ⟨c,hc⟩ := hh S he
    exact ⟨c,(closedBall_subset_closedBall (by linarith [min_le_left r (s/2)])).trans hc⟩

theorem shifted_ball (h : closedBall p r ⊆ poly V) (z : Space) :
    closedBall (p+z) r ⊆ poly (V.image (· + z)) := by
  let f := IsometryEquiv.addRight z
  have he : f '' poly V = poly (V.image (· + z)) := by
    unfold poly
    rw [Finset.coe_image]
    exact f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  rw [← he]
  change closedBall (f p) r ⊆ _
  rw [← f.image_closedBall]
  exact Set.image_mono h

theorem room_near {I : Finset (Fin N)} {z : Space} (h : ∀ i, dist (v' i - z) (u i) < r) :
    ∀ p ∈ (I.image u).image (· + z), ∃ q ∈ I.image v', dist p q ≤ r := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine ⟨_,mem_image_of_mem v' hi,?_⟩
  rw [dist_comm,← dist_sub_right _ _ z,add_sub_cancel_right]
  exact (h i).le

end Liu.Fold.Align

/-! ## RadialCuts — Almost-everywhere partition of a power cell and its angular cones by measurable finite hulls -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}

structure Cuts (I : Finset (Finset Space)) (U : Set Space) : Prop where
  disjoint : ∀ V ∈ I, ∀ T ∈ I, V ≠ T → AEDisjoint volume (poly V) (poly T)
  covers : ∀ᵐ x ∂volume, x ∈ U → ∃ V ∈ I, x ∈ poly V

theorem Cuts.volume_sum (h : Cuts I U) (hu : MeasurableSet U) (hf : MeasurableSet F) :
    (∑ V ∈ I, volume.real (F ∩ (U ∩ poly V))) = volume.real (F ∩ U) := by
  have he : (⋃ V ∈ I, F ∩ (U ∩ poly V)) =ᵐ[volume] F ∩ U := by
    filter_upwards [h.covers] with x hx
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨V,_,hF,hU,_⟩
      exact ⟨hF,hU⟩
    rintro ⟨hf,hu⟩
    obtain ⟨V,hv,hp⟩ := hx hu
    exact ⟨V,hv,hf,hu,hp⟩
  rw [← measureReal_congr he]
  symm
  apply measureReal_biUnion_finset₀
  · exact fun V hv T ht hn => (h.disjoint V hv T ht hn).mono (fun _ h => h.2.2)
      (fun _ h => h.2.2)
  · exact fun V _ => (hf.inter (hu.inter
      (V.finite_toSet.isClosed_convexHull ℝ).measurableSet)).nullMeasurableSet
  exact fun V _ => measure_ne_top_of_subset (fun _ h => h.2.2)
    (V.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

theorem Cuts.cones (h : Cuts I U) (hu : MeasurableSet U) (hs : Stable o U)
    (ho : ∀ V ∈ I, o ∈ poly V) :
    (∑ V ∈ I, volume.real (germ o (U ∩ poly V))) = volume.real (germ o U) := by
  have he : (⋃ V ∈ I, germ o (U ∩ poly V)) =ᵐ[volume] germ o U := by
    filter_upwards [step_ae o h.covers] with x hx
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨V,_,hn,t,ht,hb,_⟩
      exact ⟨hn,t,ht,hb⟩
    intro hg
    obtain ⟨n,hn⟩ := (hs.eventually hg).exists
    obtain ⟨V,hv,hm⟩ := hx n hn
    exact ⟨V,hv,hg.1,step n,step_pos n,hn,hm⟩
  have hc (V) (hv : V ∈ I) : Stable o (U ∩ poly V) :=
    fun y hy t ht ht' => ⟨hs y hy.1 t ht ht',stable_convex (ho V hv)
      (convex_convexHull ..) y hy.2 t ht ht'⟩
  rw [← measureReal_congr he]
  symm
  apply measureReal_biUnion_finset₀
  · exact fun V hv T ht hn => (hc V hv).disjoint (hc T ht) ((h.disjoint V hv T ht hn).mono
      Set.inter_subset_right Set.inter_subset_right)
  · exact fun V hv => ((hc V hv).measurable
      (hu.inter (V.finite_toSet.isClosed_convexHull ℝ).measurableSet)).nullMeasurableSet
  exact fun _ _ => germ_finite _ _

end Liu.Fold.Align

/-! ## RadialPath — Paths from support sites to chambers by upstream weight interpolation -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber

theorem label_closure (hy : UnitSet Y) (hb : Base Y T o)
    (hn : ∀ S, Wall Y S → ¬ T ⊆ S) :
    o ∈ freeSpace Y ∧ poly T ⊆ closure (room Y o) := by
  obtain ⟨z,w,hw,he⟩ := hb.label
  have ho : o ∈ freeSpace Y := by
    apply free_iff.mpr
    intro S hs hx
    exact hn S hs (he ▸ (hs.pin hy hx hw.1).2)
  refine ⟨ho,?_⟩
  intro p hp
  have hne : (supp Y w).Nonempty := by
    rw [he]
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at hp
    simp [poly] at hp
  obtain ⟨v,hv,hsub⟩ := (hw.1.empty hne).hull (he.symm ▸ hp)
  let f := fun t : ℝ => t • (o-p)+p
  have hc : Continuous f := by unfold f;fun_prop
  have hf : f '' Set.Ioc 0 1 ⊆ freeSpace Y := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with hh|hh
    · simpa [f,hh] using ho
    obtain ⟨a,ha,he'⟩ := hw.1.mix hv hsub ht.1 hh
    apply free_iff.mpr
    intro S hs hx
    have ht' := (hs.pin hy hx ha).2
    rw [he',he] at ht'
    exact hn S hs ht'
  have hu : IsPreconnected (f '' Set.Ioc 0 1) := isPreconnected_Ioc.image _ hc.continuousOn
  have h₁ : o ∈ f '' Set.Ioc 0 1 := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  have hh : f '' Set.Ioc 0 1 ⊆ room Y o := hu.subset_connectedComponentIn h₁ hf
  have ht : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    simpa [f,ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact subset_closure (hh (Set.mem_image_of_mem _ ⟨ht.1,ht.2.le⟩))

theorem long_path (hy : UnitSet Y) (hp : p ∈ Y) (hq : q ∈ Y) (hn : p ≠ q)
    (hl : 1.001 < ‖p-q‖) (hd : ‖p-q‖ < 2*Oler.R) :
    avg {p,q} ∈ freeSpace Y ∧ poly {p,q} ⊆ closure (room Y (avg {p,q})) := by
  apply label_closure hy (pair_base hy hp hq hn hd)
  intro S hs hh
  exact hl.not_ge (hs.2.2 p (hh (mem_insert_self ..)) q (hh (by simp)) hn)

end Liu.Fold.Align

/-! ## RadialGrid — Local coverage identifies the test chambers and excludes critical edges -/
namespace Liu.Fold.Align
open Oler Real Metric Finset Filter Module
variable {Y X S V T : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {w v : Space → ℝ} {g : Space → Space}

open Oler.Power Oler.Local MeasureTheory
variable {k : Key} {I J : Finset (Finset Space)}
open Chamber

structure Tiled (Y : Finset Space) (z : Space) (I : Finset (Finset Space)) : Prop where
  listed : I ⊆ modelRooms Y
  full : ∀ x ∈ closedBall z 43, ∃ V ∈ I, x ∈ hull V

theorem room_small (hv : V ∈ modelRooms Y) : hull V ⊆ closedBall (avg V) 2 := by
  obtain ⟨_,⟨D⟩,_⟩ := room_data hv
  exact convexHull_min (fun _ hp => mem_closedBall.mpr (by linarith [D.center hp])) (convex_closedBall ..)

theorem free_interior (hv : V ∈ modelRooms Y) (hx : x ∈ hull V) (hf : x ∈ freeSpace Y) :
    x ∈ interior (hull V) := by
  by_contra hn
  obtain ⟨S,hs,hh⟩ := (room_data hv).2.2.1 x ⟨subset_closure hx,hn⟩
  exact free_iff.mp hf S hs hh

namespace Tiled
variable (h : Tiled Y z I) (hy : UnitSet Y)
include h hy

theorem all_near (hv : V ∈ modelRooms Y) (hd : dist (avg V) z ≤ 40) : V ∈ I := by
  obtain ⟨_,_,_,⟨x,hx⟩,hf⟩ := room_data hv
  have hb := mem_closedBall.mp (room_small hv (interior_subset hx))
  obtain ⟨T,ht,hh⟩ := h.full x (mem_closedBall.mpr (by linarith [dist_triangle x (avg V) z]))
  have he : V = T := by
    by_contra hn
    exact Set.disjoint_left.mp (interiors hy hv (h.listed ht) hn) hx
      (free_interior (h.listed ht) hh (hf hx))
  rwa [he]

theorem no_edge {E : Finset Space} (he : E ∈ critical Y) (hd : dist (Mesh.edgeMark E) z ≤ 43) :
    False := by
  obtain ⟨hs,hc,hr⟩ := mem_critical.mp he
  obtain ⟨p,q,hn,rfl⟩ := card_eq_two.mp hc
  rw [length_pair hn,Bump.critical,Bump.hi] at hr
  have hp := hs (mem_insert_self ..)
  have hq : q ∈ Y := hs (by simp)
  have hh := long_path hy hp hq hn (by linarith [Marchal.bounds.1])
    (by linarith [Link.Flux.rRange.1])
  have ha : Mesh.edgeMark {p,q} = avg {p,q} := by rw [Mesh.edgeMark,sum_pair hn,avg_pair hn]
  rw [ha] at hd
  obtain ⟨V,hv,hm⟩ := h.full _ (mem_closedBall.mpr hd)
  obtain ⟨hs',⟨D⟩,hw,_⟩ := room_data (h.listed hv)
  have hh' := hh.2.trans (hw.bound hm hh.1)
  apply D.no_critical {p,q} _ ⟨_,mem_critical.mpr ⟨Subset.refl _,card_pair hn,
    (mem_critical.mp he).2.2⟩⟩
  exact fun _ hu => D.no_extra hy hs' (hs hu) (hh' (subset_convexHull ℝ _ hu))

theorem no_cell (hk : Valid Y k) (hd : dist (Power.mark k) z ≤ 40) :
    ¬ (critical k.1).Nonempty := by
  rintro ⟨E,he⟩
  have ht := critical_mono hk.data.1 he
  apply h.no_edge hy ht
  obtain ⟨ha,hc,_⟩ := mem_critical.mp he
  obtain ⟨p,q,hn,rfl⟩ := card_eq_two.mp hc
  have hp := ha (mem_insert_self ..)
  have hv : Valid Y ({p,q},none) :=
    ⟨ha.trans hk.data.1,by simp,Finset.card_le_two,fun _ h₁ _ h₂ => hk.data.2.2.2 _ (ha h₁) _ (ha h₂)⟩
  have hm : Power.mark ({p,q},none) = Mesh.edgeMark {p,q} := by
    change avg {p,q} = _
    rw [avg_pair hn,Mesh.edgeMark,sum_pair hn]
  rw [← hm]
  have hb := hv.near (show p ∈ ({p,q},(none:Option Space)).1 from mem_insert_self ..)
  linarith [Link.Flux.rRange.2,hk.near hp,dist_triangle4 (Power.mark ({p,q},none)) p
    (Power.mark k) z,dist_comm (Power.mark ({p,q},none)) p]

end Tiled

end Liu.Fold.Align
