module

public import Packing.ArcSamples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-! ## TwoScalar — Direct coefficient estimates for the two-component case k = 2 in Section 11 -/
namespace Liu.Link.Two
open Flux Graph Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {m c : ℝ} {n : ℕ}

def Xcoef (r : ℝ) := (A₀-factorR r-2*b)/(4*π*R)
def Ycoef (r : ℝ) := (2*A₀*(1-R)-4*b-factorR r*(1-2*r/3))/(4*π)
def penalty (r : ℝ) := min 0 (Ycoef r)*(50*π/180)
def pairExtra (m : ℝ) := 2*R*(π/3-0.24*(2-m))

theorem denominator : 0 < 4*π*R ∧ 4*π*R ≤ 8.9 := by
  have hp : 0 < R := by linarith [rRange.1]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left rRange.2.le pi_pos.le,
    pi_lt_d6]⟩

theorem coeff (hn : 4 ≤ n) (hr : B.Threshold n r) :
    0.029 ≤ Xcoef r ∧ -0.005 ≤ Ycoef r ∧ (13 ≤ n → 0.036 ≤ Xcoef r) := by
  have hl := B.threshold_above_star (by omega) hr
  have hu := B.radius_four hn hr
  have ha : factorR r ≤ 1.094 := by
    have h : r^2 ≤ 0.496^2 := by nlinarith [hr.1]
    unfold factorR
    linarith only [mul_le_mul B.density_bounds.2.le h (sq_nonneg _) (by norm_num)]
  refine ⟨?_,?_,?_⟩
  · rw [Xcoef,le_div_iff₀ denominator.1,A₀]
    linarith [bRange.1,denominator.2]
  · have h : factorR r*(1-2*r/3) ≤ 1.094*0.685 :=
      mul_le_mul ha (by linarith [B.rStar_bounds.1]) (by linarith) (by norm_num)
    have h' : 1.431*(1-0.708) ≤ A₀*(1-R) :=
      mul_le_mul (by unfold A₀; linarith [bRange.1]) (by linarith [rRange.2])
        (by norm_num) (by unfold A₀; linarith [bRange.1])
    rw [Ycoef,le_div_iff₀ (by positivity)]
    linarith only [h,h',bRange.2,pi_gt_d6]
  intro hn'
  have hh : factorR r-1 < 0.029 := (B.excess_bounds hn' hr).2
  rw [Xcoef,le_div_iff₀ denominator.1,A₀]
  linarith only [hh,bRange.1,denominator.2]

theorem penalty_bound (hn : 4 ≤ n) (hr : B.Threshold n r) : -0.005 ≤ penalty r := by
  have hy := (coeff hn hr).2.1
  have hh := mul_le_mul_of_nonneg_right (le_min (by norm_num : (-0.005:ℝ) ≤ 0) hy) (show 0 ≤ 50*π/180 by positivity)
  unfold penalty
  linarith only [hh,pi_lt_d6]

theorem pair_scalar (hn : 4 ≤ n) (hr : B.Threshold n r) (hm : 0 ≤ m) (hm' : m ≤ 2) :
    B.p n ≤ Xcoef r * pairExtra m - b*(m-1) + penalty r := by
  have he : 1.47 - 0.34*(2-m) ≤ pairExtra m := by
    unfold pairExtra
    linarith only [mul_le_mul_of_nonneg_right rRange.1.le
      (show 0 ≤ π/3-0.24*(2-m) by linarith [pi_gt_three]),hm',hm,pi_gt_d6]
  have hp : 0 ≤ pairExtra m := by linarith
  have hb := mul_le_mul_of_nonneg_left hm' (show 0 ≤ b-0.013 by linarith [bRange.1])
  obtain ⟨hl,_,hu⟩ := coeff hn hr
  by_cases h : n ≤ 12
  · rw [B.p_formula,ite_eq_left h]
    linarith only [hb,bRange.2,hm',penalty_bound hn hr,he,mul_le_mul_of_nonneg_right hl hp]
  linarith only [hb,bRange.2,hm',penalty_bound hn hr,he,
    mul_le_mul_of_nonneg_right (hu (by omega)) hp,(B.target_bounds n).2]

end Liu.Link.Two

/-! ## PieceSum — Cap component areas, weighted direction partitions and summation -/
namespace Liu.Link.Two
open Flux Graph Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {m c : ℝ} {n : ℕ}

variable {S : Set Space}

def block (X : Finset Space) (p : Space) (V : Finset Space) (S : Set Space) :=
  (weighted X p).filter fun q => part V (π/4) (ray p q) = S

def area (S : Set Space) := 4*π*angular.real S
def cost (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) (S : Set Space) :=
  Xcoef r*(area S-2*π*(1-R))-b*(weight p (block X p V S)-1)

theorem qi : 0 < cos (π/4) := by rw [ArcTube.quarter]; linarith [rRange.1]

theorem sum_area (D : Directions X p V) :
    ∑ S ∈ pieces V (π/4), area S = capArea V (π/4) := by
  have hn := fun v hv => (D.2 v hv).1
  have hd : Pairwise (fun S T : pieces V (π/4) => Disjoint S.val T.val) :=
    fun S T h => pieces_disjoint S.property T.property (fun he => h (Subtype.ext he))
  have hm := fun S : pieces V (π/4) => (pieces_base hn qi S.property).1.measurableSet
  rw [capArea,pieces_cover hn qi,measureReal_iUnion_fintype hd hm,mul_sum,
    ← sum_attach (pieces V (π/4)) area]
  rfl

theorem sum_weight (D : Directions X p V) :
    ∑ S ∈ pieces V (π/4), weight p (block X p V S) = 12-kappa X p := by
  rw [← total_weight]
  simp only [block,Graph.weight,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_ite_eq,ite_eq_left_iff]
  exact fun h => (h (mem_image_of_mem _ (D.1 (weighted_true hq)))).elim

theorem sum_cost (D : Directions X p V) (h : (pieces V (π/4)).card = 2) (r : ℝ) :
    ∑ S ∈ pieces V (π/4), cost X p V r S =
      Xcoef r*(capArea V (π/4)-2*(2*π*(1-R))) + b*(2-(12-kappa X p)) := by
  unfold cost
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    sum_area D,sum_weight D,sum_const,sum_const,h,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

theorem large_block (D : Directions X p V) (h : ¬ Singletons X p V) :
    ∃ S ∈ pieces V (π/4), 2 ≤ (block X p V S).card := by
  obtain ⟨q,hq,w,hw,hn,he⟩ := not_singletons h
  exact ⟨_,mem_image_of_mem (part V (π/4)) (D.1 (weighted_true hq)),one_lt_card.mpr
    ⟨q,mem_filter.mpr ⟨hq,rfl⟩,w,mem_filter.mpr ⟨hw,he.symm⟩,hn⟩⟩

theorem block_size (D : Bridged X p V) (hp : p ∈ X) (hn : 1 < (pieces V (π/4)).card)
    (S : Set Space) : (block X p V S).card + 2 ≤ X.card := by
  obtain ⟨T,hT,ht⟩ := exists_mem_ne hn S
  obtain ⟨a,ha,rfl⟩ := D.true_rep hT
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  have hh : block X p V S ⊂ X.erase p := by
    refine ⟨fun _ h => (mem_filter.mp (mem_filter.mp h).1).1,fun h => ?_⟩
    exact ht (mem_filter.mp (h hq)).2
  have hd := card_lt_card hh
  rw [card_erase_of_mem hp] at hd
  omega

theorem block_area (D : Directions X p V) (S : Set Space) :
    capArea ((block X p V S).image (ray p)) theta ≤ area S := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  rintro u ⟨hu,v,hv,he⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hh,hS⟩ := mem_filter.mp hq
  rw [← hS]
  apply part_disk (D.1 (weighted_true hh)) (ray_unit hh) qi
  exact ⟨hu,(cos_le_cos_of_nonneg_of_le_pi (by unfold theta; positivity)
    (by linarith [pi_pos] : π/4 ≤ π) (by unfold theta; linarith [pi_pos])).trans he⟩

theorem weight_bounds (hx : UnitSet X) (hp : p ∈ X) {T : Finset Space} (ht : T ⊆ weighted X p) :
    0 ≤ weight p T ∧ weight p T ≤ T.card := by
  refine ⟨sum_nonneg fun _ _ => le_max_left _ _,?_⟩
  simpa [Graph.weight] using (sum_le_card_nsmul T (fun q => kiss ‖q-p‖) 1
    (fun _ hq => kiss_le_one (lengths hx hp (ht hq)).1))

theorem small_cost (hx : UnitSet X) (hp : p ∈ X) (hn : 4 ≤ X.card) (hr : B.Threshold X.card r)
    (D : Directions X p V) (hs : S ∈ pieces V (π/4)) (hc : (block X p V S).card ≤ 1) :
    0 ≤ cost X p V r S := by
  have hl := (pieces_base (fun v hv => (D.2 v hv).1) qi hs).2.lower qi.le
  rw [ArcTube.quarter] at hl
  have hm := (weight_bounds hx hp (show block X p V S ⊆ weighted X p from filter_subset ..)).2
  have hh : ((block X p V S).card:ℝ) ≤ 1 := by exact_mod_cast hc
  exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by linarith [bRange.1]) (sub_nonpos.mpr (hm.trans hh)))
    (mul_nonneg (by linarith [(coeff hn hr).1]) (sub_nonneg.mpr hl)))

end Liu.Link.Two

/-! ## TwoPayment — Two-component compensation from (10.4) and the checks for three or more points -/
namespace Liu.Link.Two
open Flux Graph Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {m c : ℝ} {n : ℕ}

variable {S : Set Space}

/-- Equation (10.4) at g = 2 and z = 0. -/
def FluxBound (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) :=
  Xcoef r*(capArea V (π/4)-2*(2*π*(1-R))) + b*(2-(12-kappa X p)) +
    Ycoef r*(4*π*angular.real (zeros V)) ≤ Q X r p V

def loss (r c : ℝ) := Xcoef r * (2*(R-c)*π)

theorem loss_nn (hn : 4 ≤ n) (hr : B.Threshold n r) (hc : c < R) : 0 ≤ loss r c :=
  mul_nonneg (by linarith [(coeff hn hr).1])
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le)) pi_pos.le)

theorem pair_cost (hx : UnitSet X) (hp : p ∈ X) (hn : 4 ≤ X.card)
    (hr : B.Threshold X.card r) (hc : c < R) (hs : ArcTube.PairAreas X p V c)
    (hk : (block X p V S).card = 2) :
    B.p X.card ≤ cost X p V r S + penalty r + loss r c := by
  obtain ⟨q,w,he,ht⟩ := card_eq_two.mp hk
  have hq : q ∈ block X p V S := by rw [ht]; simp
  have hw : w ∈ block X p V S := by rw [ht]; simp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hh := hs q hq w hw he (hq'.trans hw'.symm)
  rw [hq'] at hh
  let m := Graph.weight p (block X p V S)
  have hm : m = kiss ‖q-p‖ + kiss ‖w-p‖ := by simp [m,Graph.weight,ht,he]
  rw [← hm] at hh
  have ⟨h₁,h₂⟩ := weight_bounds hx hp (show block X p V S ⊆ weighted X p from filter_subset ..)
  rw [hk,Nat.cast_ofNat] at h₂
  have hl : pairExtra m ≤ area S-2*π*(1-R)+2*(R-c)*π := by
    unfold pairExtra area
    have ht' : m ≤ 2 := h₂
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr ht'),
      mul_nonneg (sub_nonneg.mpr hc.le) pi_pos.le]
  have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ Xcoef r by linarith [(coeff hn hr).1])
  have hb := pair_scalar hn hr h₁ h₂
  unfold cost loss
  unfold m at ha
  linarith only [ha,hb]

theorem penalty_le (r : ℝ) : penalty r ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (min_le_left ..) (by positivity)

theorem paid (hx : UnitSet X) (hp : p ∈ X) (hn : 4 ≤ X.card) (hr : B.Threshold X.card r)
    (D : Bridged X p V) (hh : ¬ Singletons X p V) (hk : (pieces V (π/4)).card = 2)
    (hc : c < R) (hs : ArcTube.PairAreas X p V c) (hf : FluxBound X p V r)
    (hm : ∀ S ∈ pieces V (π/4), 3 ≤ (block X p V S).card → (block X p V S).card+2 ≤ X.card →
      B.p X.card ≤ cost X p V r S + penalty r) :
    B.p X.card ≤ Q X r p V + 2*loss r c := by
  have ht : 1 < (pieces V (π/4)).card := by omega
  have hl := loss_nn hn hr hc
  have he : penalty r ≤ Ycoef r*(4*π*angular.real (zeros V)) := by
    have hp' := D.polar_bound hx hp hh ht
    unfold penalty
    exact (mul_le_mul_of_nonpos_left hp' (min_le_left ..)).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  have h₁ : ∀ S ∈ pieces V (π/4), 2 ≤ (block X p V S).card →
      B.p X.card ≤ cost X p V r S + penalty r + loss r c := by
    intro T hT h
    rcases h.eq_or_lt with h|h
    · exact pair_cost hx hp hn hr hc hs h.symm
    exact (hm T hT h (block_size D hp ht T)).trans (le_add_of_nonneg_right hl)
  have h₂ : ∀ S ∈ pieces V (π/4), 0 ≤ cost X p V r S + loss r c := by
    intro T hT
    rcases le_or_gt (block X p V T).card 1 with h|h
    · exact add_nonneg (small_cost hx hp hn hr D.dirs hT h) hl
    linarith only [h₁ T hT h,(B.target_bounds X.card).1,penalty_le r]
  obtain ⟨S,hS,hk'⟩ := large_block D.dirs hh
  have h₃ := single_le_sum (f := fun T => cost X p V r T + loss r c) h₂ hS
  rw [sum_add_distrib,sum_cost D.dirs hk,sum_const,hk,nsmul_eq_mul,Nat.cast_ofNat] at h₃
  unfold FluxBound at hf
  linarith only [h₃,h₁ S hS hk',he,hf]

end Liu.Link.Two
