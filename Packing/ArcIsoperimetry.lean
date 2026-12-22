module

public import Packing.NorthIsoperimetry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical RealInnerProductSpace Topology

/-! ## UpperBand — Area bound for the middle band of a short-arc neighborhood -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Rays MeasureTheory Real Metric Finset Layers Filter
local instance : IsProbabilityMeasure angular := angular_prob
variable {a b u v e f n x y : Space} {z t c r A : ℝ} {U : Set Space}
variable {E : Finset (Space × Space)} {V W : Finset Space}

theorem slice_area (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hn : ‖n‖ = 1)
    (hne : ⟪n,e⟫ = 0) (hnf : ⟪n,f⟫ = 0) (hef : ⟪e,f⟫ = -z)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    4*π*angular.real (sector n e f c) = (1-c)*arccos z := by
  rw [sector_area hn hne hnf hc hc',mul_left_comm,triangle_area hn he hf,hef,hne,
    real_inner_comm n f,hnf,neg_zero,arccos_zero,arccos_neg]
  ring

theorem strip (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hn : ‖n‖ = 1)
    (hne : ⟪n,e⟫ = 0) (hnf : ⟪n,f⟫ = 0) (hef : ⟪e,f⟫ = -z)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    4*π*angular.real (sector n e f 0 \ sector n e f c) = c*arccos z := by
  have hs : sector n e f c ⊆ sector n e f 0 :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,hc.trans h.2.2.2⟩
  rw [measureReal_sdiff hs (sector_meas ..),mul_sub,
    slice_area he hf hn hne hnf hef le_rfl zero_le_one,slice_area he hf hn hne hnf hef hc hc']
  ring

theorem upper_band (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hn : ‖n‖ = 1)
    (hne : ⟪n,e⟫ = 0) (hnf : ⟪n,f⟫ = 0) (hef : ⟪e,f⟫ = -z)
    (hr : 0 ≤ r) (hh : r < c) (hc : c ≤ 1) :
    4*π*angular.real (band e f n r) ≤ 2*c*arccos z := by
  have hs : band e f n r ⊆ (sector n e f 0 \ sector n e f c) ∪
      (sector (-n) e f 0 \ sector (-n) e f c) := by
    rintro x ⟨hx,h₁,h₂,hh'⟩
    have hd := abs_lt.mp (lt_of_le_of_lt hh' hh)
    rcases le_total 0 ⟪x,n⟫ with h|h
    · exact .inl ⟨⟨hx,h₁,h₂,h⟩,fun h' => hd.2.not_ge h'.2.2.2⟩
    refine .inr ⟨⟨hx,h₁,h₂,by rw [inner_neg_right];linarith⟩,fun h' => ?_⟩
    have : c ≤ ⟪x,-n⟫ := h'.2.2.2
    rw [inner_neg_right] at this
    linarith
  have hb := mul_le_mul_of_nonneg_left ((measureReal_mono (μ := angular) hs).trans
    (measureReal_union_le ..)) (show 0 ≤ 4*π by positivity)
  have hc' := hr.trans hh.le
  rw [mul_add,strip he hf hn hne hnf hef hc' hc,strip he hf (show ‖-n‖ = 1 by rwa [norm_neg])
    (by simp [hne]) (by simp [hnf]) hef hc' hc] at hb
  linarith

def tube (a b : Space) (r : ℝ) : Set Space :=
  unit ∩ {u | ∃ v ∈ Graph.arc a b, cos r ≤ ⟪u,v⟫}

theorem unit_near (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr : 0 ≤ r) (hc : cos r ≤ ⟪u,v⟫) : ‖u-v‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [norm_sub_sq_real,hu,hv]
  linarith [show 1 - r^2 / 2 ≤ cos r from one_sub_sq_div_two_le_cos]

theorem disk_mass (ha : ‖a‖ = 1) (hc : 0 ≤ cos r) :
    4*π*angular.real (disk a r) ≤ π*r^2 := by
  rw [disk,cap_measure ha hc (cos_le_one _)]
  linarith only [mul_le_mul_of_nonneg_left
    (show 1-r^2/2 ≤ cos r from one_sub_sq_div_two_le_cos) pi_pos.le]

end Liu.Link.ArcTube

/-! ## TubeBound — Covering a short-arc neighborhood by its middle band and endpoint caps -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Rays MeasureTheory Real Metric Finset Layers Filter
local instance : IsProbabilityMeasure angular := angular_prob
variable {a b u v e f n x y : Space} {z t c r A : ℝ} {U : Set Space}
variable {E : Finset (Space × Space)} {V W : Finset Space}

theorem arc_end (ha : ‖a‖ = 1) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hb : b = z • a - t • e) (hae : ⟪a,e⟫ = 0)
    (hv : v ∈ Graph.arc a b) (he : 0 ≤ ⟪u,e⟫)
    (hc : 0 < cos r) (h : cos r ≤ ⟪u,v⟫) : cos r ≤ ⟪u,a⟫ := by
  obtain ⟨_,⟨i,j,hi,hj,hs,rfl⟩,rfl⟩ := hv
  let y := i • a + j • b
  have hy : 0 < ‖y‖ := by
    by_contra! hh
    have hh' : ‖i • a + j • b‖ = 0 := le_antisymm hh (norm_nonneg _)
    simp [direction,hh'] at h
    linarith
  have hh : i+j*z ≤ ‖y‖ := by
    have h₁ := real_inner_le_norm a y
    rw [ha,one_mul] at h₁
    apply le_trans _ h₁
    simp [y,hb,inner_add_right,inner_sub_right,real_inner_smul_right,ha,hae]
  change cos r ≤ ⟪u,‖y‖⁻¹ • y⟫ at h
  rw [real_inner_smul_right,le_inv_mul_iff₀ hy] at h
  have h' : ‖y‖ * cos r ≤ (i+j*z)*⟪u,a⟫ := by
    refine h.trans ?_
    simp only [y,hb,inner_add_right,inner_sub_right,real_inner_smul_right]
    linarith only [mul_nonneg hj (mul_nonneg ht he)]
  by_contra! hu
  rcases (add_nonneg hi (mul_nonneg hj hz)).eq_or_lt with hw|hw
  · linarith only [h',mul_pos hy hc,congrArg (· * ⟪u,a⟫) hw]
  linarith only [h',mul_lt_mul_of_pos_left hu hw,mul_le_mul_of_nonneg_right hh hc.le]

theorem cover_tube (k : Frame a b e n z t) (hb : ‖b‖ = 1) (hzt : z^2+t^2 = 1)
    (hr : 0 < r) (hs : 0 < cos r) :
    tube a b r ⊆ band e (tip a e z t) n r ∪ (disk a r ∪ disk b r) := by
  rintro u ⟨hu,v,hv,h⟩
  by_cases h₁ : 0 ≤ ⟪u,e⟫
  · exact .inr (.inl ⟨hu,arc_end k.axis k.sp.le k.mp.le k.cut k.ae hv h₁ hs h⟩)
  by_cases h₂ : 0 ≤ ⟪u,tip a e z t⟫
  · have h₃ : a = z • b - t • tip a e z t := by
      rw [k.cut,tip]
      calc
        _ = (z^2+t^2) • a := by rw [hzt,one_smul]
        _ = _ := by module
    have hv' : v ∈ Graph.arc b a := by rwa [Graph.arc,segment_symm]
    exact .inr (.inr ⟨hu,arc_end hb k.sp.le k.mp.le h₃ (Axis.tip_data k hzt).2.1 hv' h₂ hs h⟩)
  refine .inl ⟨hu,(le_of_not_ge h₁),(le_of_not_ge h₂),?_⟩
  have hv₁ : ‖v‖ = 1 := by
    obtain ⟨x,hx,rfl⟩ := hv
    have hx' : x ≠ 0 := by
      rintro rfl
      simp [direction] at h
      linarith
    exact unit_norm (unit_mem hx')
  have hv₂ : ⟪v,n⟫ = 0 := by
    obtain ⟨_,⟨i,j,_,_,_,rfl⟩,rfl⟩ := hv
    simp only [direction,k.cut,inner_add_left,inner_sub_left,real_inner_smul_left,k.af,k.ef,mul_zero,sub_zero,add_zero]
  have hh := abs_real_inner_le_norm (u-v) n
  rw [inner_sub_left,hv₂,sub_zero,k.north,mul_one] at hh
  exact hh.trans (unit_near (unit_norm hu) hv₁ hr.le h)

theorem upper_tube (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : Graph.adjacent a b)
    (hr : 0 < r) (hs : r ≤ 0.5) :
    4*π*angular.real (tube a b r) ≤ 2*(r+r^2)*arccos ⟪a,b⟫ + 2*π*r^2 := by
  have hc : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  have hd := disk_mass ha hc.le
  have hp : 0 < ⟪a,b⟫ := lt_trans (by norm_num) (Graph.cos68.trans_le hh)
  rcases (show ⟪a,b⟫ ≤ 1 by simpa [ha,hb] using real_inner_le_norm a b).eq_or_lt with he|he
  · have hab : a = b := sub_eq_zero.mp <| norm_eq_zero.mp <| by
      have hh := norm_sub_sq_real a b
      rw [he,ha,hb] at hh
      nlinarith
    subst b
    have ht : tube a a r ⊆ disk a r := by
      rintro u ⟨hu,v,hv,h⟩
      have hv' : v = a := by simpa [Graph.arc,direction,ha] using hv
      exact ⟨hu,hv' ▸ h⟩
    rw [he,arccos_one]
    linarith only [mul_le_mul_of_nonneg_left (measureReal_mono (μ := angular) ht)
      (show 0 ≤ 4*π by positivity),hd,mul_nonneg pi_pos.le (sq_nonneg r)]
  have hpos : 0 < 1-⟪a,b⟫^2 := by nlinarith
  have hzt : ⟪a,b⟫^2+(√(1-⟪a,b⟫^2))^2 = 1 := by rw [sq_sqrt hpos.le];ring
  obtain ⟨e,n,k⟩ := make_frame ha hb hp (sqrt_pos.mpr hpos) rfl hzt
  obtain ⟨hf,_,hnf,hef⟩ := Axis.tip_data k hzt
  have hu := upper_band k.east hf k.north ((real_inner_comm ..).trans k.ef) hnf hef hr.le
    (show r < r+r^2 by nlinarith) (by nlinarith)
  have hm := (measureReal_mono (μ := angular) (cover_tube k hb hzt hr hc)).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl (measureReal_union_le ..)))
  linarith only [hu,hd,disk_mass hb hc.le,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*π by positivity)]

end Liu.Link.ArcTube

/-! ## RadialNets — Inner and outer finite nets from radial projections of the region in the ball -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Rays MeasureTheory Real Metric Finset Layers Filter
local instance : IsProbabilityMeasure angular := angular_prob
variable {a b u v e f n x y : Space} {z t c r A : ℝ} {U : Set Space}
variable {E : Finset (Space × Space)} {V W : Finset Space}

def shadow (U : Set Space) := direction '' (U \ {0})

theorem shadow_subset : shadow U ⊆ unit := by
  rintro _ ⟨x,h,rfl⟩
  exact unit_mem h.2

theorem sample_shadow (hs : U ⊆ ball (0:Space) 1) (hr : 0 < r) (hr' : r ≤ π) :
    ∃ V : Finset Space, ↑V ⊆ shadow U ∧ 3*volume.real U ≤ capArea V r := by
  have hc : 0 < 1-cos r := sub_pos.mpr (by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hr' hr)
  have ht : TotallyBounded (shadow U) :=
    (isCompact_sphere (0:Space) 1).totallyBounded.subset shadow_subset
  obtain ⟨T,hT,hf,hh⟩ := finite_approx_of_totallyBounded ht _ hc
  refine ⟨hf.toFinset,by simpa using hT,?_⟩
  have hsub : U \ {(0:Space)} ⊆ direction ⁻¹' caps hf.toFinset r ∩ ball (0:Space) 1 := by
    intro x hx
    have hu := unit_mem (show x ≠ 0 from hx.2)
    obtain ⟨v,hv,hd⟩ := Set.mem_iUnion₂.mp (hh ⟨x,hx,rfl⟩)
    refine ⟨⟨hu,v,hf.mem_toFinset.mpr hv,?_⟩,hs hx.1⟩
    have hb := real_inner_le_norm (direction x) (direction x-v)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,unit_norm hu,one_mul] at hb
    rw [mem_ball,dist_eq_norm] at hd
    linarith
  have he : U \ {(0:Space)} =ᵐ[volume] U := by
    have hz : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
    filter_upwards [hz] with x hx
    simp [hx]
  have hm := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne)
  rw [measureReal_congr he] at hm
  rw [capArea,angular_real (caps_closed ..).measurableSet,← mul_assoc,
    mul_div_cancel₀ _ (by positivity : 4*π ≠ 0)]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

theorem through_frontier (ho : IsOpen U) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ w ∈ segment ℝ x y, w ∈ frontier U := by
  by_contra! hn
  have h : segment ℝ x y ⊆ U ∪ (closure U)ᶜ := by
    intro w hw
    by_cases h : w ∈ closure U
    · exact .inl (interior_subset (by_contra fun h' => hn w hw ⟨h,h'⟩))
    exact .inr h
  obtain ⟨w,_,hw,hw'⟩ := (convex_segment x y).isPreconnected _ _ ho isClosed_closure.isOpen_compl
    h ⟨x,left_mem_segment ..,hx⟩ ⟨y,right_mem_segment ..,(h (right_mem_segment ..)).resolve_left hy⟩
  exact hw' (subset_closure hw)

theorem sight (hx : x ≠ 0) (_hr : 0 < cos r) :
    cos r ≤ ⟪u,direction x⟫ ↔ cos r*‖x‖ ≤ ⟪u,x⟫ := by
  rw [direction,real_inner_smul_right,le_inv_mul_iff₀ (norm_pos_iff.mpr hx),mul_comm]

theorem sight_segment (hx : x ≠ 0) (hy : y ≠ 0) (hr : 0 < cos r)
    (ha : cos r ≤ ⟪u,direction x⟫) (hb : cos r ≤ ⟪u,direction y⟫)
    {w : Space} (hw : w ∈ segment ℝ x y) : w ≠ 0 ∧ cos r ≤ ⟪u,direction w⟫ := by
  obtain ⟨i,j,hi,hj,he,rfl⟩ := hw
  have h₁ := mul_le_mul_of_nonneg_left ((sight hx hr).mp ha) hi
  have h₂ := mul_le_mul_of_nonneg_left ((sight hy hr).mp hb) hj
  have hn : 0 < i*‖x‖ + j*‖y‖ := by
    rcases hi.eq_or_lt with h|h
    · subst i
      simp only [zero_add] at he
      simpa [he] using norm_pos_iff.mpr hy
    exact add_pos_of_pos_of_nonneg (mul_pos h (norm_pos_iff.mpr hx)) (by positivity)
  have hp : i • x+j • y ≠ 0 := by
    intro hz
    have hh := congrArg (fun w => ⟪u,w⟫) hz
    simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at hh
    linarith only [hh,h₁,h₂,mul_pos hr hn]
  refine ⟨hp,(sight hp hr).mpr ?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have ht := norm_add_le (i • x) (j • y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hi,abs_of_nonneg hj] at ht
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ht hr.le]

end Liu.Link.ArcTube

/-! ## RimOverlap — The overlap of both expansions lies in tubes around the boundary arcs -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Rays MeasureTheory Real Metric Finset Layers Filter
local instance : IsProbabilityMeasure angular := angular_prob
variable {a b u v e f n x y : Space} {z t c r A : ℝ} {U : Set Space}
variable {E : Finset (Space × Space)} {V W : Finset Space}

def Short (E : Finset (Space × Space)) : Prop :=
  ∀ e ∈ E, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ Graph.adjacent e.1 e.2

theorem overlap (ho : IsOpen U) (hu : U ⊆ ball (0:Space) 1) (he : Triangle.Rim U E)
    (hv : ↑V ⊆ shadow U) (hw : ↑W ⊆ shadow (ball (0:Space) 1 \ U)) (hr : 0 < cos r) :
    caps V r ∩ caps W r ⊆ ⋃ e ∈ E, tube e.1 e.2 r := by
  rintro u ⟨⟨hn,v,hv',ha⟩,_,w,hw',hb⟩
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hv hv'
  obtain ⟨y,⟨⟨hy,hy'⟩,hy''⟩,rfl⟩ := hw hw'
  obtain ⟨t,ht,ht'⟩ := through_frontier ho hx hy'
  obtain ⟨hl,hl'⟩ := sight_segment (show x ≠ 0 from hx') (show y ≠ 0 from hy'') hr ha hb ht
  obtain ⟨e,he,he'⟩ := he _ ht' ((convex_ball ..).segment_subset (hu hx) hy ht) hl
  exact Set.mem_iUnion₂.mpr ⟨e,he,hn,_,he',hl'⟩

theorem cost_upper (hs : Short E) (hr : 0 < r) (hh : r ≤ 0.5) :
    4*π*angular.real (⋃ e ∈ E, tube e.1 e.2 r) ≤
    2*(r+r^2)*Triangle.cost E + E.card * (2*π*r^2) := by
  have h := measureReal_biUnion_finset_le (μ := angular) E (fun e => tube e.1 e.2 r)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*π)).trans ?_
  rw [mul_sum,Triangle.cost,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨ha,hb,hc⟩ := hs e he
  exact upper_tube ha hb hc hr hh

theorem sum_upper (ho : IsOpen U) (hu : U ⊆ ball (0:Space) 1) (he : Triangle.Rim U E)
    (hv : ↑V ⊆ shadow U) (hw : ↑W ⊆ shadow (ball (0:Space) 1 \ U)) (hs : Short E)
    (hr : 0 < r) (hh : r ≤ 0.5) :
    capArea V r + capArea W r ≤ 4*π + 2*(r+r^2)*Triangle.cost E + E.card * (2*π*r^2) := by
  have hc : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  have h := measureReal_union_add_inter (μ := angular) (s := caps V r) (caps_closed W r).measurableSet
  have hh' := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := angular) (overlap ho hu he hv hw hc) (measure_ne_top _ _)) (show 0 ≤ 4*π by positivity)
  rw [capArea,capArea,← mul_add,← h,mul_add]
  linarith only [hh',cost_upper hs hr hh,mul_le_mul_of_nonneg_left
    (measureReal_le_one (μ := angular) (s := caps V r ∪ caps W r)) (show 0 ≤ 4*π by positivity)]

theorem pair_upper (H : Isoperimetry)
    (ho : IsOpen U) (hu : U ⊆ ball (0:Space) 1) (he : Triangle.Rim U E)
    (hs : Short E) (hA : A = 3*volume.real U) (hl : 0 < A) (hh : A < 4*π)
    (hr : 0 < r) (hr' : r ≤ 0.5) :
    Layers.grow (r-r^2) A + Layers.grow (r-r^2) (4*π-A) ≤
      4*π + 2*(r+r^2)*Triangle.cost E + E.card * (2*π*r^2) := by
  have hq : r^2 ≤ r := by nlinarith
  have hrπ : r ≤ π/2 := by linarith [pi_gt_three]
  have hrπ' : r ≤ π := by linarith [pi_gt_three]
  obtain ⟨V,hv,hv'⟩ := sample_shadow hu (pow_pos hr 2) (hq.trans hrπ')
  obtain ⟨W,hw,hw'⟩ := sample_shadow
    (show ball (0:Space) 1 \ U ⊆ ball 0 1 from Set.sdiff_subset) (pow_pos hr 2) (hq.trans hrπ')
  have hb := Oler.Edge.full_ball
  rw [volume.addHaar_real_closedBall 0 zero_le_one,one_pow,one_mul] at hb
  rw [measureReal_sdiff hu ho.measurableSet measure_ball_lt_top.ne] at hw'
  apply le_trans _ (sum_upper ho hu he hv hw hs hr hr')
  exact add_le_add
    (growth (H.iso (fun _ ht => unit_norm (shadow_subset (hv ht))) (sq_nonneg r) hrπ)
      (sq_nonneg r) hq hrπ' hl (by linarith only [hv',hA]))
    (growth (H.iso (fun _ ht => unit_norm (shadow_subset (hw ht))) (sq_nonneg r) hrπ)
      (sq_nonneg r) hq hrπ' (sub_pos.mpr hh) (by linarith only [hw',hb,hA]))

end Liu.Link.ArcTube

/-! ## ArcIsoperimetry — Finite-arc isoperimetry from isoperimetric growth of caps -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Rays MeasureTheory Real Metric Finset Layers Filter
local instance : IsProbabilityMeasure angular := angular_prob
variable {a b u v e f n x y : Space} {z t c r A : ℝ} {U : Set Space}
variable {E : Finset (Space × Space)} {V W : Finset Space}

theorem grow_zero (ha : 0 ≤ A) (hb : A ≤ 4*π) : Layers.grow 0 A = A := by
  rw [Layers.grow,add_zero,min_eq_right (show beta A ≤ π from arccos_le_pi _),
    beta_cos ha hb]
  field_simp
  ring

theorem grow_derivative (ha : 0 < A) (hb : A < 4*π) :
    HasDerivAt (fun r => Layers.grow (r-r^2) A) (circle A) 0 := by
  have he : beta A < π := by
    apply arccos_lt_pi.mpr
    have h : A/(2*π) < 2 := by rw [div_lt_iff₀ (by positivity)];linarith
    linarith
  have hd := ((hasDerivAt_id' (0:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).pow 2)).const_add (beta A)
  have hd' := (hd.cos.const_sub 1).const_mul (2*π)
  have hg : ∀ᶠ r : ℝ in 𝓝 0, beta A+(r-r^2) < π :=
    hd.continuousAt.eventually (gt_mem_nhds (show beta A+(0-0^2) < π by simpa using he))
  apply (hd'.congr_of_eventuallyEq (f₁ := fun r => Layers.grow (r-r^2) A) ?_).congr_deriv
  · simp [beta_sin ha.le hb.le]
  filter_upwards [hg] with r hr
  rw [Layers.grow,min_eq_right hr.le]
  rfl

theorem right_order {f g : ℝ → ℝ} {x y : ℝ} (hf : HasDerivAt f x 0)
    (hg : HasDerivAt g y 0) (he : f 0 = g 0)
    (h : ∀ r, 0 < r → r ≤ 0.5 → f r ≤ g r) : x ≤ y := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 0.5 by norm_num))] with r hr hr'
  change 0 < r at hr
  simp only [smul_eq_mul,zero_add,he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h r hr (le_of_lt hr')) le_rfl) (by positivity)

theorem compare (H : Isoperimetry)
    (ho : IsOpen U) (hu : U ⊆ ball (0:Space) 1) (he : Triangle.Rim U E)
    (hs : Short E) (hA : A = 3*volume.real U) (hl : 0 < A) (hh : A < 4*π) :
    circle A ≤ Triangle.cost E := by
  have hp := sub_pos.mpr hh
  have hq : 4*π-A < 4*π := by linarith
  have hd := (grow_derivative hl hh).add (grow_derivative hp hq)
  have h := hasDerivAt_id' (0:ℝ)
  have hb := (((h.add (h.pow 2)).const_mul 2).mul_const (Triangle.cost E)).const_add (4*π)
  have hb' := hb.add (((h.pow 2).const_mul (2*π)).const_mul (E.card:ℝ))
  have hc : circle (4*π-A) = circle A := by rw [circle,circle,sub_sub_cancel,mul_comm]
  have h' := right_order hd hb' (by
    simp [grow_zero hl.le hh.le,grow_zero hp.le hq.le]) (fun _ => pair_upper H ho hu he hs hA hl hh)
  rw [hc] at h'
  norm_num at h'
  linarith

theorem arc_iso (H : Isoperimetry) : Triangle.ArcIso := by
  intro U ho _ hu E he hs
  let A := 3*volume.real U
  change A*(4*π-A) ≤ (Triangle.cost E)^2
  by_cases h : 0 < A
  · by_cases hh : A < 4*π
    · have hp := compare H ho hu he hs (show A = 3*volume.real U from rfl) h hh
      exact (sqrt_le_iff.mp hp).2
    exact (mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (not_lt.mp hh))).trans (sq_nonneg _)
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by linarith [pi_pos])).trans (sq_nonneg _)

end Liu.Link.ArcTube

namespace Liu.Link
open Oler MeasureTheory Triangle

theorem Results.arcs (H : Results) (v : Layers.ParallelLaw) (f : CriticalFlux)
    (h : FiveArcs) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.rim v f (ArcTube.arc_iso v.connected) h hx hne hr

end Liu.Link
