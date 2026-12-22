module

public import Packing.TwoAngle

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-! ## ArcBand — Middle band and two end half-caps of a short spherical tube -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {e f n : Space} {z t c : ℝ}

def band (e f n : Space) (c : ℝ) :=
  unit ∩ {u : Space | ⟪u,e⟫ ≤ 0 ∧ ⟪u,f⟫ ≤ 0 ∧ |⟪u,n⟫| ≤ c}

def endCap (a e : Space) := sector a (-e) (-e) R

theorem band_compact (e f n : Space) (c : ℝ) : IsCompact (band e f n c) := by
  have h (v : Space) : IsClosed {u : Space | ⟪u,v⟫ ≤ 0} :=
    isClosed_le (by fun_prop) continuous_const
  have hh : IsClosed {u : Space | |⟪u,n⟫| ≤ c} := isClosed_le (by fun_prop) continuous_const
  exact (isCompact_sphere (0:Space) 1).inter_right
    ((h e).inter ((h f).inter hh))

theorem end_area (ha : ‖a‖ = 1) (he : ‖e‖ = 1) (hae : ⟪a,e⟫ = 0) :
    4*π*angular.real (endCap a e) = π*(1-R) := by
  have hh : ⟪a,-e⟫ = 0 := by rw [inner_neg_right,hae,neg_zero]
  have hn : ‖-e‖ = 1 := by rwa [norm_neg]
  rw [endCap,sector_area ha hh hh (by linarith [rRange.1]) (by linarith [rRange.2]),
    mul_left_comm,triangle_area ha hn hn,real_inner_self_eq_norm_sq,hn,real_inner_comm a (-e),hh,
    neg_zero,arccos_zero,one_pow,arccos_one]
  ring

theorem disjoint_ae {S T : Set Space} (hn : ‖n‖ = 1)
    (h : ∀ u ∈ S, u ∈ T → ⟪u,n⟫ = 0) : AEDisjoint angular S T := by
  apply measure_mono_null _ (ae_iff.mp (Polar.nontie hn))
  exact fun u hu => not_not.mpr (h u hu.1 hu.2)

theorem band_area (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hn : ‖n‖ = 1)
    (hne : ⟪n,e⟫ = 0) (hnf : ⟪n,f⟫ = 0) (hef : ⟪e,f⟫ = -z)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    2*c*arccos z ≤ 4*π*angular.real (band e f n c) := by
  have aux {w : Space} (hw : ‖w‖ = 1) (h₁ : ⟪w,e⟫ = 0) (h₂ : ⟪w,f⟫ = 0) (x : ℝ)
      (hx : 0 ≤ x) (hx' : x ≤ 1) :
      4*π*angular.real (sector w e f x) = (1-x)*arccos z := by
    have hh := sector_area hw h₁ h₂ hx hx'
    rw [hh,mul_left_comm,triangle_area hw he hf,hef,h₁,real_inner_comm w f,h₂,
      neg_zero,arccos_zero,arccos_neg]
    ring
  have hp := aux hn hne hnf
  have hm := aux (w := -n) (by rwa [norm_neg]) (by simp [hne]) (by simp [hnf])
  have hd : AEDisjoint angular (sector n e f 0) (sector (-n) e f 0) := by
    apply disjoint_ae hn
    intro x hpos hneg
    have h₁ : 0 ≤ ⟪x,n⟫ := hpos.2.2.2
    have h₂ : 0 ≤ ⟪x,-n⟫ := hneg.2.2.2
    rw [inner_neg_right] at h₂
    linarith
  have hsub : sector n e f 0 ∪ sector (-n) e f 0 ⊆
      band e f n c ∪ (sector n e f c ∪ sector (-n) e f c) := by
    intro u h
    have h' : u ∈ unit ∧ ⟪u,e⟫ ≤ 0 ∧ ⟪u,f⟫ ≤ 0 := by
      rcases h with h|h <;> exact ⟨h.1,h.2.1,h.2.2.1⟩
    rcases le_or_gt |⟪u,n⟫| c with hu|hu
    · exact .inl ⟨h'.1,h'.2.1,h'.2.2,hu⟩
    right
    rcases lt_abs.mp hu with hu|hu
    · exact .inl ⟨h'.1,h'.2.1,h'.2.2,hu.le⟩
    exact .inr ⟨h'.1,h'.2.1,h'.2.2,by rw [inner_neg_right]; linarith⟩
  have h := (measureReal_mono (μ := angular) hsub).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl (measureReal_union_le ..)))
  rw [measureReal_union₀ (sector_meas ..).nullMeasurableSet hd] at h
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*π by positivity),
    hp 0 le_rfl zero_le_one,hm 0 le_rfl zero_le_one,hp c hc hc',hm c hc hc']

end Liu.Link.ArcTube

/-! ## ArcFrame — Orthogonal projection of band points onto a short arc -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {e f n : Space} {z t c : ℝ}

def tip (a e : Space) (z t : ℝ) := (-t) • a - z • e

theorem arc_combo {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < ‖u‖) (ht : 0 < t) (he : x • a + y • b = t • u) :
    direction u ∈ Graph.arc a b := by
  have hh : 0 < x+y := by
    by_contra! h
    rw [show x = 0 by linarith,show y = 0 by linarith,zero_smul,zero_smul,add_zero] at he
    exact (smul_ne_zero ht.ne' (norm_pos_iff.mp hu)) he.symm
  let d := (x+y)⁻¹
  have hd : 0 < d := inv_pos.mpr hh
  refine ⟨d • (x • a + y • b),?_,?_⟩
  · rw [smul_add,smul_smul,smul_smul]
    exact ⟨_,_,mul_nonneg hd.le hx,mul_nonneg hd.le hy,by
      rw [← mul_add]; exact inv_mul_cancel₀ hh.ne',rfl⟩
  rw [he,smul_smul,direction,direction,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hd ht),
    smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (mul_pos hd ht).ne',mul_one]

namespace Axis
variable (k : Frame a b e n z t)
include k

theorem tip_data (hzt : z^2+t^2 = 1) :
    let f := tip a e z t
    ‖f‖ = 1 ∧ ⟪b,f⟫ = 0 ∧ ⟪n,f⟫ = 0 ∧ ⟪e,f⟫ = -z := by
  have hea := (real_inner_comm a e).trans k.ae
  have hna := (real_inner_comm a n).trans k.af
  have hne := (real_inner_comm e n).trans k.ef
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [tip]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_sub_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,k.axis,k.east,mul_one,mul_one,sq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right,k.ae]
    linarith
  all_goals
    simp only [tip,k.cut,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      k.ae,hea,hna,hne,real_inner_self_eq_norm_sq,k.axis,k.east]
    ring

theorem projection (hc : 0 ≤ c) (hc' : c < R)
    (hu : u ∈ band e (tip a e z t) n c) :
    ∃ v ∈ Graph.arc a b, R < ⟪u,v⟫ := by
  obtain ⟨hu₀,he,hf,hn⟩ := hu
  let y := ⟪u,a⟫ • a + ⟪u,e⟫ • e
  have hy : ‖y‖^2 = ⟪u,y⟫ := by
    unfold y
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,k.axis,k.east,
      mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,k.ae,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have hn' : R < ‖y‖ := by
    have hh := (sq_lt_sq₀ (abs_nonneg _) (by linarith : 0 ≤ R)).mpr (hn.trans_lt hc')
    rw [sq_abs] at hh
    apply (sq_lt_sq₀ (by linarith [rRange.1] : 0 ≤ R) (norm_nonneg _)).mp
    rw [hy]
    unfold y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [hh,R_sq,k.parseval (unit_norm hu₀)]
  have hp : 0 < ‖y‖ := by linarith [rRange.1]
  refine ⟨direction y,arc_combo (neg_nonneg.mpr hf) (neg_nonneg.mpr he) hp k.mp ?_,?_⟩
  · unfold tip y
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,k.cut]
    module
  rw [direction,real_inner_smul_right,lt_inv_mul_iff₀ hp,← hy,pow_two]
  exact mul_lt_mul_of_pos_left hn' hp

theorem sample (hc : 0 ≤ c) (hc' : c < R) :
    ∃ W : Finset Space, ↑W ⊆ Graph.arc a b ∧ band e (tip a e z t) n c ⊆ caps W (π/4) := by
  let U := fun v : Graph.arc a b => {u : Space | cos (π/4) < ⟪u,v.val⟫}
  have ho : ∀ v, IsOpen (U v) := fun _ => isOpen_lt continuous_const (by fun_prop)
  have he : cos (π/4) = R := by
    rw [cos_pi_div_four,← sq_eq_sq₀ (by positivity) (by linarith [rRange.1] : 0 ≤ R),
      R_sq,div_pow,sq_sqrt (by norm_num)]
    norm_num
  have hs : band e (tip a e z t) n c ⊆ ⋃ v, U v := by
    intro u hu
    obtain ⟨v,hv,h⟩ := projection k hc hc' hu
    exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩,he.trans_lt h⟩
  obtain ⟨T,ht⟩ := (band_compact ..).elim_finite_subcover U ho hs
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro v hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact w.property
  intro u hu
  obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (ht hu)
  exact ⟨hu.1,v.val,mem_image_of_mem _ hv,le_of_lt h⟩

end Axis
end Liu.Link.ArcTube

/-! ## ArcArea — Area lower bound within a single component after finite sampling -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {e f n : Space} {z t c : ℝ}

theorem quarter : cos (π/4) = R := by
  rw [cos_pi_div_four,← sq_eq_sq₀ (by positivity) (by linarith [rRange.1] : 0 ≤ R),
    R_sq,div_pow,sq_sqrt (by norm_num)]
  norm_num

theorem endpoint {S : Set Space} (h : disk a (π/4) ⊆ S) (e : Space) :
    endCap a e ⊆ S := by
  intro u hu
  exact h ⟨hu.1,quarter.trans_le hu.2.2.2⟩

theorem disjoint_ends (k : Frame a b e n z t) :
    Disjoint (endCap a e) (endCap b (tip a e z t)) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have he : ⟪u,-e⟫ ≤ 0 := hu.2.1
  have hf : ⟪u,-tip a e z t⟫ ≤ 0 := hv.2.1
  rw [inner_neg_right] at he
  rw [inner_neg_right,tip,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hf
  have hp : 0 < ⟪u,a⟫ := lt_of_lt_of_le (by linarith [rRange.1] : 0 < R) hu.2.2.2
  linarith only [hf,mul_pos k.mp hp,mul_nonneg k.sp.le (neg_nonpos.mp he)]

theorem combined {S : Set Space} (k : Frame a b e n z t) (hb : ‖b‖ = 1)
    (hzt : z^2+t^2 = 1) (hc : 0 ≤ c) (hc' : c < R)
    (h₁ : disk a (π/4) ⊆ S) (h₂ : disk b (π/4) ⊆ S)
    (h₃ : band e (tip a e z t) n c ⊆ S) :
    2*π*(1-R) + 2*c*arccos z ≤ 4*π*angular.real S := by
  let f := tip a e z t
  obtain ⟨hf,hbf,hnf,hef⟩ := Axis.tip_data k hzt
  have hne : ⟪n,e⟫ = 0 := (real_inner_comm _ _).trans k.ef
  have hm := band_area k.east hf k.north hne hnf hef hc (by linarith [rRange.2])
  have hh : AEDisjoint angular (band e f n c) (endCap a e) := by
    apply disjoint_ae k.east
    intro u hu hv
    have he : ⟪u,-e⟫ ≤ 0 := hv.2.1
    rw [inner_neg_right] at he
    exact le_antisymm hu.2.1 (neg_nonpos.mp he)
  have hd : AEDisjoint angular (band e f n c ∪ endCap a e) (endCap b f) := by
    apply disjoint_ae hf
    intro u hu hv
    rcases hu with hu|hu
    · have he : ⟪u,-f⟫ ≤ 0 := hv.2.1
      rw [inner_neg_right] at he
      exact le_antisymm hu.2.2.1 (neg_nonpos.mp he)
    exact (Set.disjoint_left.mp (disjoint_ends k) hu hv).elim
  have hs : band e f n c ∪ endCap a e ∪ endCap b f ⊆ S :=
    Set.union_subset (Set.union_subset h₃ (endpoint h₁ _)) (endpoint h₂ _)
  have hl := measureReal_mono (μ := angular) hs
  rw [measureReal_union₀ (show MeasurableSet (endCap b f) from sector_meas ..).nullMeasurableSet hd,
    measureReal_union₀ (show MeasurableSet (endCap a e) from sector_meas ..).nullMeasurableSet hh] at hl
  unfold f at hl
  linarith only [end_area k.axis k.east k.ae,end_area hb hf hbf,hm,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*π by positivity)]

theorem extension (hx : UnitSet X) (hp : p ∈ X) (D : Bridged X p V)
    (ha : a ∈ neighbours X p) (hb : b ∈ neighbours X p)
    (hh : 0 ≤ ⟪a,b⟫) {W : Finset Space} (hw : ↑W ⊆ Graph.arc a b) :
    Bridged X p (V ∪ W) ∧ caps W (π/4) ⊆ part (V ∪ W) (π/4) a := by
  have hn := (D.dirs.2 a (D.dirs.1 ha)).1
  refine ⟨⟨⟨D.dirs.1.trans subset_union_left,?_⟩,?_,fun _ hu _ hv h =>
    mem_union_left _ (D.joins _ hu _ hv h)⟩,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact D.dirs.2 v h
    obtain ⟨hn,ht,_⟩ := short_arc hx hp ha hb hh (hw h)
    exact ⟨hn,ht⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact D.attached v h
    exact ⟨a,ha,(short_arc hx hp ha hb hh (hw h)).2.2⟩
  rintro u ⟨hu,v,hv,he⟩
  obtain ⟨hn',_,hd⟩ := short_arc hx hp ha hb hh (hw hv)
  rw [same_quarter (mem_union_left W (D.dirs.1 ha)) (mem_union_right V hv) hn hn' hd]
  exact part_disk (mem_union_right V hv) hn' (by rw [quarter]; linarith [rRange.1]) ⟨hu,he⟩

theorem short_bound (hx : UnitSet X) (hp : p ∈ X) (D : Bridged X p V)
    (ha : a ∈ neighbours X p) (hb : b ∈ neighbours X p)
    (hh : 0 < ⟪a,b⟫) (hh' : ⟪a,b⟫ < 1) (hc : 0 ≤ c) (hc' : c < R) :
    ∃ U, V ⊆ U ∧ Bridged X p U ∧
      2*π*(1-R) + 2*c*arccos ⟪a,b⟫ ≤ 4*π*angular.real (part U (π/4) a) := by
  have han := (D.dirs.2 a (D.dirs.1 ha)).1
  have hbn := (D.dirs.2 b (D.dirs.1 hb)).1
  have ht : 0 < 1-⟪a,b⟫^2 := by nlinarith
  have he : ⟪a,b⟫^2+(√(1-⟪a,b⟫^2))^2 = 1 := by rw [sq_sqrt ht.le]; ring
  obtain ⟨e,n,k⟩ := make_frame han hbn hh (sqrt_pos.mpr ht) rfl he
  obtain ⟨W,hw,hcW⟩ := Axis.sample k hc hc'
  obtain ⟨D',hD'⟩ := extension hx hp D ha hb hh.le hw
  refine ⟨_,subset_union_left,D',combined k hbn he hc hc' ?_ ?_ (hcW.trans hD')⟩
  · exact part_disk (D'.dirs.1 ha) han (by rw [quarter]; linarith [rRange.1])
  rw [same_quarter (D'.dirs.1 ha) (D'.dirs.1 hb) han hbn hh.le]
  exact part_disk (D'.dirs.1 hb) hbn (by rw [quarter]; linarith [rRange.1])

end Liu.Link.ArcTube

/-! ## ArcSamples — Simultaneous sampling for all pairs of weighted directions -/
namespace Liu.Link.ArcTube
open Flux LensArea Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}
local instance : IsProbabilityMeasure angular := angular_prob
variable {e f n : Space} {z t c : ℝ}

open Graph

theorem wide (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : ⟪a,b⟫ ≤ 0)
    {S : Set Space} (h₁ : disk a (π/4) ⊆ S) (h₂ : disk b (π/4) ⊆ S) :
    2*(2*π*(1-R)) ≤ 4*π*angular.real S := by
  have hn : 0 < ‖a-b‖ := by
    have he := norm_sub_sq_real a b
    rw [ha,hb] at he
    nlinarith [norm_nonneg (a-b)]
  have hd : AEDisjoint angular (disk a (π/4)) (disk b (π/4)) := by
    apply disjoint_ae (unit_norm (unit_mem (norm_pos_iff.mp hn)))
    intro u hu hv
    have hp := abs_real_inner_le_norm u (a+b)
    rw [unit_norm hu.1,one_mul,inner_add_right] at hp
    have he : ‖a+b‖ ≤ 2*R := by
      apply le_of_sq_le_sq _ (by linarith [rRange.1])
      rw [norm_add_sq_real,ha,hb]
      linarith [R_sq]
    rw [direction,real_inner_smul_right,inner_sub_right]
    have hx : R ≤ ⟪u,a⟫ := quarter.symm.trans_le hu.2
    have hy : R ≤ ⟪u,b⟫ := quarter.symm.trans_le hv.2
    rw [show ⟪u,a⟫ - ⟪u,b⟫ = 0 by linarith [(abs_le.mp hp).2],mul_zero]
  have hl := measureReal_mono (μ := angular) (Set.union_subset h₁ h₂)
  rw [measureReal_union₀ (disk_closed ..).measurableSet.nullMeasurableSet hd] at hl
  unfold disk at hl
  have hR : 0 ≤ R := by linarith [rRange.1]
  have hR' : R ≤ 1 := by linarith [rRange.2]
  rw [quarter,cap_measure ha hR hR',cap_measure hb hR hR'] at hl
  linarith only [mul_le_mul_of_nonneg_left hl pi_pos.le]

theorem part_mono {U : Finset Space} (hv : V ⊆ U) (s : ℝ) (a : Space) :
    part V s a ⊆ part U s a := by
  apply connectedComponentIn_mono
  rintro _ ⟨hu,v,h,h'⟩
  exact ⟨hu,v,hv h,h'⟩

def ShortTest (p : Space) (V : Finset Space) (c : ℝ) (i : Space × Space) : Prop :=
  i.1 ≠ i.2 → 0 < ⟪ray p i.1,ray p i.2⟫ →
    2*π*(1-R)+2*c*arccos ⟪ray p i.1,ray p i.2⟫ ≤
      4*π*angular.real (part V (π/4) (ray p i.1))

theorem sample_all (hx : UnitSet X) (hp : p ∈ X) (D : Bridged X p V)
    (hc : 0 ≤ c) (hc' : c < R) (I : Finset (Space × Space))
    (hi : I ⊆ weighted X p ×ˢ weighted X p) :
    ∃ U, V ⊆ U ∧ Bridged X p U ∧ ∀ i ∈ I, ShortTest p U c i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨V,Finset.Subset.refl _,D,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨U,hu,du,hs⟩ := ih ((subset_insert ..).trans hi)
    obtain ⟨hq,hz⟩ := mem_product.mp (hi (mem_insert_self i I))
    by_cases h : i.1 ≠ i.2 ∧ 0 < ⟪ray p i.1,ray p i.2⟫
    · obtain ⟨W,hw,dw,ht⟩ := short_bound hx hp du (weighted_true hq) (weighted_true hz)
        h.2 (by linarith [Graph.scalar hx hp hq hz h.1]) hc hc'
      refine ⟨W,hu.trans hw,dw,?_⟩
      intro j hj hne hh
      rcases mem_insert.mp hj with rfl|hj
      · exact ht
      exact (hs j hj hne hh).trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (part_mono hw _ _)) (by positivity))
    refine ⟨U,hu,du,?_⟩
    intro j hj hne hh
    rcases mem_insert.mp hj with rfl|hj
    · exact (h ⟨hne,hh⟩).elim
    exact hs j hj hne hh

def PairAreas (X : Finset Space) (p : Space) (U : Finset Space) (c : ℝ) : Prop :=
  ∀ q ∈ weighted X p, ∀ w ∈ weighted X p, q ≠ w →
    part U (π/4) (ray p q) = part U (π/4) (ray p w) →
    2*π*(1-R)+2*c*(π/3-0.24*(2-(kiss ‖q-p‖ + kiss ‖w-p‖))) ≤
      4*π*angular.real (part U (π/4) (ray p q))

theorem pair_areas (hx : UnitSet X) (hp : p ∈ X) (D : Bridged X p V)
    (hc : 0 ≤ c) (hc' : c < R) :
    ∃ U, V ⊆ U ∧ Bridged X p U ∧ PairAreas X p U c := by
  obtain ⟨U,hu,du,hs⟩ := sample_all hx hp D hc hc'
    (weighted X p ×ˢ weighted X p) (Finset.Subset.refl _)
  refine ⟨U,hu,du,?_⟩
  intro q hq w hw hne he
  rcases lt_or_ge 0 ⟪ray p q,ray p w⟫ with h|h
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pair_angle hx hp hq hw hne) (by positivity)))
      (hs (q,w) (mem_product.mpr ⟨hq,hw⟩) hne h)
  have ht : 0 < cos (π/4) := by rw [quarter]; linarith [rRange.1]
  have hb := part_disk (du.dirs.1 (weighted_true hw)) (ray_unit hw) ht
  rw [← he] at hb
  refine le_trans ?_ (wide (ray_unit hq) (ray_unit hw) h
    (part_disk (du.dirs.1 (weighted_true hq)) (ray_unit hq) ht) hb)
  have hm : 0 ≤ 2-(kiss ‖q-p‖+kiss ‖w-p‖) := by
    linarith [kiss_le_one (lengths hx hp hq).1,kiss_le_one (lengths hx hp hw).1]
  linarith only [mul_nonneg hc hm,mul_le_mul_of_nonneg_right hc'.le pi_pos.le,
    mul_lt_mul_of_pos_right rRange.2 pi_pos, pi_pos]

end Liu.Link.ArcTube
