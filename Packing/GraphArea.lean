module

public import Packing.LightPayment

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-! ## WeightedGraph — Separation and total length bounds for weighted directions in Section 9 -/
namespace Liu.Link.Graph
open Oler Oler.Rays Real Metric Finset

def theta := 34*π/180
def weighted (X : Finset Space) (p : Space) := (X.erase p).filter fun q => ‖q-p‖ < 1.26
def ray (p q : Space) := direction (q-p)
def adjacent (v w : Space) := cos (2*theta) ≤ ⟪v,w⟫

variable {X : Finset Space} {p q z v w : Space} {x y : ℝ}

set_option maxHeartbeats 700000 in
theorem cos34 : 0.829 < cos theta := by
  have hh : theta ≤ 0.59342 := by unfold theta; linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold theta; positivity)
    (by linarith [pi_gt_three]) hh)
  refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 700000 in
theorem cos46 : 0.686 < cos (46*π/180) := by
  have hh : 46*π/180 ≤ 0.803 := by linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_gt_three]) hh)
  refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cos68 : 0.374 < cos (2*theta) := by rw [cos_two_mul]; nlinarith [cos34]

theorem ray_unit (h : q ∈ weighted X p) : ‖ray p q‖ = 1 := by
  have hn := (mem_erase.mp (mem_filter.mp h).1).1
  simpa [unit,mem_sphere,ray] using unit_mem (sub_ne_zero.mpr hn)

theorem lengths (hx : UnitSet X) (hp : p ∈ X) (h : q ∈ weighted X p) :
    1 ≤ ‖q-p‖ ∧ ‖q-p‖ ≤ 1.26 := by
  obtain ⟨hq,hh⟩ := mem_filter.mp h
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  exact ⟨by nlinarith [hx hq hp hn,norm_nonneg (q-p)],hh.le⟩

theorem law (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ weighted X p)
    (hz : z ∈ weighted X p) (hn : q ≠ z) :
    2*‖q-p‖*‖z-p‖*⟪ray p q,ray p z⟫ ≤ ‖q-p‖^2+‖z-p‖^2-1 := by
  have ha : 0 < ‖q-p‖ := by linarith [(lengths hx hp hq).1]
  have hb : 0 < ‖z-p‖ := by linarith [(lengths hx hp hz).1]
  have h := hx (mem_erase.mp (mem_filter.mp hq).1).2 (mem_erase.mp (mem_filter.mp hz).1).2 hn
  change 1 ≤ ‖q-z‖^2 at h
  rw [← sub_sub_sub_cancel_right q z p,norm_sub_sq_real] at h
  rw [ray,ray,direction,direction,real_inner_smul_left,real_inner_smul_right]
  field_simp
  linarith

theorem length_sum (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ weighted X p)
    (hz : z ∈ weighted X p) (hn : q ≠ z) :
    ⟪ray p q,ray p z⟫ ≤ (1+(‖q-p‖+‖z-p‖-2))/2 := by
  have ha := (lengths hx hp hq).1
  have hb := (lengths hx hp hz).1
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖q-p‖*‖z-p‖ by positivity)
  linarith only [law hx hp hq hz hn,mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ ‖q-p‖+‖z-p‖+1 by positivity)]

theorem scalar (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ weighted X p)
    (hz : z ∈ weighted X p) (hn : q ≠ z) :
    ⟪ray p q,ray p z⟫ ≤ 0.686 := by
  obtain ⟨ha,ha'⟩ := lengths hx hp hq
  obtain ⟨hb,hb'⟩ := lengths hx hp hz
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖q-p‖*‖z-p‖ by positivity)
  linarith only [law hx hp hq hz hn,
    mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 1.26+‖q-p‖-2*0.686*‖z-p‖ by linarith),
    mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1.26+‖z-p‖-2*0.686*1.26 by linarith)]

theorem separation (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ weighted X p)
    (hz : z ∈ weighted X p) (hn : q ≠ z) :
    46*π/180 ≤ arccos ⟪ray p q,ray p z⟫ := by
  have h := arccos_le_arccos ((scalar hx hp hq hz hn).trans cos46.le)
  rwa [arccos_cos (by positivity) (by linarith [pi_pos])] at h

theorem injection (hx : UnitSet X) (hp : p ∈ X) : Set.InjOn (ray p) (weighted X p) := by
  intro q hq z hz he
  by_contra hn
  have h := scalar hx hp hq hz hn
  rw [he,real_inner_self_eq_norm_sq,ray_unit hz] at h
  norm_num at h

theorem two_bound (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ weighted X p)
    (hz : z ∈ weighted X p) (hn : q ≠ z)
    {V : Finset Space} (hv : Flux.Directions X p V) (hw : w ∈ V)
    (hh : 132*π/180 ≤ arccos ⟪ray p z,w⟫) (hk : 132*π/180 ≤ arccos ⟪w,ray p q⟫) :
    4*π*angular.real (Flux.zeros V) ≤ 50*π/180 :=
  Flux.Polar.two_components (ray_unit hq) (ray_unit hz) (hv.2 w hw).1
    (hv.1 (mem_image_of_mem (ray p) (mem_filter.mp hq).1))
    (hv.1 (mem_image_of_mem (ray p) (mem_filter.mp hz).1)) hw
    (separation hx hp hq hz hn) hh hk

end Liu.Link.Graph

/-! ## Degree — Degree bound by cyclic angle summation and a secant estimate -/
namespace Liu.Link.Graph
open Oler Real Metric Finset Lens

private theorem chord_line {x t : ℝ} (hx : 0.374 ≤ x) (hu : x ≤ 0.686) (ht : 0 ≤ t)
    (he : x^2+t^2 = 1) : 1.166-0.64*x ≤ t := by
  apply le_of_sq_le_sq _ ht
  linarith only [he,hx,hu,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]

private theorem corner {x y : ℝ} (hx : 0.374 ≤ x) (hu : x ≤ 0.686)
    (hy : 0.374 ≤ y) (hv : y ≤ 0.686) :
    0.686 ≤ x*y + 0.64*(1.166-0.64*x)*(1.166-0.64*y) := by
  have h₁ : 0.686 ≤ 0.374*y + 0.64*(1.166-0.64*0.374)*(1.166-0.64*y) := by linarith
  have h₂ : 0.686 ≤ 0.686*y + 0.64*(1.166-0.64*0.686)*(1.166-0.64*y) := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]

variable {X : Finset Space} {p q : Space} {u v w : Space}

private theorem coord (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {f : Space → Point} (hi : ∀ x y, d2 (f x) (f y) = ‖x-y‖^2)
    (hl : f 0 = (-1/2,0)) (hr : f u = (1/2,0)) :
    (f v).1 = ⟪u,v⟫ - 1/2 ∧ ⟪u,v⟫^2 + ‖(f v).2‖^2 = 1 := by
  have ha := hi 0 v
  have hb := hi u v
  rw [hl,zero_sub,norm_neg,hv] at ha
  rw [hr,norm_sub_sq_real,hu,hv] at hb
  simp only [d2,zero_sub,norm_neg] at ha hb
  have he : (f v).1 = ⟪u,v⟫ - 1/2 := by linarith
  rw [he] at ha
  exact ⟨he,by linarith⟩

private theorem azimuth (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {f : Space → Point} (hi : ∀ x y, d2 (f x) (f y) = ‖x-y‖^2)
    (hl : f 0 = (-1/2,0)) (hr : f u = (1/2,0))
    (hv₁ : adjacent u v) (hv₂ : ⟪u,v⟫ ≤ 0.686)
    (hw₁ : adjacent u w) (hw₂ : ⟪u,w⟫ ≤ 0.686) (h : ⟪v,w⟫ ≤ 0.686) :
    cos ((z (f v)).arg - (z (f w)).arg) ≤ 0.64 := by
  obtain ⟨ha,hb⟩ := coord hu hv hi hl hr
  obtain ⟨hc,hd⟩ := coord hu hw hi hl hr
  have hv' := cos68.le.trans hv₁
  have hw' := cos68.le.trans hw₁
  have he := hi v w
  rw [polar,ha,hc,norm_sub_sq_real,hv,hw] at he
  have hx := chord_line hv' hv₂ (norm_nonneg _) hb
  have hy := chord_line hw' hw₂ (norm_nonneg _) hd
  have hx' : 0 < 1.166-0.64*⟪u,v⟫ := by linarith
  have hy' : 0 < 1.166-0.64*⟪u,w⟫ := by linarith
  have hm := mul_le_mul hx hy hy'.le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (mul_pos (hx'.trans_le hx) (hy'.trans_le hy))
  linarith only [hb,hd,he,h,hm,corner hv' hv₂ hw' hw₂]

def linked (p : Space) (T : Finset Space) (q : Space) :=
  (T.erase q).filter fun z => adjacent (ray p q) (ray p z)

set_option maxHeartbeats 800000 in
theorem degree (hx : UnitSet X) (hp : p ∈ X) {T : Finset Space}
    (hs : T ⊆ weighted X p) (hq : q ∈ T) : (linked p T q).card ≤ 7 := by
  let S := linked p T q
  let u := ray p q
  have hu : ‖u‖ = 1 := ray_unit (hs hq)
  obtain ⟨f,hi,hl,hr⟩ := axis 0 u
  rw [zero_sub,norm_neg,hu,← neg_div] at hl
  rw [zero_sub,norm_neg,hu] at hr
  let φ := fun x => (z (f (ray p x))).arg
  have hf : ∀ x, -π ≤ φ x ∧ φ x ≤ π :=
    fun _ => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have hw (x : Space) (h : x ∈ S) :
      x ∈ weighted X p ∧ adjacent u (ray p x) ∧ ⟪u,ray p x⟫ ≤ 0.686 := by
    obtain ⟨hn,h⟩ := mem_filter.mp h
    obtain ⟨hne,hm⟩ := mem_erase.mp hn
    exact ⟨hs hm,h,scalar hx hp (hs hq) (hs hm) hne.symm⟩
  have ha : 0.64 < cos 0.8 := by
    refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  by_contra! hh
  have hk : 8 ≤ S.card := hh
  have h₂ : 2 ≤ S.card := by omega
  have hsum : S.card*0.8 ≤ 2*π := by
    simpa only [zero_mul,sub_zero] using Angles.cyclic S φ (fun _ => 0) 0.8 0 h₂ hf (by
      intro a h₁ b h₂ hn g hg he
      obtain ⟨h₁,h₃,h₄⟩ := hw a h₁
      obtain ⟨h₂,h₅,h₆⟩ := hw b h₂
      have hm := azimuth hu (ray_unit h₁) (ray_unit h₂) hi hl hr h₃ h₄ h₅ h₆
        (scalar hx hp h₁ h₂ hn)
      rw [zero_mul,sub_zero]
      by_contra! hb
      exact ha.not_ge ((cos_le_cos_of_nonneg_of_le_pi hg (by linarith [pi_gt_three])
        hb.le).trans (he.le.trans hm)))
  have hk' : (8:ℝ) ≤ S.card := by exact_mod_cast hk
  linarith [pi_lt_d6]

end Liu.Link.Graph

/-! ## NoCrossing — Noncrossing short great-circle arcs and the three-direction exclusion in Section 11 -/
namespace Liu.Link.Graph
open Oler Oler.Rays Real Finset

variable {a b c d x y : Space}

def arc (a b : Space) := direction '' segment ℝ a b

theorem chord (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : adjacent a b)
    (hx : x ∈ segment ℝ a b) : cos theta ≤ ‖x‖ := by
  obtain ⟨u,v,hu,hv,he,rfl⟩ := hx
  have ht : 0 ≤ cos theta := by linarith [cos34]
  have hm := mul_le_mul_of_nonneg_left (show cos (2*theta) ≤ ⟪a,b⟫ from h) (mul_nonneg hu hv)
  rw [cos_two_mul] at hm
  have hd := mul_nonneg (sq_nonneg (u-v)) (sub_nonneg.mpr
    (show cos theta^2 ≤ 1 by nlinarith [cos_le_one theta]))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv,ha,hb]
  linarith only [hd,hm,congrArg (fun t => (t^2-1)*cos theta^2) he]

private theorem combo (ha : ⟪a,x⟫ ≤ 0.686) (hb : ⟪b,x⟫ ≤ 0.686)
    (hy : y ∈ segment ℝ a b) : ⟪y,x⟫ ≤ 0.686 := by
  obtain ⟨u,v,hu,hv,he,rfl⟩ := hy
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,he]

private theorem unequal (hx : cos theta ≤ ‖x‖) (hy : cos theta ≤ ‖y‖)
    (h : ⟪x,y⟫ ≤ 0.686) : direction x ≠ direction y := by
  have hp : 0 < ‖x‖ := by linarith [cos34]
  have hq : 0 < ‖y‖ := by linarith [cos34]
  intro he
  have hu : ‖direction y‖ = 1 := by
    simpa [unit,Metric.mem_sphere] using unit_mem (norm_pos_iff.mp hq)
  have hk : ⟪direction x,direction y⟫ = 1 := by rw [he,real_inner_self_eq_norm_sq,hu,one_pow]
  rw [direction,direction,real_inner_smul_left,real_inner_smul_right] at hk
  field_simp at hk
  nlinarith [cos34,mul_le_mul hx hy (by linarith [cos34]) hp.le]

theorem disjoint_arcs (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : adjacent a b) (hcd : adjacent c d)
    (hac : ⟪a,c⟫ ≤ 0.686) (had : ⟪a,d⟫ ≤ 0.686)
    (hbc : ⟪b,c⟫ ≤ 0.686) (hbd : ⟪b,d⟫ ≤ 0.686) :
    Disjoint (arc a b) (arc c d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact unequal (chord hc hd hcd hy) (chord ha hb hab hx)
    (combo ((real_inner_comm x c).le.trans (combo hac hbc hx))
      ((real_inner_comm x d).le.trans (combo had hbd hx)) hy) he

theorem avoids (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : adjacent a b) (hac : ⟪a,c⟫ ≤ 0.686) (hbc : ⟪b,c⟫ ≤ 0.686) :
    c ∉ arc a b := by
  rintro ⟨x,hx,he⟩
  exact unequal (chord ha hb hab hx) (by rw [hc]; exact cos_le_one _)
    (combo hac hbc hx) (by simpa [direction,hc] using he)

theorem no_three_far (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : 132*π/180 ≤ arccos ⟪a,b⟫) (hbc : 132*π/180 ≤ arccos ⟪b,c⟫)
    (hca : 132*π/180 ≤ arccos ⟪c,a⟫) : False := by
  have hl {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (h : 132*π/180 ≤ arccos ⟪v,w⟫) : ⟪v,w⟫ < -(1/2:ℝ) := by
    have hp := abs_real_inner_le_norm v w
    rw [hv,hw,one_mul] at hp
    have hh := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π-π/3 by linarith [pi_pos]) (arccos_le_pi ⟪v,w⟫)
      (show π-π/3 < arccos ⟪v,w⟫ by linarith [pi_pos])
    rwa [cos_arccos (abs_le.mp hp).1 (abs_le.mp hp).2,cos_pi_sub,cos_pi_div_three] at hh
  have hh := sq_nonneg ‖a+b+c‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,ha,hb,hc,real_inner_comm c a] at hh
  linarith only [hh,hl ha hb hab,hl hb hc hbc,hl hc ha hca]

end Liu.Link.Graph

/-! ## CapUnion — Inclusion-exclusion for cap unions and the nonedge case -/
namespace Liu.Link.Graph
open Oler Oler.Rays Real MeasureTheory Metric Finset
local instance : IsProbabilityMeasure angular := angular_prob
variable {X T : Finset Space} {p q z : Space}

def cap (p q : Space) := unit ∩ {u : Space | cos theta ≤ ⟪u,ray p q⟫}

theorem measurable_cap (p q : Space) : MeasurableSet (cap p q) :=
  unit_meas.inter (isClosed_le (continuous_const (y := cos theta))
    (continuous_id.inner (continuous_const (y := ray p q)))).measurableSet

set_option maxHeartbeats 700000 in
theorem area34 : 1.07418 < 2*π*(1-cos theta) := by
  have hl : 0.593411 ≤ theta := by unfold theta; linarith [pi_gt_d6]
  have hu : theta ≤ π := by unfold theta; linarith [pi_pos]
  have hc : cos theta < 0.8290385 := by
    apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) hu hl)
    refine lt_trans (cos_lt_sum (by norm_num) (n := 5) ⟨2,rfl⟩ (by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [pi_gt_d6,mul_lt_mul_of_pos_left hc pi_pos]

theorem intersects (hq : q ∈ weighted X p) (hz : z ∈ weighted X p)
    (h : (cap p q ∩ cap p z).Nonempty) : adjacent (ray p q) (ray p z) := by
  obtain ⟨u,⟨hu,h₁⟩,_,h₂⟩ := h
  have hu' : ‖u‖ = 1 := by simpa [unit,mem_sphere] using hu
  have ha := real_inner_le_norm u (ray p q+ray p z)
  rw [hu',one_mul,inner_add_right] at ha
  have hb := pow_le_pow_left₀ (show 0 ≤ 2*cos theta by linarith [cos34])
    (show 2*cos theta ≤ ‖ray p q+ray p z‖ by
      change cos theta ≤ ⟪u,ray p q⟫ at h₁
      change cos theta ≤ ⟪u,ray p z⟫ at h₂
      linarith) 2
  rw [norm_add_sq_real,ray_unit hq,ray_unit hz] at hb
  rw [adjacent,cos_two_mul]
  linarith

/-- Ordered pairs count off-diagonal terms twice. -/
theorem pair_sum (A : Space → Set Space) (W : Space → Space → ℝ)
    (hm : ∀ i, MeasurableSet (A i)) (hd : ∀ i, W i i = 0)
    (hs : ∀ i j, W i j = W j i)
    (hw : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 4*π*angular.real (A i ∩ A j) ≤ W i j) :
    (∑ i ∈ T, 4*π*angular.real (A i)) - (∑ i ∈ T, ∑ j ∈ T, W i j)/2 ≤
      4*π*angular.real (⋃ i ∈ T, A i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ht := ih (fun a ha b hb => hw a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    let U := ⋃ j ∈ T, A j
    have h₁ : 4*π*angular.real (U ∩ A i) ≤ ∑ j ∈ T, W j i := by
      unfold U
      rw [Set.iUnion₂_inter]
      refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le T
        (fun j => A j ∩ A i)) (by positivity : 0 ≤ 4*π)).trans ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun j hj => hw j (mem_insert_of_mem hj) i (mem_insert_self ..)
        (ne_of_mem_of_not_mem hj hi)
    have h₂ := measureReal_union_add_inter (μ := angular) (s := U) (hm i) (measure_ne_top _ _) (measure_ne_top _ _)
    have he : (⋃ j ∈ insert i T, A j) = U ∪ A i := by
      ext x
      simp only [Set.mem_iUnion,mem_insert,U,Set.mem_union]
      grind
    rw [he,sum_insert hi,sum_insert hi,sum_insert hi,hd,zero_add]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,show (∑ j ∈ T, W i j) = ∑ j ∈ T, W j i from
      sum_congr rfl (fun j _ => hs _ _)]
    change _ ≤ 4*π*angular.real U at ht
    linarith only [ht,h₁,congrArg (fun z => 4*π*z) h₂]

end Liu.Link.Graph

/-! ## GraphArea — Equation (9.1) from lens area and edge count -/
namespace Liu.Link.Graph
open Oler Oler.Local Oler.Rays Real MeasureTheory Metric Finset
local instance : IsProbabilityMeasure angular := angular_prob

variable {X T : Finset Space} {p q z : Space} {E : ℝ}

def edge (p q z : Space) := z ≠ q ∧ adjacent (ray p q) (ray p z)
def charge (p q z : Space) := if edge p q z then 0.05514/2+0.425*(‖q-p‖-1) else 0
def weight (p : Space) (T : Finset Space) := ∑ q ∈ T, kiss ‖q-p‖
def totalDegree (p : Space) (T : Finset Space) := ∑ q ∈ T, ((linked p T q).card:ℝ)

theorem total_weight (X : Finset Space) (p : Space) : weight p (weighted X p) = 12-kappa X p := by
  rw [weight,weighted,sum_filter,kappa,sub_sub_cancel]
  apply sum_congr rfl
  intro q _
  rw [value,norm_sub_rev p q]
  split
  · rfl
  next h => unfold kiss; exact (max_eq_left (by linarith)).symm

theorem link_sum (p q : Space) (T : Finset Space) :
    (∑ z ∈ T, charge p q z) = (linked p T q).card*(0.05514/2+0.425*(‖q-p‖-1)) := by
  have he : T.filter (edge p q) = linked p T q := by
    ext
    simp [linked,edge,and_comm,and_assoc]
  unfold charge
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]

theorem degree_weight (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (he : totalDegree p T ≤ 2*E) :
    (∑ q ∈ T, ∑ z ∈ T, charge p q z) ≤
      0.05514*E + 0.425*0.26*min ((T.card:ℝ)-1) 7 * (T.card-weight p T) := by
  have hu (q : Space) (hq : q ∈ T) : ((linked p T q).card:ℝ) ≤ min ((T.card:ℝ)-1) 7 := by
    refine le_min ?_ (by exact_mod_cast degree hx hp ht hq)
    have h : (linked p T q).card ≤ (T.erase q).card := card_le_card (filter_subset _ _)
    rw [card_erase_of_mem hq] at h
    have hh : 1 ≤ T.card := card_pos.mpr ⟨q,hq⟩
    have h' : ((linked p T q).card:ℝ) ≤ ((T.card-1:ℕ):ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub hh,Nat.cast_one] at h'
  let D := min ((T.card:ℝ)-1) 7
  calc
    _ ≤ ∑ q ∈ T, ((linked p T q).card*(0.05514/2) +
        0.425*0.26*D*(1-kiss ‖q-p‖)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨ha,hb⟩ := lengths hx hp (ht hq)
      rw [link_sum,kiss,max_eq_right (by linarith : (0:ℝ) ≤ (63/50-‖q-p‖)/(13/50))]
      have h : ((linked p T q).card:ℝ) ≤ D := hu q hq
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha)]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      unfold totalDegree at he
      unfold D weight
      linarith only [he]

def Lenses (p : Space) (T : Finset Space) : Prop :=
  ∀ q ∈ T, ∀ z ∈ T, q ≠ z → adjacent (ray p q) (ray p z) →
    4*π*angular.real (cap p q ∩ cap p z) ≤ 0.05514+0.425*(‖q-p‖+‖z-p‖-2)

theorem area_9_1 (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (he : totalDegree p T ≤ 2*E) (hw : Lenses p T) :
    1.07418*T.card - 0.05514*E - 0.425*0.26*min ((T.card:ℝ)-1) 7 * (T.card-weight p T) ≤
      Flux.capArea (T.image (ray p)) theta := by
  have hd (q : Space) : charge p q q + charge p q q = 0 := by simp [charge,edge]
  have hc (q : Space) (hq : q ∈ T) (z : Space) (hz : z ∈ T) (hn : q ≠ z) :
      4*π*angular.real (cap p q ∩ cap p z) ≤ charge p q z + charge p z q := by
    have ha : adjacent (ray p z) (ray p q) ↔ adjacent (ray p q) (ray p z) := by
      unfold adjacent; rw [real_inner_comm]
    by_cases h : adjacent (ray p q) (ray p z)
    · rw [charge,charge,ite_eq_left (show edge p q z from ⟨hn.symm,h⟩),
        ite_eq_left (show edge p z q from ⟨hn,ha.mpr h⟩)]
      linarith only [hw q hq z hz hn h]
    have hem : cap p q ∩ cap p z = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun hh => h (intersects (ht hq) (ht hz) hh))
    simp [hem,charge,edge,ha,h]
  have h₁ := pair_sum (cap p) (fun i j => charge p i j + charge p j i)
    (measurable_cap p) hd (fun i j => add_comm _ _) hc
  simp only [sum_add_distrib] at h₁
  rw [sum_comm (f := fun i j => charge p j i)] at h₁
  have h₂ : 1.07418*T.card ≤ ∑ q ∈ T, 4*π*angular.real (cap p q) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q hq
    rw [cap,Flux.cap_measure (ray_unit (ht hq)) (by linarith [cos34]) (cos_le_one _)]
    linarith only [area34]
  have h₃ : Flux.caps (T.image (ray p)) theta = ⋃ q ∈ T, cap p q := by
    ext u
    simp [Flux.caps,cap]
  rw [Flux.capArea,h₃]
  linarith only [h₁,h₂,degree_weight hx hp ht he]

end Liu.Link.Graph
