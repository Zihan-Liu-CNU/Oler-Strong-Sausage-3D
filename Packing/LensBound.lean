module

public import Packing.GraphArea

/-!
## SectorScale — Cone sections with a longitude restriction

Scale-invariant restrictions on a transverse section contribute their area in the unit disk.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace
namespace Liu.Link.LensArea
open MeasureTheory Oler Oler.Edge Oler.Slicing Oler.Rays Real Set Metric

def Homogeneous (D : Set Plane) := ∀ {r : ℝ}, 0 < r → ∀ y : Plane, r • y ∈ D ↔ y ∈ D
def diskArea (D : Set Plane) := volume.real (D ∩ ball 0 1)

variable {D : Set Plane} {c r x : ℝ}

theorem scale_disk (h : Homogeneous D) (hr : 0 ≤ r) :
    volume.real (D ∩ ball 0 r) = diskArea D * r^2 := by
  rcases hr.eq_or_lt with h₀|hp
  · simp [← h₀]
  have he : D ∩ ball 0 r = r • (D ∩ ball 0 1) := by
    ext y
    constructor
    · rintro ⟨hy,hb⟩
      refine ⟨r⁻¹ • y,⟨(h (inv_pos.mpr hp) _).mpr hy,?_⟩,smul_inv_smul₀ hp.ne' y⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_lt_iff₀ hp,mul_one]
      rwa [mem_ball,dist_zero_right] at hb
    rintro ⟨w,⟨hw,hb⟩,rfl⟩
    refine ⟨(h hp _).mpr hw,?_⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    rw [mem_ball,dist_zero_right] at hb
    exact (mul_lt_mul_of_pos_left hb hp).trans_eq (mul_one _)
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _),diskArea,measureReal_def,mul_comm]

def sectionSet (D : Set Plane) (c x : ℝ) :=
  {y : Plane | y ∈ D ∧ x^2 + ‖y‖^2 < 1 ∧ c*‖loc (x,y)‖ ≤ x}

theorem top_slice (h : Homogeneous D) (hc : 0 ≤ c) (hx : c ≤ x) (hu : x ≤ 1) :
    volume.real (sectionSet D c x) = diskArea D * (1-x^2) := by
  have ht : 0 ≤ 1-x^2 := by nlinarith
  have he : sectionSet D c x = D ∩ ball 0 (√(1-x^2)) := by
    ext y
    rw [sectionSet,mem_ofPred_eq,mem_inter_iff,mem_ball,dist_zero_right,lt_sqrt (norm_nonneg _)]
    refine and_congr_right fun _ => ⟨fun hh => by linarith [hh.1],fun hh => ⟨by linarith,?_⟩⟩
    exact (mul_le_of_le_one_right hc (show ‖loc (x,y)‖ ≤ 1 by nlinarith [loc_norm x y])).trans hx
  rw [he,scale_disk h (sqrt_nonneg _),sq_sqrt ht]

theorem bottom_slice (h : Homogeneous D) (hc : 0 < c) (hu : c ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ c) :
    volume.real (sectionSet D c x) = diskArea D * ((1-c^2)/c^2) * x^2 := by
  let z := ((1-c^2)/c^2)*x^2
  have hz : 0 ≤ z := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)
  have he : c^2*(x^2+z) = x^2 := by unfold z; field_simp; ring
  have hb : x^2+z ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < c^2)
    rw [he,mul_one]; nlinarith
  have hn : ∀ᵐ y : Plane ∂volume, y ∉ sphere 0 (√z) := by
    rw [ae_iff]; simp only [not_not,Set.ofPred_mem_eq]; exact volume.addHaar_sphere _ _
  have hm : sectionSet D c x =ᵐ[volume] D ∩ ball 0 (√z) := by
    filter_upwards [hn] with y hy
    rw [mem_sphere,dist_zero_right] at hy
    change (y ∈ D ∧ x^2+‖y‖^2 < 1 ∧ c*‖loc (x,y)‖ ≤ x) ↔ y ∈ D ∩ ball 0 (√z)
    rw [mem_inter_iff,mem_ball,dist_zero_right]
    apply and_congr_right
    intro _
    rw [← sq_le_sq₀ (by positivity) hx,mul_pow,loc_norm]
    constructor
    · intro hy'
      apply lt_of_le_of_ne _ hy
      apply le_sqrt_of_sq_le
      apply le_of_mul_le_mul_left _ (by positivity : 0 < c^2)
      linarith only [he,hy'.2]
    intro hy'
    have ht := (lt_sqrt (norm_nonneg y)).mp hy'
    exact ⟨by linarith,(mul_le_mul_of_nonneg_left (by linarith : x^2+‖y‖^2 ≤ x^2+z)
      (sq_nonneg _)).trans_eq he⟩
  rw [measureReal_congr hm,scale_disk h (sqrt_nonneg _),sq_sqrt hz,mul_assoc]

theorem slice_integral {A : Set Space} (ha : MeasurableSet A) (hf : volume A ≠ ⊤)
    (h : Homogeneous D) (hc : 0 ≤ c) (hu : c ≤ 1)
    (hs : ∀ x, slice A x = sectionSet D c x) :
    volume.real A = 2*diskArea D*(1-c)/3 := by
  obtain ⟨hi,he⟩ := Slicing.integrate ha hf
  have hz (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : area A x = 0 := by
    rw [area,hs,show sectionSet D c x = ∅ by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨_,hy,hh⟩
      exact hx ⟨(by positivity : 0 ≤ c*‖loc (x,y)‖).trans hh,by nlinarith [sq_nonneg ‖y‖]⟩,
      measureReal_empty]
  have h₁ : (∫ x in (0:ℝ)..c, area A x) = diskArea D*(1-c^2)*c/3 := by
    rcases hc.eq_or_lt with h'|h'
    · simp [← h']
    have hh : (∫ x in (0:ℝ)..c, area A x) =
        ∫ x in (0:ℝ)..c, diskArea D*((1-c^2)/c^2)*x^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h'.le]
      intro x hx
      rw [area,hs,bottom_slice h h' hu hx.1 hx.2]
    rw [hh,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    field_simp
  have h₂ : (∫ x in c..(1:ℝ), area A x) = ∫ x in c..(1:ℝ), diskArea D*(1-x^2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro x hx
    rw [area,hs,top_slice h hc hx.1 hx.2]
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := 0) (b := c)) hi.intervalIntegrable,h₁,h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  norm_num
  ring

end Liu.Link.LensArea
end
end

/-! ## SectorArea — Cap sectors centered at a have area 1−c times the corresponding hemisphere sector -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open MeasureTheory Oler Oler.Edge Oler.Slicing Oler.Rays Oler.Power.Axial Real Set Metric Flux

def sector (a b d : Space) (c : ℝ) := unit ∩
  {u : Space | ⟪u,b⟫ ≤ 0 ∧ ⟪u,d⟫ ≤ 0 ∧ c ≤ ⟪u,a⟫}

theorem sector_meas (a b d : Space) (c : ℝ) : MeasurableSet (sector a b d c) := by
  have hm (v : Space) : MeasurableSet {u : Space | ⟪u,v⟫ ≤ 0} :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hn : MeasurableSet {u : Space | c ≤ ⟪u,a⟫} :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  exact unit_meas.inter ((hm b).inter ((hm d).inter hn))

theorem polar_sector (a b d : Space) : sector a b d 0 = zeros {b,d,-a} := by
  ext x
  simp [zeros,sector,projection_zero]

variable {a b d : Space} {c : ℝ}

private theorem np {r x : ℝ} (h : 0 < r) : r*x ≤ 0 ↔ x ≤ 0 := by
  exact ⟨fun hx => nonpos_of_mul_nonpos_right hx h,mul_nonpos_of_nonneg_of_nonpos h.le⟩

theorem sector_area (ha : ‖a‖ = 1) (hb : ⟪a,b⟫ = 0) (hd : ⟪a,d⟫ = 0)
    (hc : 0 ≤ c) (hu : c ≤ 1) :
    angular.real (sector a b d c) = (1-c)*angular.real (sector a b d 0) := by
  let k := loc (1,0)
  have hk : ‖k‖ = 1 := axis_norm zero_le_one
  let f := (ℝ ∙ (k-a))ᗮ.reflection
  have hf : f k = a := Submodule.reflection_sub (hk.trans ha.symm)
  let D := {y : Plane | ⟪f (loc (0,y)),b⟫ ≤ 0 ∧ ⟪f (loc (0,y)),d⟫ ≤ 0}
  have hm : Homogeneous D := by
    intro r hr y
    have ht : loc (0,r • y) = r • loc (0,y) := by rw [lm,mul_zero]
    simp only [D,mem_ofPred_eq,ht,map_smul,real_inner_smul_left,
      np hr]
  have aux (t : ℝ) (ht : 0 ≤ t) (htu : t ≤ 1) :
      angular.real (sector a b d t) = 3/(4*π)*(2*diskArea D*(1-t)/3) := by
    let A := ball (0:Space) 1 ∩ {x : Space |
      ⟪x,b⟫ ≤ 0 ∧ ⟪x,d⟫ ≤ 0 ∧ t*‖x‖ ≤ ⟪x,a⟫}
    have hm' : MeasurableSet A := by
      have hn (v : Space) : MeasurableSet {x : Space | ⟪x,v⟫ ≤ 0} :=
        (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
      have hi : MeasurableSet {x : Space | t*‖x‖ ≤ ⟪x,a⟫} :=
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
      exact measurableSet_ball.inter ((hn b).inter ((hn d).inter hi))
    have hdir : direction ⁻¹' sector a b d t ∩ ball (0:Space) 1 =ᵐ[volume] A := by
      have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      have hp := norm_pos_iff.mpr hx
      change direction x ∈ sector a b d t ∧ x ∈ ball 0 1 ↔ x ∈ A
      rw [and_comm]
      apply and_congr_right
      intro _
      simp only [sector,mem_inter_iff,unit_mem hx,true_and,mem_ofPred_eq]
      simp only [direction,
        real_inner_smul_left,np (inv_pos.mpr hp),le_inv_mul_iff₀ hp,
        mul_comm t]
    have hv := f.measurePreserving.measureReal_preimage hm'.nullMeasurableSet
    have hfin : volume (f ⁻¹' A) ≠ ⊤ := by
      rw [f.measurePreserving.measure_preimage hm'.nullMeasurableSet]
      exact measure_ne_top_of_subset (show A ⊆ ball 0 1 from inter_subset_left) measure_ball_lt_top.ne
    rw [angular_real (sector_meas ..),measureReal_congr hdir,← hv]
    congr 1
    apply slice_integral (f.continuous.measurable hm') hfin hm ht htu
    intro x
    ext y
    have hy : f (loc (x,y)) = x • a + f (loc (0,y)) := by
      rw [← hf,← map_smul,← map_add]
      simp only [k,lm,la,mul_one,smul_zero,add_zero,zero_add]
    have hi : ⟪f (loc (x,y)),a⟫ = x := by
      rw [← hf,f.inner_map_map,show k = loc (1,0) from rfl,Rays.axis_inner,mul_one]
    have hball : f (loc (x,y)) ∈ ball (0:Space) 1 ↔ x^2+‖y‖^2 < 1 := by
      rw [mem_ball,dist_zero_right,f.norm_map,← loc_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,one_pow]
    simp only [slice,mem_ofPred_eq,mem_preimage,A,mem_inter_iff,hball,hi,f.norm_map,sectionSet,D]
    simp only [hy,inner_add_left,real_inner_smul_left,hb,hd,mul_zero,zero_add]
    tauto
  rw [aux c hc hu,aux 0 le_rfl zero_le_one]
  ring

theorem triangle_area (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    4*π*angular.real (sector a b d 0) =
      2*π-(arccos ⟪b,d⟫ + arccos (-⟪d,a⟫) + arccos (-⟪a,b⟫)) := by
  rw [polar_sector,Polar.polar_three hb hd (by rwa [norm_neg]),inner_neg_right,inner_neg_left]

end Liu.Link.LensArea
end
end

/-! ## LensFrame — Orthogonal coordinates and longitude bounds at the lens bisector -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open MeasureTheory Oler Oler.Rays Real Metric

structure Frame (a n e f : Space) (s m : ℝ) : Prop where
  axis : ‖a‖ = 1
  east : ‖e‖ = 1
  north : ‖f‖ = 1
  ae : ⟪a,e⟫ = 0
  af : ⟪a,f⟫ = 0
  ef : ⟪e,f⟫ = 0
  cut : n = s • a - m • e
  sp : 0 < s
  mp : 0 < m

variable {a n e f u : Space} {s m t x : ℝ}

theorem make_frame (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) (hs : 0 < s) (hm : 0 < m)
    (he : ⟪a,n⟫ = s) (h : s^2+m^2 = 1) :
    ∃ e f, Frame a n e f s m := by
  let e := m⁻¹ • (s • a - n)
  have hp : ‖s • a - n‖ = m := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hm.le,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs,ha,hn,real_inner_smul_left,he]
    linarith
  have hu : ‖e‖ = 1 := by
    rw [show e = m⁻¹ • (s • a-n) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),hp,
      inv_mul_cancel₀ hm.ne']
  have ho : ⟪a,e⟫ = 0 := by
    rw [show e = m⁻¹ • (s • a-n) from rfl,real_inner_smul_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,ha,he]; ring
  obtain ⟨h₁,h₂⟩ := Triangle.perpendicular a e
  refine ⟨e,Triangle.normal a e,ha,hu,?_,ho,(real_inner_comm _ _).trans h₁,
    (real_inner_comm _ _).trans h₂,?_,hs,hm⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Triangle.gram,ha,hu,ho]
    norm_num
  unfold e
  rw [smul_inv_smul₀ hm.ne',sub_sub_cancel]

namespace Frame

variable (k : Frame a n e f s m)
include k

theorem parseval (hu : ‖u‖ = 1) : ⟪u,a⟫^2+⟪u,e⟫^2+⟪u,f⟫^2 = 1 := by
  let v : Fin 3 → Space := ![a,e,f]
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h₁ : ⟪e,a⟫ = 0 := (real_inner_comm _ _).trans k.ae
    have h₂ : ⟪f,a⟫ = 0 := (real_inner_comm _ _).trans k.af
    have h₃ : ⟪f,e⟫ = 0 := (real_inner_comm _ _).trans k.ef
    fin_cases i <;> fin_cases j <;> simp [v,k.axis,k.east,k.north,k.ae,k.af,k.ef,h₁,h₂,h₃]
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have h := (OrthonormalBasis.mk ho ht.ge).sum_inner_mul_inner u u
  rw [Fin.sum_univ_three,OrthonormalBasis.coe_mk,real_inner_self_eq_norm_sq,hu] at h
  change ⟪u,a⟫*⟪a,u⟫+⟪u,e⟫*⟪e,u⟫+⟪u,f⟫*⟪f,u⟫ = _ at h
  rw [real_inner_comm u a,real_inner_comm u e,real_inner_comm u f] at h
  linarith only [h]

theorem cut_coord (u : Space) : ⟪u,n⟫ = s*⟪u,a⟫-m*⟪u,e⟫ := by
  rw [k.cut,inner_sub_right,real_inner_smul_right,real_inner_smul_right]

def side (e f : Space) (h : ℝ) := (-sin h) • e + cos h • f

theorem other : Frame a n e (-f) s m :=
  ⟨k.axis,k.east,by rw [norm_neg,k.north],k.ae,by rw [inner_neg_right,k.af,neg_zero],
    by rw [inner_neg_right,k.ef,neg_zero],k.cut,k.sp,k.mp⟩

theorem side_unit (h : ℝ) : ‖side e f h‖ = 1 := by
  unfold side
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,k.east,k.north,mul_one,mul_one,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_right,k.ef]
  linarith [sin_sq_add_cos_sq h]

theorem side_axis (h : ℝ) : ⟪a,side e f h⟫ = 0 := by
  rw [side,inner_add_right,real_inner_smul_right,real_inner_smul_right,k.ae,k.af]; ring

theorem side_cut (h : ℝ) : ⟪n,side e f h⟫ = m*sin h := by
  have he : ⟪e,side e f h⟫ = -sin h := by
    rw [side,inner_add_right,real_inner_smul_right,real_inner_smul_right,k.ef,
      real_inner_self_eq_norm_sq,k.east]; ring
  rw [k.cut,inner_sub_left,real_inner_smul_left,real_inner_smul_left,k.side_axis,he]; ring

theorem sides (h : ℝ) : ⟪side e f h,side e (-f) h⟫ = -cos (2*h) := by
  have hf : ⟪f,e⟫ = 0 := (real_inner_comm _ _).trans k.ef
  simp only [side,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    inner_neg_right,k.ef,hf,real_inner_self_eq_norm_sq,k.east,k.north,cos_two_mul',norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
  ring

end Frame
end Liu.Link.LensArea
end
end

/-! ## LensCut — Half-lens inclusions using a sector and a spherical triangle -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open MeasureTheory Oler Oler.Rays Real Metric Liu.Link.LensArea.Frame
variable {a n e f u : Space} {s m t x A E F : ℝ}

theorem side_iff (ht : 0 < t) :
    ⟪u,side e f (arctan (x/t))⟫ ≤ 0 ↔ t*⟪u,f⟫ ≤ x*⟪u,e⟫ := by
  rw [side,inner_add_right,real_inner_smul_right,real_inner_smul_right,sin_arctan,cos_arctan]
  have hp : 0 < √(1+(x/t)^2) := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem side_pair (ht : 0 < t) (hx : 0 < x) :
    (⟪u,side e f (arctan (x/t))⟫ ≤ 0 ∧ ⟪u,side e (-f) (arctan (x/t))⟫ ≤ 0) ↔
    0 ≤ ⟪u,e⟫ ∧ (t*⟪u,f⟫)^2 ≤ (x*⟪u,e⟫)^2 := by
  rw [side_iff ht,side_iff ht,inner_neg_right,mul_neg]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hp : 0 ≤ ⟪u,e⟫ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x*⟪u,e⟫) hx
    exact ⟨hp,by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]⟩
  rintro ⟨hp,hs⟩
  have hh := abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs] : |t*⟪u,f⟫|^2 ≤ (x*⟪u,e⟫)^2)
    (mul_nonneg hx.le hp))
  exact ⟨hh.2,by linarith [hh.1]⟩

theorem sign_identity
    (hk : (x^2+t^2)*s^2 = (1-t^2)*m^2) (he : A^2+E^2+F^2 = 1) :
    m^2*((x*E)^2-(t*F)^2) =
      (x^2+t^2)*((m*E)^2-(s*A)^2) + m^2*(A^2-t^2) := by
  linarith only [congrArg (fun y => y*A^2) hk,congrArg (fun y => m^2*t^2*y) he]

def half (a n : Space) (t : ℝ) :=
  unit ∩ {u : Space | t ≤ ⟪u,a⟫ ∧ ⟪u,n⟫ ≤ 0}

def cone (a e f : Space) (h t : ℝ) := sector a (side e f h) (side e (-f) h) t

namespace Frame
variable (k : Frame a n e f s m)
include k

theorem half_subset (ht : 0 < t) (hx : 0 < x)
    (hk : (x^2+t^2)*s^2 = (1-t^2)*m^2) :
    half a n t ⊆ cone a e f (arctan (x/t)) t := by
  rintro u ⟨hu,ha,hn⟩
  have hu' : ‖u‖ = 1 := by simpa [unit,mem_sphere] using hu
  rw [k.cut_coord,sub_nonpos] at hn
  have h₁ := mul_nonneg k.sp.le (ht.le.trans ha)
  have h₂ := nonneg_of_mul_nonneg_right (h₁.trans hn) k.mp
  have h₃ := sign_identity hk (k.parseval hu')
  have h₄ := mul_nonneg (show 0 ≤ x^2+t^2 by positivity)
    (sub_nonneg.mpr (pow_le_pow_left₀ h₁ hn 2))
  have h₅ := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr (pow_le_pow_left₀ ht.le ha 2))
  have h₆ : (t*⟪u,f⟫)^2 ≤ (x*⟪u,e⟫)^2 := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((add_nonneg h₄ h₅).trans h₃.ge) (pow_pos k.mp 2)
  obtain ⟨b,d⟩ := (side_pair ht hx).mpr ⟨h₂,h₆⟩
  exact ⟨hu,b,d,ha⟩

theorem triangle_subset (ht : 0 < t) (hx : 0 < x)
    (hk : (x^2+t^2)*s^2 = (1-t^2)*m^2) :
    cone n e f (arctan (x/t)) 0 ⊆ cone a e f (arctan (x/t)) t := by
  rintro u ⟨hu,b,d,hn⟩
  have hu' : ‖u‖ = 1 := by simpa [unit,mem_sphere] using hu
  refine ⟨hu,b,d,?_⟩
  obtain ⟨he,hs⟩ := (side_pair ht hx).mp ⟨b,d⟩
  rw [k.cut_coord,sub_nonneg] at hn
  have h₁ := mul_nonneg k.mp.le he
  have ha := nonneg_of_mul_nonneg_right (h₁.trans hn) k.sp
  have h₂ := sign_identity hk (k.parseval hu')
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x^2+t^2 by positivity)
    (sub_nonpos.mpr (pow_le_pow_left₀ h₁ hn 2))
  have h₄ := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hs)
  apply le_of_sq_le_sq _ ha
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (pow_pos k.mp 2)
  linarith only [h₂,h₃,h₄]

end Frame
end Liu.Link.LensArea
end
end

/-! ## HalfLens — Arctangent expression for half-lens area -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open MeasureTheory Oler Oler.Rays Real Metric Flux Liu.Link.LensArea.Frame
local instance : IsProbabilityMeasure angular := angular_prob
variable {a n e f : Space} {s m t x h : ℝ}

theorem phase (ht : 0 < t) (hm : 0 < m) (hx : 0 < x)
    (hk : m^2*(1+x^2) = t^2+x^2) :
    arccos (-(m*sin (arctan (x/t)))) = π/2 + arctan x := by
  have he : m*sin (arctan (x/t)) = sin (arctan x) := by
    rw [sin_arctan,sin_arctan]
    have ha : 0 < 1+(x/t)^2 := by positivity
    have hb : 0 < 1+x^2 := by positivity
    rw [← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,div_pow,sq_sqrt ha.le,div_pow,div_pow,sq_sqrt hb.le]
    field_simp
    linarith only [hk]
  rw [he,show -sin (arctan x) = cos (π/2+arctan x) by rw [cos_add,cos_pi_div_two,sin_pi_div_two]; ring]
  exact arccos_cos (by linarith [arctan_pos.mpr hx,pi_pos]) (by linarith [arctan_lt_pi_div_two x])

theorem half_meas (a n : Space) (t : ℝ) : MeasurableSet (half a n t) := by
  have h₁ : MeasurableSet {u : Space | t ≤ ⟪u,a⟫} :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have h₂ : MeasurableSet {u : Space | ⟪u,n⟫ ≤ 0} :=
    (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet
  exact unit_meas.inter (h₁.inter h₂)

namespace Frame
variable (k : Frame a n e f s m)
include k

theorem full_angle (ht : 0 ≤ t) (hu : t ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ π/2) :
    4*π*angular.real (cone a e f h t) = (1-t)*(2*h) := by
  rw [cone,sector_area k.axis (k.side_axis h) (k.other.side_axis h) ht hu,
    mul_left_comm,triangle_area k.axis (k.side_unit h) (k.other.side_unit h),
    k.sides,real_inner_comm a (side e (-f) h),k.other.side_axis,k.side_axis,neg_zero,
    arccos_zero,← cos_pi_sub,arccos_cos (by linarith) (by linarith)]
  ring

theorem triangle_angle (hn : ‖n‖ = 1) (ht : 0 < t) (hx : 0 < x)
    (hk : m^2*(1+x^2) = t^2+x^2) :
    4*π*angular.real (cone n e f (arctan (x/t)) 0) = 2*arctan (x/t)-2*arctan x := by
  have hlo := arctan_pos.mpr (div_pos hx ht)
  have hhi := arctan_lt_pi_div_two (x/t)
  rw [cone,triangle_area hn (k.side_unit _) (k.other.side_unit _),k.sides,
    real_inner_comm n (side e (-f) _),k.other.side_cut,k.side_cut,
    phase ht k.mp hx hk,← cos_pi_sub,arccos_cos (by linarith) (by linarith)]
  ring

theorem half_area (hn : ‖n‖ = 1) (ht : 0 < t) (hu : t ≤ 1) (hx : 0 < x)
    (hk : m^2*(1+x^2) = t^2+x^2) (hs : s^2 + m^2 = 1) :
    4*π*angular.real (half a n t) ≤ 2*(arctan x - t*arctan (x/t)) := by
  let h := arctan (x/t)
  have he : (x^2+t^2)*s^2 = (1-t^2)*m^2 := by
    linarith only [hk,congrArg (fun z => (x^2+t^2)*z) hs]
  have h₁ := k.half_subset ht hx he
  have h₂ := k.triangle_subset ht hx he
  let S := cone a e f h t
  let U := cone n e f h 0
  have hh : half a n t ≤ᵐ[angular] S \ U := by
    filter_upwards [Polar.nontie hn] with u hu'
    exact fun hu => ⟨h₁ hu,fun hw => hu' (le_antisymm hu.2.2 hw.2.2.2)⟩
  have h₃ : angular.real (half a n t) ≤ angular.real (S \ U) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh)
  have hm : MeasurableSet U := sector_meas ..
  rw [measureReal_sdiff (show U ⊆ S from h₂) hm] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*π)
  have h₅ := k.full_angle ht.le hu (arctan_pos.mpr (div_pos hx ht)).le (arctan_lt_pi_div_two _).le
  have h₆ := k.triangle_angle hn ht hx hk
  unfold S U h at h₄
  linarith only [h₄,h₅,h₆]

end Frame
end Liu.Link.LensArea
end
end

/-! ## LensFormula — Intersection area of two caps as a function of one real variable -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open Oler Oler.Rays MeasureTheory Real Graph
local instance : IsProbabilityMeasure angular := angular_prob

def param (t z : ℝ) := √((1+z-2*t^2)/(1-z))
def model (t z : ℝ) := 4*(arctan (param t z)-t*arctan (param t z/t))
def part (a b : Space) (t : ℝ) :=
  unit ∩ {u : Space | t ≤ ⟪u,a⟫ ∧ ⟪u,a⟫ ≤ ⟪u,b⟫}

variable {a b : Space} {z t : ℝ}

theorem param_pos (hl : 2*t^2-1 < z) (hz : z < 1) : 0 < param t z :=
  sqrt_pos.mpr (div_pos (by linarith) (by linarith))

theorem param_sq (hl : 2*t^2-1 < z) (hz : z < 1) :
    (param t z)^2 = (1+z-2*t^2)/(1-z) :=
  sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem half_bound (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : ⟪a,b⟫ = z)
    (ht : 0 < t) (hu : t ≤ 1) (hl : 2*t^2-1 < z) (hz : z < 1) :
    4*π*angular.real (part a b t) ≤ model t z / 2 := by
  let s := √((1-z)/2)
  let m := √((1+z)/2)
  let n := (2*s)⁻¹ • (a-b)
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have hm : 0 < m := sqrt_pos.mpr (by nlinarith)
  have hs' : s^2 = (1-z)/2 := sq_sqrt (by linarith)
  have hm' : m^2 = (1+z)/2 := sq_sqrt (by nlinarith)
  have h₁ : ‖a-b‖ = 2*s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,ha,hb,he]
    linarith
  have hn : ‖n‖ = 1 := by
    rw [show n = (2*s)⁻¹ • (a-b) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      h₁,inv_mul_cancel₀ (by positivity)]
  have h₂ : ⟪a,n⟫ = s := by
    rw [show n = (2*s)⁻¹ • (a-b) from rfl,real_inner_smul_right,inner_sub_right,he,
      real_inner_self_eq_norm_sq,ha]
    field_simp
    linarith
  obtain ⟨e,f,k⟩ := make_frame ha hn hs hm h₂ (by linarith)
  have h₃ : m^2*(1+(param t z)^2) = t^2+(param t z)^2 := by
    rw [hm',param_sq hl hz]
    have : 0 < 1-z := by linarith
    field_simp
    ring
  have hsub : part a b t ⊆ half a n t := by
    rintro u ⟨hu,h,h'⟩
    refine ⟨hu,h,?_⟩
    rw [show n = (2*s)⁻¹ • (a-b) from rfl,real_inner_smul_right,inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h')
  have hh := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := angular) hsub)
    (by positivity : 0 ≤ 4*π)).trans (k.half_area hn ht hu (param_pos hl hz) h₃ (by linarith))
  unfold model; linarith only [hh]

theorem lens (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : ⟪a,b⟫ = z)
    (ht : 0 < t) (hu : t ≤ 1) (hl : 2*t^2-1 < z) (hz : z < 1) :
    4*π*angular.real (unit ∩ {u : Space | t ≤ ⟪u,a⟫ ∧ t ≤ ⟪u,b⟫}) ≤ model t z := by
  have h₁ := half_bound ha hb he ht hu hl hz
  have h₂ := half_bound hb ha ((real_inner_comm _ _).trans he) ht hu hl hz
  have hs : unit ∩ {u : Space | t ≤ ⟪u,a⟫ ∧ t ≤ ⟪u,b⟫} ⊆ part a b t ∪ part b a t := by
    rintro u ⟨hu,h,h'⟩
    exact (le_total ⟪u,a⟫ ⟪u,b⟫).elim (fun k => .inl ⟨hu,h,k⟩) (fun k => .inr ⟨hu,h',k⟩)
  have hh := (measureReal_mono (μ := angular) hs).trans (measureReal_union_le _ _)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh pi_pos.le]

def cutoff : ℝ := 0.829036

set_option maxHeartbeats 700000 in
theorem cutoff_lt : cutoff < cos theta := by
  have hh : theta ≤ 0.593413 := by unfold theta; linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold theta; positivity)
    (by linarith [pi_gt_three]) hh)
  refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide))
  norm_num [cutoff,Finset.sum_range_succ,Nat.factorial]

theorem start {a b : Space} (h : adjacent a b) : 2*cutoff^2-1 < ⟪a,b⟫ := by
  unfold Graph.adjacent at h
  rw [cos_two_mul] at h
  nlinarith [cutoff_lt,show 0 < cutoff by norm_num [cutoff]]

end Liu.Link.LensArea
end
end

/-! ## LensEndpoints — The two lens endpoints by alternating cosine series and rational separation -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Liu.Link.LensArea
open Real
variable {x y a : ℝ}

private theorem upper (ha : 0 ≤ a) (_hu : a ≤ π) (_hy : 0 ≤ y) (hc : cos a ≤ y)
    (h : y^2*(1+x^2) ≤ 1) : arctan x ≤ a := by
  have hh : y ≤ cos (arctan x) := by
    apply le_of_sq_le_sq _ (cos_arctan_pos x).le
    rwa [cos_sq_arctan,le_div_iff₀ (by positivity)]
  by_contra! h'
  exact (cos_lt_cos_of_nonneg_of_le_pi ha (by linarith [arctan_lt_pi_div_two x,pi_pos]) h').not_ge
    (hc.trans hh)

private theorem lower (hx : 0 ≤ x) (hu : a ≤ π) (hy : 0 ≤ y) (hc : y ≤ cos a)
    (h : 1 ≤ y^2*(1+x^2)) : a ≤ arctan x := by
  have hh : cos (arctan x) ≤ y := by
    apply le_of_sq_le_sq _ hy
    rwa [cos_sq_arctan,div_le_iff₀ (by positivity)]
  by_contra! h'
  exact (cos_lt_cos_of_nonneg_of_le_pi (arctan_nonneg.mpr hx) hu h').not_ge (hh.trans hc)

set_option maxHeartbeats 1600000 in
theorem left_endpoint : model cutoff 0.5 ≤ 0.05514 := by
  have hx := param_pos (t := cutoff) (z := 0.5) (by norm_num [cutoff]) (by norm_num)
  have he := param_sq (t := cutoff) (z := 0.5) (by norm_num [cutoff]) (by norm_num)
  have ht : 0 < cutoff := by norm_num [cutoff]
  have ha : arctan (param cutoff 0.5) ≤ 0.464286 := by
    apply upper (y := 0.894142) (by norm_num) (by linarith [pi_gt_three]) (by norm_num)
    · refine le_trans (cos_le_sum _ (n := 5) ⟨2,rfl⟩) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [he]; norm_num [cutoff]
  have hb : 0.543406 ≤ arctan (param cutoff 0.5/cutoff) := by
    apply lower (y := 0.855952) (by positivity) (by linarith [pi_gt_three]) (by norm_num)
    · refine le_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)).le
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [div_pow,he]; norm_num [cutoff]
  unfold model
  unfold cutoff at *
  linarith only [ha,hb]

set_option maxHeartbeats 1600000 in
theorem right_endpoint : model cutoff 0.63 ≤ 0.16564 := by
  have hx := param_pos (t := cutoff) (z := 0.63) (by norm_num [cutoff]) (by norm_num)
  have he := param_sq (t := cutoff) (z := 0.63) (by norm_num [cutoff]) (by norm_num)
  have ht : 0 < cutoff := by norm_num [cutoff]
  have ha : arctan (param cutoff 0.63) ≤ 0.69327 := by
    apply upper (y := 0.769165) (by norm_num) (by linarith [pi_gt_three]) (by norm_num)
    · refine le_trans (cos_le_sum _ (n := 5) ⟨2,rfl⟩) ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [he]; norm_num [cutoff]
  have hb : 0.78646 ≤ arctan (param cutoff 0.63/cutoff) := by
    apply lower (y := 0.70635) (by positivity) (by linarith [pi_gt_three]) (by norm_num)
    · refine le_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide)).le
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [div_pow,he]; norm_num [cutoff]
  unfold model
  unfold cutoff at *
  linarith only [ha,hb]

end Liu.Link.LensArea
end
end

/-! ## LensDerivative — Monotonicity of the arctangent lens function and its derivative -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Liu.Link.LensArea
open Real Set

def slope (t z : ℝ) := 2*param t z / (1+z)
variable {t z y : ℝ}

theorem param_deriv (hl : 2*t^2-1 < z) (hu : z < 1) :
    HasDerivAt (param t) ((1-t^2)/((1-z)^2*param t z)) z := by
  have hp : 0 < 1-z := by linarith
  have hn : 0 < (1+z-2*t^2)/(1-z) := div_pos (by linarith) hp
  have h := hasDerivAt_id' z
  have he := (((h.const_add 1).sub_const (2*t^2)).div (h.const_sub 1) hp.ne').sqrt hn.ne'
  apply he.congr_deriv
  simp only [Pi.div_apply,param]
  have := sqrt_pos.mpr hn
  field_simp
  ring

theorem model_deriv (ht : 0 < t) (hl : 2*t^2-1 < z) (hu : z < 1) :
    HasDerivAt (model t) (slope t z) z := by
  have hd := param_deriv hl hu
  have hx := param_pos hl hu
  have h₁ : 0 < 1-z := by linarith
  have h₂ : 0 < 1+z := by nlinarith
  have h₃ : 0 < 1-t^2 := by linarith
  apply ((hd.arctan.sub ((hd.div_const t).arctan.const_mul t)).const_mul 4).congr_deriv
  have ha : 1+(param t z)^2 = 2*(1-t^2)/(1-z) := by
    rw [param_sq hl hu]; field_simp; ring
  have hb : 1+(param t z/t)^2 = (1-t^2)*(1+z)/((1-z)*t^2) := by
    rw [div_pow,param_sq hl hu]; field_simp; ring
  rw [ha,hb,slope]
  field_simp
  have hh := param_sq hl hu
  field_simp at hh
  linarith only [hh]

theorem slope_nn (hl : 2*t^2-1 < z) : 0 ≤ slope t z :=
  div_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (by nlinarith)

theorem slope_mono (hl : 2*cutoff^2-1 < z) (hzy : z ≤ y) (hu : y < 1) :
    slope cutoff z ≤ slope cutoff y := by
  have hz : 1/3 < z := by unfold cutoff at hl; linarith
  have hp : 0 < 1+z := by linarith
  have hq : 0 < 1+y := by linarith
  have hx : 0 < 1-z := by linarith
  have hy : 0 < 1-y := by linarith
  have hn : (1-y)*(1+y)^2 ≤ (1-z)*(1+z)^2 := by
    have ha : 0 ≤ y^2+y*z+z^2+y+z-1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hzy) (show 0 ≤ z by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hzy) ha]
  apply le_of_sq_le_sq _ (slope_nn (hl.trans_le hzy))
  unfold slope
  rw [div_pow,mul_pow,param_sq hl (hzy.trans_lt hu),div_pow,mul_pow,
    param_sq (hl.trans_le hzy) hu]
  field_simp
  linarith only [mul_le_mul (show 1+z-2*cutoff^2 ≤ 1+y-2*cutoff^2 by linarith)
    hn (by positivity) (by linarith : 0 ≤ 1+y-2*cutoff^2)]

theorem chord (hl : 2*cutoff^2-1 < z) (hzy : z ≤ y) (hu : y < 1) :
    slope cutoff z*(y-z) ≤ model cutoff y-model cutoff z ∧
      model cutoff y-model cutoff z ≤ slope cutoff y*(y-z) := by
  rcases hzy.eq_or_lt with rfl|h
  · simp
  have hd : ∀ u ∈ Icc z y, HasDerivAt (model cutoff) (slope cutoff u) u :=
    fun u h => model_deriv (by norm_num [cutoff]) (hl.trans_le h.1) (h.2.trans_lt hu)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (show ContinuousOn (model cutoff) (Icc z y) from
      fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (slope_mono hl hx.1.le (hx.2.trans hu)) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (slope_mono (hl.trans hx.1) hx.2.le hu) (sub_nonneg.mpr h.le)⟩

end Liu.Link.LensArea
end
end

/-! ## LensBound — Lens bound and (9.1) in Section 9 -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.LensArea
open Real Oler

variable {x y z : ℝ}

theorem slope_max : slope cutoff 0.686 ≤ 1.2 := by
  unfold slope
  rw [div_le_iff₀ (by norm_num)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,param_sq (by norm_num [cutoff]) (by norm_num)]
  norm_num [cutoff]

theorem tail_bound (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x ≤ 1.26) (hy' : y ≤ 1.26)
    (hs : 2.26 ≤ x+y) (hl : 2*x*y*z ≤ x^2+y^2-1) :
    z ≤ 0.63+0.25*(x+y-2.26) := by
  let d := x+y-2.26
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have hu : d ≤ 0.26 := by unfold d; linarith
  have hm : 1.26*(1+d) ≤ x*y := by
    unfold d; linarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
  have hn : (2.26+d)^2-1 ≤ 2*x*y*(1.63+0.25*d) := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 1.63+0.25*d by positivity),
      mul_nonneg hd (sub_nonneg.mpr hu),hd]
  unfold d at hn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*x*y)
  linarith only [hn,hl]

theorem secant (hl : 2*cutoff^2-1 < z) (hz : z ≤ 0.63) (h : 0.5 ≤ z) :
    model cutoff z ≤ 0.05514 + 0.85*(z-0.5) := by
  rcases le_total (slope cutoff z) 0.85 with hs|hs
  · have hh := (chord (by norm_num [cutoff] : 2*cutoff^2-1 < 0.5) h (by linarith)).2
    linarith only [hh,left_endpoint,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]
  have hh := (chord hl hz (by norm_num)).1
  linarith only [hh,right_endpoint,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hz)]

theorem scalar_bound (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x ≤ 1.26) (hy' : y ≤ 1.26)
    (hl : 2*cutoff^2-1 < z) (hu : z ≤ 0.686) (hle : z ≤ (1+(x+y-2))/2)
    (h : 2*x*y*z ≤ x^2+y^2-1) :
    model cutoff z ≤ 0.05514+0.425*(x+y-2) := by
  rcases le_total z 0.5 with hh|hh
  · have he := (chord hl hh (by norm_num)).1
    linarith only [left_endpoint,he,mul_nonneg (slope_nn hl) (sub_nonneg.mpr hh),hx,hy]
  rcases le_total z 0.63 with hz|hz
  · linarith only [secant hl hz hh,hle]
  have he := (chord (by norm_num [cutoff] : 2*cutoff^2-1 < 0.63) hz (by linarith)).2
  have hs := (slope_mono hl hu (by norm_num)).trans slope_max
  linarith only [he,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hz),right_endpoint,
    tail_bound hx hy hx' hy' (by linarith) h,hz]

end Liu.Link.LensArea

namespace Liu.Link.Graph
open Oler Oler.Rays MeasureTheory Real LensArea Finset
local instance : IsProbabilityMeasure angular := angular_prob

variable {X T : Finset Space} {p : Space} {E : ℝ}

theorem lenses (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p) :
    Lenses p T := by
  intro q hq z hz hn ha
  have hq' := ht hq
  have hz' := ht hz
  obtain ⟨hq₁,hq₂⟩ := lengths hx hp hq'
  obtain ⟨hz₁,hz₂⟩ := lengths hx hp hz'
  have hl := start ha
  have hu := scalar hx hp hq' hz' hn
  have harea := lens (ray_unit hq') (ray_unit hz') rfl (by norm_num [cutoff])
    (by norm_num [cutoff]) hl (by linarith)
  refine le_trans ?_ (harea.trans (scalar_bound hq₁ hz₁ hq₂ hz₂ hl hu
    (length_sum hx hp hq' hz' hn) (law hx hp hq' hz' hn)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  rintro u ⟨⟨hu,h₁⟩,_,h₂⟩
  exact ⟨hu,cutoff_lt.le.trans h₁,cutoff_lt.le.trans h₂⟩

theorem area_from_edges (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p)
    (he : totalDegree p T ≤ 2*E) :
    1.07418*T.card - 0.05514*E - 0.425*0.26*min ((T.card:ℝ)-1) 7 * (T.card-weight p T) ≤
      Flux.capArea (T.image (ray p)) theta :=
  area_9_1 hx hp ht he (lenses hx hp ht)

theorem small_edges (p : Space) (T : Finset Space) :
    totalDegree p T ≤ (T.card:ℝ)*(T.card-1) := by
  rw [totalDegree,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro i hi
  have h : (linked p T i).card ≤ (T.erase i).card := card_le_card (filter_subset _ _)
  rw [card_erase_of_mem hi] at h
  have h' : ((linked p T i).card:ℝ) ≤ ((T.card-1:ℕ):ℝ) := by exact_mod_cast h
  rwa [Nat.cast_sub (show 1 ≤ T.card from card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at h'

theorem area_complete_graph (hx : UnitSet X) (hp : p ∈ X) (ht : T ⊆ weighted X p) :
    1.07418*T.card - 0.05514*((T.card:ℝ)*(T.card-1)/2) -
      0.425*0.26*min ((T.card:ℝ)-1) 7 * (T.card-weight p T) ≤
      Flux.capArea (T.image (ray p)) theta :=
  area_from_edges hx hp ht (by linarith only [small_edges p T])

end Liu.Link.Graph
end
end
