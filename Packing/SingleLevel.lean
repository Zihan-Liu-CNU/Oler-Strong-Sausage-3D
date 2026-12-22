module

public import Packing.SeamBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## MeridianSlice — Linear dependence of cap area on height at fixed longitudes -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def strip (a : Space) (D : Set Space) (s : ℝ) :=
  unit ∩ (D ∩ {u | s ≤ ⟪u,a⟫})

theorem strip_meas {D : Set Space} (hm : MeasurableSet D) (a : Space) (s : ℝ) :
    MeasurableSet (strip a D s) :=
  unit_meas.inter (hm.inter (isClosed_le continuous_const
    (continuous_id.inner continuous_const)).measurableSet)

open Oler.Edge Oler.Slicing Oler.Power.Axial Set

theorem strip_disk {D : Set Space} (hm : MeasurableSet D)
    (h₁ : ∀ r : ℝ, 0 < r → ∀ y, r • y ∈ D ↔ y ∈ D)
    (h₂ : ∀ r : ℝ, ∀ y, r • a + y ∈ D ↔ y ∈ D)
    (f : Space ≃ₗᵢ[ℝ] Space) (hf : f (loc (1,0)) = a) (hc : 0 ≤ s) (hu : s ≤ 1) :
    angular.real (strip a D s) =
      3/(4*π)*(2*diskArea {y : Plane | f (loc (0,y)) ∈ D}*(1-s)/3) := by
  let B := {y : Plane | f (loc (0,y)) ∈ D}
  have hh : Homogeneous B := by
    intro r hr y
    have ht : loc (0,r • y) = r • loc (0,y) := by rw [lm,mul_zero]
    simp only [B,mem_ofPred_eq,ht,map_smul,h₁ r hr]
  have aux (t : ℝ) (ht : 0 ≤ t) (htu : t ≤ 1) :
      angular.real (strip a D t) = 3/(4*π)*(2*diskArea B*(1-t)/3) := by
    let A := ball (0:Space) 1 ∩ (D ∩ {x : Space | t*‖x‖ ≤ ⟪x,a⟫})
    have hm' : MeasurableSet A := measurableSet_ball.inter
      (hm.inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet)
    have hdir : direction ⁻¹' strip a D t ∩ ball (0:Space) 1 =ᵐ[volume] A := by
      have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      have hp := norm_pos_iff.mpr hx
      change direction x ∈ strip a D t ∧ x ∈ ball 0 1 ↔ x ∈ A
      rw [and_comm]
      apply and_congr_right
      intro _
      simp only [strip,mem_inter_iff,unit_mem hx,true_and,mem_ofPred_eq]
      simp only [direction,h₁ _ (inv_pos.mpr hp),real_inner_smul_left,le_inv_mul_iff₀ hp,mul_comm t]
    have hv := f.measurePreserving.measureReal_preimage hm'.nullMeasurableSet
    have hfin : volume (f ⁻¹' A) ≠ ⊤ := by
      rw [f.measurePreserving.measure_preimage hm'.nullMeasurableSet]
      exact measure_ne_top_of_subset (show A ⊆ ball 0 1 from inter_subset_left) measure_ball_lt_top.ne
    rw [angular_real (strip_meas hm ..),measureReal_congr hdir,← hv]
    congr 1
    apply slice_integral (f.continuous.measurable hm') hfin hh ht htu
    intro x
    ext y
    have hy : f (loc (x,y)) = x • a + f (loc (0,y)) := by
      rw [← hf,← map_smul,← map_add]
      simp only [lm,la,mul_one,smul_zero,add_zero,zero_add]
    have hi : ⟪f (loc (x,y)),a⟫ = x := by
      rw [← hf,f.inner_map_map,Rays.axis_inner,mul_one]
    have hball : f (loc (x,y)) ∈ ball (0:Space) 1 ↔ x^2+‖y‖^2 < 1 := by
      rw [mem_ball,dist_zero_right,f.norm_map,← loc_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,one_pow]
    simp only [slice,mem_ofPred_eq,Set.mem_preimage,A,Set.mem_inter_iff,hball,hi,f.norm_map,sectionSet,B]
    simp only [hy,h₂]
    tauto
  exact aux s hc hu

theorem strip_area (ha : ‖a‖ = 1) {D : Set Space} (hm : MeasurableSet D)
    (h₁ : ∀ r : ℝ, 0 < r → ∀ y, r • y ∈ D ↔ y ∈ D)
    (h₂ : ∀ r : ℝ, ∀ y, r • a + y ∈ D ↔ y ∈ D) (hc : 0 ≤ s) (hu : s ≤ 1) :
    angular.real (strip a D s) = (1-s)*angular.real (strip a D 0) := by
  let k := loc (1,0)
  have hk : ‖k‖ = 1 := axis_norm zero_le_one
  let f := (ℝ ∙ (k-a))ᗮ.reflection
  have hf : f k = a := Submodule.reflection_sub (hk.trans ha.symm)
  rw [strip_disk hm h₁ h₂ f hf hc hu,strip_disk hm h₁ h₂ f hf le_rfl zero_le_one]
  ring

end Liu.Link.Meridian

/-! ## MeridianNull — Ties between two directions form a null set of longitudes -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def lateral (a : Space) : Space →ₗ[ℝ] Space where
  toFun x := x - ⟪x,a⟫ • a
  map_add' x y := by simp only [inner_add_left,add_smul];abel
  map_smul' s x := by simp [real_inner_smul_left,smul_sub,mul_smul]

theorem lat (a x : Space) : lateral a x = x - ⟪x,a⟫ • a := rfl

theorem transverse (a x b : Space) :
    ∃ z : Space, z ≠ 0 ∧ ⟪z,a⟫ = 0 ∧ ⟪z,x⟫ = 0 ∧ ⟪z,b⟫ ≤ 0 := by
  let l := Seam.wall a x
  let z := (InnerProductSpace.toDual ℝ Space).symm l.toContinuousLinearMap
  have he (y) : ⟪z,y⟫ = l y := InnerProductSpace.toDual_symm_apply
  obtain ⟨hl,ha,hx⟩ := Seam.wall_data a x
  have hn : z ≠ 0 := by
    intro h
    apply hl
    ext y
    change l y = 0
    rw [← he,h,inner_zero_left]
  have ha' : ⟪z,a⟫ = 0 := (he a).trans ha
  have hx' : ⟪z,x⟫ = 0 := (he x).trans hx
  rcases le_total ⟪z,b⟫ 0 with h|h
  · exact ⟨z,hn,ha',hx',h⟩
  exact ⟨-z,neg_ne_zero.mpr hn,by simp [ha'],by simp [hx'],by simp [h]⟩

theorem tie_null (a b : Space) (hk : 0 < k) :
    ∀ᵐ u ∂angular, k*‖lateral a u‖ ≠ ⟪lateral a u,b⟫ := by
  let L := lateral a
  have hc := L.continuous_of_finiteDimensional
  let C := {x | k*‖L x‖ ≤ ⟪L x,b⟫}
  have hv : Convex ℝ C := by
    intro x hx y hy s t hs ht _
    change k*‖L x‖ ≤ ⟪L x,b⟫ at hx
    change k*‖L y‖ ≤ ⟪L y,b⟫ at hy
    change k*‖L (s • x+t • y)‖ ≤ ⟪L (s • x+t • y),b⟫
    rw [map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk.le).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left hx hs,mul_le_mul_of_nonneg_left hy ht]
  apply Measure.ae_smul_measure
  apply (ae_map_iff direction_meas.aemeasurable (show MeasurableSet
    {u | k*‖L u‖ ≠ ⟪L u,b⟫} from (isClosed_eq (continuous_const.mul hc.norm)
      (hc.inner continuous_const)).measurableSet.compl)).mpr
  apply ae_restrict_of_ae
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff];simp
  have hf : ∀ᵐ x : Space ∂volume, x ∉ frontier C := by
    rw [ae_iff];simpa using hv.addHaar_frontier volume
  filter_upwards [hn,hf] with x hx hfront h
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  change k*‖L (direction x)‖ = ⟪L (direction x),b⟫ at h
  rw [direction,map_smul,norm_smul,real_inner_smul_left,Real.norm_eq_abs,abs_of_pos hp,
    mul_left_comm] at h
  have he := mul_left_cancel₀ hp.ne' h
  apply hfront
  refine ⟨subset_closure (show x ∈ C from he.le),?_⟩
  intro hi
  obtain ⟨z,hz,ha,hz',hb⟩ := transverse a (L x) b
  have hs : Tendsto (fun t : ℝ => x+t • z) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x+t • z) by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
    (hs.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
  change 0 < t at ht
  change k*‖L (x+t • z)‖ ≤ ⟪L (x+t • z),b⟫ at ht'
  rw [map_add,map_smul,show L z = z by simp [L,lat,ha],inner_add_left,real_inner_smul_left] at ht'
  have hu : ‖L x‖ < ‖L x+t • z‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,real_inner_smul_right,
      real_inner_comm z (L x),hz']
    have hh := norm_pos_iff.mpr (smul_ne_zero ht.ne' hz)
    nlinarith
  linarith only [mul_lt_mul_of_pos_left hu hk,he,ht',mul_nonpos_of_nonneg_of_nonpos ht.le hb]

end Liu.Link.Meridian

/-! ## MeridianWidth — Continuity of the angular width of strictly winning longitudes -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def coeff (a b : Space) (t : ℝ) := (1-⟪a,b⟫)*(t/√(1-t^2))
def wins (V : Finset Space) (a : Space) (t : ℝ) :=
  {x | ∀ b ∈ V.erase a, ⟪lateral a x,b⟫ < coeff a b t * ‖lateral a x‖}
def width (V : Finset Space) (a : Space) (t : ℝ) :=
  angular.real (strip a (wins V a t) 0)

theorem root_pos (ht : 0 < t) (hu : t < 1) : 0 < √(1-t^2) := sqrt_pos.mpr (by nlinarith)

theorem gap (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ a) : 0 < 1-⟪a,b⟫ := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [norm_sub_sq_real,ha,hb] at hp
  linarith

theorem coeff_strict (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ a)
    (hs : 0 < s) (hst : s < t) (ht : t < 1) : coeff a b s < coeff a b t := by
  apply mul_lt_mul_of_pos_left _ (gap ha hb hne)
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hst (root_pos hs (hst.trans ht)))
  exact div_le_div_of_nonneg_left (hs.trans hst).le (root_pos (hs.trans hst) ht)
    (sqrt_le_sqrt (by nlinarith))

theorem wins_meas (V : Finset Space) (a : Space) (t : ℝ) : MeasurableSet (wins V a t) := by
  have hc := (lateral a).continuous_of_finiteDimensional
  rw [wins,Set.ofPred_forall]
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.biInter (V.erase a).countable_toSet fun b _ =>
    (isOpen_lt (hc.inner continuous_const) (continuous_const.mul hc.norm)).measurableSet

theorem wins_area (ha : ‖a‖ = 1) (V : Finset Space) (t : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    angular.real (strip a (wins V a t) s) = (1-s)*width V a t := by
  apply strip_area ha (wins_meas ..) _ _ hs hu
  · intro r hr x
    simp only [wins,Set.mem_ofPred_eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      real_inner_smul_left,mul_left_comm (coeff _ _ _) r,mul_lt_mul_iff_right₀ hr]
  intro r x
  have hz : lateral a a = 0 := by simp [lat,ha]
  simp only [wins,Set.mem_ofPred_eq,map_add,map_smul,hz,smul_zero,zero_add]

theorem width_cont (hv : ∀ b ∈ V, ‖b‖ = 1) (ha : a ∈ V) (ht : 0 < t) (hu : t < 1) :
    ContinuousAt (width V a) t := by
  let S := fun s => strip a (wins V a s) 0
  have hm (s) : MeasurableSet (S s) := strip_meas (wins_meas ..) _ _
  let F := fun s => (S s).indicator (fun _ => (1:ℝ))
  have hw (s) : width V a s = ∫ x, F s x ∂angular := by
    rw [show F s = (S s).indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator (hm s),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  change Tendsto (width V a) (𝓝 t) (𝓝 _)
  rw [funext hw]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => (measurable_const.indicator (hm s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) (integrable_const _) ?_
  · simp [F,Set.indicator];split <;> norm_num
  have he : ∀ᵐ x ∂angular, ∀ b ∈ V.erase a, coeff a b t * ‖lateral a x‖ ≠ ⟪lateral a x,b⟫ :=
    (eventually_all_finset _).mpr fun b hb => tie_null _ _ (mul_pos
      (gap (hv _ ha) (hv b (mem_of_mem_erase hb)) (mem_erase.mp hb).1)
      (div_pos ht (root_pos ht hu)))
  filter_upwards [he] with x hx
  have h : ∀ᶠ s in 𝓝 t, ∀ b ∈ V.erase a,
      (⟪lateral a x,b⟫ < coeff a b s * ‖lateral a x‖ ↔
        ⟪lateral a x,b⟫ < coeff a b t * ‖lateral a x‖) := by
    refine (eventually_all_finset _).mpr fun b hb => ?_
    have hc : ContinuousAt (fun s => coeff a b s * ‖lateral a x‖) t := by
      have hn := (root_pos ht hu).ne'
      unfold coeff;fun_prop
    rcases lt_or_gt_of_ne (hx _ hb) with h|h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun _ h' => iff_of_false
        (not_lt_of_ge (le_of_lt h')) (not_lt_of_ge h.le)
    exact (hc.eventually (lt_mem_nhds h)).mono fun _ h' => iff_of_true h' h
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with s hs
  have hi : x ∈ S s ↔ x ∈ S t := by
    simp only [S,strip,Set.mem_inter_iff,wins,Set.mem_ofPred_eq]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      forall_congr' fun b => forall_congr' (hs b)
  simp [F,Set.indicator,hi]

end Liu.Link.Meridian

/-! ## MeridianBand — Inner and outer sector bounds between two heights -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def band (V : Finset Space) (a : Space) (r s t : ℝ) :=
  strip a (wins V a r) s \ strip a (wins V a r) t

theorem mem_band : x ∈ band V a r s t ↔
    x ∈ unit ∧ x ∈ wins V a r ∧ s ≤ ⟪x,a⟫ ∧ ⟪x,a⟫ < t := by
  simp only [band,strip,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_ofPred_eq,← not_le]
  tauto

theorem band_area (ha : ‖a‖ = 1) (V : Finset Space) (r : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    angular.real (band V a r s t) = (t-s)*width V a r := by
  have hsub : strip a (wins V a r) t ⊆ strip a (wins V a r) s :=
    fun _ h => ⟨h.1,h.2.1,hst.trans h.2.2⟩
  rw [band,measureReal_sdiff hsub (strip_meas (wins_meas ..) ..),
    wins_area ha V r hs (hst.trans ht),wins_area ha V r (hs.trans hst) ht]
  ring

theorem lat_norm (ha : ‖a‖ = 1) (hx : x ∈ unit) :
    ‖lateral a x‖ = √(1-⟪x,a⟫^2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _),lat,norm_sub_sq_real,norm_smul,
    Real.norm_eq_abs,ha,unit_norm hx,mul_one,sq_abs,real_inner_smul_right]
  have hh : |⟪x,a⟫| ≤ 1 := by simpa [ha,unit_norm hx] using abs_real_inner_le_norm x a
  rw [sq_sqrt (by nlinarith [sq_abs ⟪x,a⟫,abs_nonneg ⟪x,a⟫])]
  ring

theorem threshold (b : Space) (ha : ‖a‖ = 1) (hx : x ∈ unit)
    (hs : 0 < ⟪x,a⟫) (ht : ⟪x,a⟫ < 1) :
    coeff a b ⟪x,a⟫ * ‖lateral a x‖ - ⟪lateral a x,b⟫ = ⟪x,a⟫ - ⟪x,b⟫ := by
  rw [lat_norm ha hx,coeff,mul_assoc,div_mul_cancel₀ _ (root_pos hs ht).ne',
    lat,inner_sub_left,real_inner_smul_left]
  ring

theorem lower (hv : ∀ a ∈ V, ‖a‖ = 1) (ha : a ∈ V) (hs : 0 < s) (ht : t < 1)
    (hx : x ∈ band V a s s t) (b) (hb : b ∈ V.erase a) : ⟪x,b⟫ < ⟪x,a⟫ := by
  obtain ⟨hx,hw,h₁,h₂⟩ := mem_band.mp hx
  have he := threshold b (hv _ ha) hx (hs.trans_le h₁) (h₂.trans ht)
  have hm : coeff a b s ≤ coeff a b ⟪x,a⟫ := by
    rcases h₁.eq_or_lt with h|h
    · rw [h]
    exact (coeff_strict (hv _ ha) (hv _ (mem_of_mem_erase hb)) (mem_erase.mp hb).1
      hs h (h₂.trans ht)).le
  linarith only [he,hw b hb,mul_le_mul_of_nonneg_right hm (norm_nonneg (lateral a x))]

theorem upper (hv : ∀ a ∈ V, ‖a‖ = 1) (ha : a ∈ V) (hx : x ∈ unit)
    (hs : 0 < ⟪x,a⟫) (hx' : ⟪x,a⟫ < t) (ht : t < 1)
    (hh : ∀ b ∈ V, ⟪x,b⟫ ≤ ⟪x,a⟫) : x ∈ wins V a t := by
  intro b hb
  have he := threshold b (hv _ ha) hx hs (hx'.trans ht)
  have hn : 0 < ‖lateral a x‖ := by rw [lat_norm (hv _ ha) hx];exact root_pos hs (hx'.trans ht)
  have hm := coeff_strict (hv _ ha) (hv _ (mem_of_mem_erase hb)) (mem_erase.mp hb).1 hs hx' ht
  linarith only [he,hh b (mem_of_mem_erase hb),mul_lt_mul_of_pos_right hm hn]

theorem disjoint_lower (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (ht : t < 1) :
    (V : Set Space).PairwiseDisjoint (fun a => band V a s s t) := by
  intro a ha b hb hne
  exact Set.disjoint_left.mpr fun _ hx hy =>
    (lower hv ha hs ht hx b (mem_erase.mpr ⟨hne.symm,hb⟩)).not_ge
      (lower hv hb hs ht hy a (mem_erase.mpr ⟨hne,ha⟩)).le

theorem sandwich (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    (⋃ a ∈ V, band V a s s t) ⊆ caps V (arccos s) \ caps V (arccos t) ∧
      caps V (arccos s) \ caps V (arccos t) ⊆ ⋃ a ∈ V, band V a t s t := by
  unfold caps
  rw [cos_arccos (by linarith) (by linarith : s ≤ 1),
    cos_arccos (by linarith) ht.le]
  constructor
  · intro x hx
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hu,_,h₁,h₂⟩ := mem_band.mp hx
    refine ⟨⟨hu,a,ha,h₁⟩,?_⟩
    rintro ⟨_,b,hb,hb'⟩
    by_cases h : b = a
    · subst b;exact h₂.not_ge hb'
    exact (lower hv ha hs ht hx b (mem_erase.mpr ⟨h,hb⟩)).not_ge (h₂.le.trans hb')
  rintro x ⟨⟨hu,a,ha,h⟩,hn⟩
  have hp : s ≤ projection V x := h.trans (le_sup' (fun y => ⟪x,y⟫) (mem_insert_of_mem ha))
  obtain ⟨b,hb,hb'⟩ := (projection_max (le_refl (projection V x))
    (projection_nn _ _)).resolve_left (hs.trans_le hp).ne'
  have h₁ := hp.trans hb'
  have h₂ : ⟪x,b⟫ < t := lt_of_not_ge fun hh => hn ⟨hu,b,hb,hh⟩
  exact Set.mem_iUnion₂.mpr ⟨b,hb,mem_band.mpr ⟨hu,upper hv hb hu (hs.trans_le h₁) h₂ ht
    (fun y hy => (le_sup' (fun y => ⟪x,y⟫) (mem_insert_of_mem hy)).trans hb'),h₁,h₂⟩⟩

end Liu.Link.Meridian

/-! ## MeridianDerivative — The height derivative of cap union area from total visible longitude -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def density (V : Finset Space) (t : ℝ) := 4*π*∑ a ∈ V, width V a t
def mass (V : Finset Space) (t : ℝ) := -capArea V (arccos t)

theorem increments (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    (t-s)*density V s ≤ mass V t - mass V s ∧
    mass V t - mass V s ≤ (t-s)*density V t := by
  let C := fun r => caps V (arccos r)
  have hc : C t ⊆ C s := caps_mono_radius V (arccos_nonneg _) (arccos_le_arccos hst.le)
    (arccos_le_pi _)
  have he : mass V t - mass V s = 4*π*angular.real (C s \ C t) := by
    rw [measureReal_sdiff hc (caps_closed ..).measurableSet]
    unfold mass capArea C;ring
  have he' (r) : (t-s)*density V r = 4*π*∑ a ∈ V, angular.real (band V a r s t) := by
    rw [density,mul_left_comm, mul_sum (a := t-s)]
    congr 1
    exact sum_congr rfl fun a ha => (band_area (hv _ ha) V r hs.le hst.le ht.le).symm
  obtain ⟨h₁,h₂⟩ := sandwich hv hs hst ht
  rw [he,he',he']
  constructor
  · rw [← measureReal_biUnion_finset (μ := angular) (disjoint_lower hv hs ht)
      (fun a _ => (strip_meas (wins_meas ..) ..).diff (strip_meas (wins_meas ..) ..)) (fun _ _ => measure_ne_top _ _)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono h₁ (measure_ne_top _ _)) (by positivity)
  exact mul_le_mul_of_nonneg_left ((measureReal_mono h₂ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) (by positivity)

theorem density_cont (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : 0 < t) (hu : t < 1) :
    ContinuousAt (density V) t :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun _ ha => (width_cont hv ha ht hu).tendsto)

theorem slopes (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    density V s ≤ _root_.slope (mass V) s t ∧ _root_.slope (mass V) s t ≤ density V t := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hst),div_le_iff₀ (sub_pos.mpr hst),
    mul_comm (density V s),mul_comm (density V t)]
  exact increments hv hs hst ht

theorem density_mono (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    density V s ≤ density V t :=
  (slopes hv hs hst ht).1.trans (slopes hv hs hst ht).2

theorem derivative (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (mass V) (density V t) t := by
  have h : ∀ᶠ s in 𝓝[≠] t,
      min (density V s) (density V t) ≤ _root_.slope (mass V) t s ∧
      _root_.slope (mass V) t s ≤ max (density V s) (density V t) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht hu)]
      with s hne hs
    rcases lt_or_gt_of_ne (show s ≠ t from hne) with h|h
    · rw [slope_comm]
      exact ⟨(min_le_left ..).trans (slopes hv hs.1 h hu).1,
        (slopes hv hs.1 h hu).2.trans (le_max_right ..)⟩
    exact ⟨(min_le_right ..).trans (slopes hv ht h hs.2).1,
      (slopes hv ht h hs.2).2.trans (le_max_left ..)⟩
  have hd := tendsto_nhdsWithin_of_tendsto_nhds (s := {t}ᶜ) (density_cont hv ht hu).tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)
  · simpa using hd.min (tendsto_const_nhds (x := density V t))
  · simpa using hd.max (tendsto_const_nhds (x := density V t))

end Liu.Link.Meridian

/-! ## CapSmooth — Continuous differentiability of equal cap union area below a hemisphere -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

theorem cos_range (hs : s ∈ Set.Ioo 0 (π/2)) : 0 < cos s ∧ cos s < 1 := by
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [hs.1,pi_pos],hs.2⟩,?_⟩
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hs.2,pi_pos]) hs.1

theorem at_angle (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : s ∈ Set.Ioo 0 (π/2)) :
    HasDerivAt (capArea V) (density V (cos s)*sin s) s := by
  have h := (derivative hv (cos_range hs).1 (cos_range hs).2).neg.comp s (hasDerivAt_cos s)
  rw [neg_mul_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  change capArea V t = -(-capArea V (arccos (cos t)))
  rw [neg_neg,arccos_cos ht.1.le (by linarith [ht.2,pi_pos])]

theorem smooth (V : Finset Space) (hv : ∀ a ∈ V, ‖a‖ = 1) :
    ContinuousOn (perimeter V) (Set.Ioo 0 (π/2)) ∧
    ∀ t ∈ Set.Ioo 0 (π/2), HasDerivAt (capArea V) (perimeter V t) t := by
  constructor
  · refine ContinuousOn.congr (f := fun t => density V (cos t)*sin t) ?_
      (fun t ht => (at_angle hv ht).deriv)
    intro s hs
    exact (((density_cont hv (cos_range hs).1 (cos_range hs).2).comp continuous_cos.continuousAt).mul
      continuous_sin.continuousAt).continuousWithinAt
  intro t ht
  rw [perimeter,(at_angle hv ht).deriv]
  exact at_angle hv ht

theorem perimeter_level (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : 0 < t) (hu : t < 1) :
    perimeter V (arccos t) = density V t * √(1-t^2) := by
  rw [perimeter,(at_angle hv (show arccos t ∈ Set.Ioo 0 (π/2) from
    ⟨arccos_pos.mpr hu,arccos_lt_pi_div_two.mpr ht⟩)).deriv,
    cos_arccos (by linarith) hu.le,sin_arccos]

theorem convex_mass (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : t < 1) :
    ConvexOn ℝ (Set.Icc 0 t) (mass V) := by
  have hm : ContinuousOn (mass V) (Set.Icc 0 t) := by
    refine ((area_cont hv le_rfl le_rfl).comp continuous_arccos.continuousOn ?_).neg
    intro s hs
    exact ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr hs.1⟩
  apply MonotoneOn.convexOn_of_deriv (convex_Icc ..) hm
  · rw [interior_Icc]
    exact fun x hx => (derivative hv hx.1 (hx.2.trans ht)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(derivative hv hx.1 (hx.2.trans ht)).deriv,(derivative hv hy.1 (hy.2.trans ht)).deriv]
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  exact density_mono hv hx.1 h (hy.2.trans ht)

end Liu.Link.Meridian

/-! ## LowerChord — Distribution function and chord bound after removing the polar atom -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def slab (V : Finset Space) (t : ℝ) := sublevel V t \ zeros V
def amount (V : Finset Space) (t : ℝ) := 4*π*angular.real (slab V t)

theorem slab_meas (V : Finset Space) (t : ℝ) : MeasurableSet (slab V t) :=
  (sublevel_meas ..).diff (unit_meas.inter
    (isClosed_eq (projection_cont V) continuous_const).measurableSet)

theorem amount_eq (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : 0 ≤ t) (hu : t < 1) :
    amount V t = mass V t - mass V 0 := by
  have hz : zeros V = sublevel V 0 := by
    ext x
    simp only [zeros,sublevel,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun h => h.le,fun h => le_antisymm h (projection_nn _ _)⟩
  have hs : sublevel V 0 ⊆ sublevel V t := fun _ h => ⟨h.1,le_trans h.2 ht⟩
  rw [amount,slab,hz,measureReal_sdiff hs (sublevel_meas ..),mass,mass,
    complement_area hv ht hu,complement_area hv le_rfl zero_lt_one]
  ring

theorem chord (hv : ∀ a ∈ V, ‖a‖ = 1) (ht : 0 < t) (hu : t < 1) :
    amount V t / t ≤ density V t ∧
    ∀ s ∈ Set.Icc 0 t, amount V s ≤ s*(amount V t/t) := by
  have hc := convex_mass hv hu
  have hl : (0:ℝ) ∈ Set.Icc 0 t := ⟨le_rfl,ht.le⟩
  have hr : t ∈ Set.Icc 0 t := ⟨ht.le,le_rfl⟩
  rw [amount_eq hv ht.le hu]
  constructor
  · simpa only [slope_def_field,sub_zero] using
      hc.slope_le_of_hasDerivAt hl hr ht (derivative hv ht hu)
  intro s hs
  rw [amount_eq hv hs.1 (hs.2.trans_lt hu),← mul_div_assoc,le_div_iff₀ ht]
  rcases hs.1.eq_or_lt with h|h
  · subst s; simp
  rcases hs.2.eq_or_lt with h'|h'
  · subst s; rw [mul_comm]
  have hh := hc.slope_mono_adjacent hl hr h h'
  rw [sub_zero,div_le_div_iff₀ h (sub_pos.mpr h')] at hh
  linarith

end Liu.Link.Meridian

/-! ## LowerCake — Layer integration at arbitrary cutoff height with zero projections excluded -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

theorem integrate_to {f g : ℝ → ℝ} (ht : t ∈ Set.Icc 0 R) (hs : s ∈ Set.Icc 0 t)
    (hg : ContinuousOn g (Set.Icc 0 R))
    (hd : ∀ {z}, z ∈ Set.Icc 0 R → HasDerivAt f (g z) z) :
    ∫ z in Set.Icc s t, g z = f t-f s := by
  have hi : Set.uIcc s t ⊆ Set.Icc 0 R := by
    rw [Set.uIcc_of_le hs.2];exact Set.Icc_subset_Icc hs.1 ht.2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd (hi hy))
    (hg.mono hi).intervalIntegrable

theorem slice_vertical (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : t ∈ Set.Icc 0 R)
    (hx : x ∈ slab V t) :
    (∫ z in Set.Icc 0 t, kernel V r x z) = profile r t-P r (projection V x) := by
  have hh : kernel V r x = (Set.Ici (projection V x)).indicator (Layers.rate r) := by
    ext z; simp only [kernel,Set.indicator_apply,Set.mem_Ici]
  have he : Set.Icc 0 t ∩ Set.Ici (projection V x) = Set.Icc (projection V x) t := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(projection_nn _ _).trans h.1,h.2⟩,h.1⟩⟩
  have hn : projection V x ≤ t := hx.1.2
  rw [hh,setIntegral_indicator measurableSet_Ici,he,integrate_to ht ⟨projection_nn _ _,hn⟩
    (rate_cont r) (d_profile r),profile_eq hr hu (hn.trans ht.2)]

theorem slice_horizontal (V : Finset Space) (r : ℝ) (hs : s ∈ Set.Icc 0 t) :
    (∫ x in slab V t, kernel V r x s ∂angular) = Layers.rate r s * angular.real (slab V s) := by
  have hm : MeasurableSet {x | projection V x ≤ s} :=
    (isClosed_le (projection_cont V) continuous_const).measurableSet
  have he : slab V t ∩ {x | projection V x ≤ s} = slab V s := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,le_trans h.1.2 hs.2⟩,h.2⟩,h.1.2⟩⟩
  have hh : (fun x => kernel V r x s) =
      {x | projection V x ≤ s}.indicator (fun _ => Layers.rate r s) := by
    ext; simp only [kernel,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [hh,setIntegral_indicator hm,he,setIntegral_const,smul_eq_mul,mul_comm]

theorem lower_identity (V : Finset Space) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (ht : t ∈ Set.Icc 0 R) :
    IntegrableOn (fun z => Layers.rate r z * amount V z) (Set.Icc 0 t) ∧
    Flux.below V r t = (factorR r-profile r t)*amount V t +
      ∫ z in Set.Icc 0 t, Layers.rate r z * amount V z := by
  have hm : MeasurableSet {w : Space × ℝ | projection V w.1 ≤ w.2} :=
    (isClosed_le ((projection_cont V).comp continuous_fst) continuous_snd).measurableSet
  have hi : Integrable (Layers.rate r) (volume.restrict (Set.Icc 0 t)) :=
    ((rate_cont r).mono (Set.Icc_subset_Icc le_rfl ht.2)).integrableOn_compact isCompact_Icc
  have hk : Integrable (Function.uncurry (kernel V r))
      ((angular.restrict (slab V t)).prod (volume.restrict (Set.Icc 0 t))) :=
    ((hi.comp_snd (angular.restrict (slab V t))).indicator hm).congr (by
      filter_upwards with w
      simp only [Set.indicator_apply,Set.mem_ofPred_eq,Function.uncurry,kernel])
  have he : Set.EqOn (fun z => 4*π*(∫ x in slab V t, kernel V r x z ∂angular))
      (fun z => Layers.rate r z * amount V z) (Set.Icc 0 t) := by
    intro z hz;dsimp only;rw [slice_horizontal V r hz,amount];ring
  refine ⟨IntegrableOn.congr_fun (hk.integral_prod_right.const_mul (4*π)) he measurableSet_Icc,?_⟩
  have hf : IntegrableOn (fun x => ∫ z in Set.Icc 0 t, kernel V r x z) (slab V t) angular :=
    hk.integral_prod_left
  have he' : Set.EqOn (fun x => factorR r-P r (projection V x))
      (fun x => (factorR r-profile r t)+(∫ z in Set.Icc 0 t, kernel V r x z)) (slab V t) := by
    intro x hx;dsimp only;rw [slice_vertical hr hu ht hx];ring
  rw [Flux.below,← slab,setIntegral_congr_fun (slab_meas V t) he',
    integral_add integrableOn_const hf,setIntegral_const,smul_eq_mul,
    integral_integral_swap (f := kernel V r) hk,
    ← setIntegral_congr_fun measurableSet_Icc he, integral_const_mul,amount]
  ring

end Liu.Link.Meridian

/-! ## LowerFlux — Lower flux in Section 8 from convexity of the height distribution and layer integration -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

theorem nonneg_H (hu : r ≤ 0.496) (ht : 0 ≤ t) (ht' : t ≤ R) : 0 ≤ H r t := by
  have hs : R ≤ √(1-t^2) := by
    rw [← root_R]
    exact sqrt_le_sqrt (by nlinarith)
  have hm : 4*r ≤ 3*√(1-t^2) := by linarith [rRange.1]
  exact mul_nonneg (show 0 ≤ factorR r by have := B.rho_pos;unfold factorR;positivity)
    (sub_nonneg.mpr ((div_le_iff₀ (by linarith [rRange.1] : 0 < 3*√(1-t^2))).mpr
      (by linarith only [mul_le_mul_of_nonneg_right hm ht])))

theorem moment_eval (r : ℝ) (ht : t ∈ Set.Icc 0 R) :
    (factorR r-profile r t)*t + P₀ r*(t/√(1-t^2))^3 = H r t := by
  have hn := (sqrt_pos.mpr (pos ht)).ne'
  unfold profile P₀ H
  field_simp
  ring_nf
  linarith only [congrArg (fun w => w*(factorR r*r*t)) (sq_sqrt (pos ht).le)]

theorem lower_flux (hv : ∀ a ∈ V, ‖a‖ = 1) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (ht : 0 < t) (ht' : t ≤ R) :
    Flux.below V r t ≤ H r t / √(1-t^2)*perimeter V (arccos t) := by
  have h : t ∈ Set.Icc 0 R := ⟨ht.le,ht'⟩
  have h₁ : t < 1 := by linarith [rRange.2]
  obtain ⟨hi,he⟩ := lower_identity V hr hu h
  obtain ⟨hd,hc⟩ := chord hv ht h₁
  let z := amount V t / t
  have hf : ContinuousOn (fun s => s*Layers.rate r s) (Set.Icc 0 R) :=
    continuousOn_id.mul (rate_cont r)
  have hmul : IntegrableOn (fun s => s*Layers.rate r s*z) (Set.Icc 0 t) :=
    ((hf.mono (Set.Icc_subset_Icc le_rfl ht')).mul continuousOn_const).integrableOn_compact isCompact_Icc
  have hb := setIntegral_mono_on hi hmul measurableSet_Icc (fun s hs => by
    change Layers.rate r s * amount V s ≤ s*Layers.rate r s*z
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (hc s hs) (rate_nn hr hs.1)])
  rw [integral_mul_const,integrate_to h ⟨le_rfl,ht.le⟩ hf (d_first r)] at hb
  simp only [zero_div,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at hb
  rw [he,perimeter_level hv ht h₁,show H r t / √(1-t^2) * (density V t * √(1-t^2)) =
    H r t * density V t from by field_simp [(root_pos ht h₁).ne']]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (nonneg_H hu ht.le ht'))
  have hz : t*z = amount V t := mul_div_cancel₀ _ ht.ne'
  change _ ≤ H r t * z
  rw [← moment_eval r h]
  linarith only [hb,congrArg (fun w => (factorR r-profile r t)*w) hz]

end Liu.Link.Meridian

/-! ## UpperChord — Secant slopes of the projection distribution between endpoint densities -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

def secant (V : Finset Space) (s t : ℝ) := (amount V t-amount V s)/(t-s)

theorem secant_data (hv : ∀ a ∈ V, ‖a‖ = 1) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    density V s ≤ secant V s t ∧ secant V s t ≤ density V t ∧
    amount V t - amount V s = (t-s)*secant V s t ∧
    ∀ z ∈ Set.Icc s t, amount V z-amount V s ≤ (z-s)*secant V s t := by
  have hd := slopes hv hs hst ht
  rw [slope_def_field] at hd
  have hq : secant V s t = (mass V t-mass V s)/(t-s) := by
    rw [secant,amount_eq hv (hs.trans hst).le ht,amount_eq hv hs.le (hst.trans ht)]
    ring
  refine ⟨hq.symm ▸ hd.1,hq.symm ▸ hd.2,(mul_div_cancel₀ _ (sub_pos.mpr hst).ne').symm,?_⟩
  intro z hz
  have h' := convex_mass hv ht
  rw [hq,amount_eq hv (hs.trans_le hz.1).le (hz.2.trans_lt ht),
    amount_eq hv hs.le (hst.trans ht),← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hst)]
  rcases hz.1.eq_or_lt with h|h
  · subst z;ring_nf;exact le_rfl
  rcases hz.2.eq_or_lt with hh|hh
  · subst z;ring_nf;exact le_rfl
  have hm := h'.slope_mono_adjacent ⟨hs.le,hst.le⟩ ⟨(hs.trans hst).le,le_rfl⟩ h hh
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hh)] at hm
  linarith

theorem integral_between (V : Finset Space) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    IntegrableOn (fun z => Layers.rate r z * (amount V z - amount V s)) (Set.Icc s t) ∧
    Flux.below V r t - Flux.below V r s =
      (factorR r-profile r t)*(amount V t-amount V s) +
        ∫ z in Set.Icc s t, Layers.rate r z * (amount V z-amount V s) := by
  have ht' : t ∈ Set.Icc 0 R := ⟨hs.trans hst,ht⟩
  have hs' : s ∈ Set.Icc 0 t := ⟨hs,hst⟩
  obtain ⟨hi,he⟩ := lower_identity V hr hu ht'
  obtain ⟨hi',he'⟩ := lower_identity V hr hu ⟨hs,hst.trans ht⟩
  have hf := hi.mono_set (Set.Icc_subset_Icc hs le_rfl)
  have hg : IntegrableOn (fun z => Layers.rate r z * amount V s) (Set.Icc s t) :=
    (((rate_cont r).mono (Set.Icc_subset_Icc hs ht)).mul continuousOn_const).integrableOn_compact
      isCompact_Icc
  simp_rw [mul_sub (Layers.rate r _)]
  refine ⟨hf.sub hg,?_⟩
  rw [he,he',integral_sub hf hg,integral_mul_const,integrate_to ht' hs' (rate_cont r)
    (d_profile r)]
  have h : (∫ z in Set.Icc 0 t, Layers.rate r z * amount V z) =
      (∫ z in Set.Icc 0 s, Layers.rate r z * amount V z) +
      ∫ z in Set.Icc s t, Layers.rate r z * amount V z := by
    simp only [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le ht'.1,← intervalIntegral.integral_of_le hs,
      ← intervalIntegral.integral_of_le hst]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hi')
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hf)).symm
  rw [h];ring

end Liu.Link.Meridian

/-! ## UpperAverage — Upper flux variation from a chord bound on the projection distribution -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

theorem band_moment (r : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    IntegrableOn (fun z => Layers.rate r z*(z-s)) (Set.Icc s t) ∧
    (factorR r-profile r t)*(t-s) +
      (∫ z in Set.Icc s t, Layers.rate r z*(z-s)) = H r t - H r s := by
  have ht' : t ∈ Set.Icc 0 R := ⟨hs.trans hst,ht⟩
  have hs' : s ∈ Set.Icc 0 t := ⟨hs,hst⟩
  have hf : ContinuousOn (fun z => z*Layers.rate r z) (Set.Icc 0 R) :=
    continuousOn_id.mul (rate_cont r)
  have hi := (hf.mono (Set.Icc_subset_Icc hs ht)).integrableOn_compact (μ := volume) isCompact_Icc
  have hj := ((rate_cont r).mono (Set.Icc_subset_Icc hs ht)).integrableOn_compact (μ := volume) isCompact_Icc
  have he : (fun z => Layers.rate r z*(z-s)) =
      (fun z => z*Layers.rate r z - Layers.rate r z*s) := by funext; ring
  rw [he]
  refine ⟨hi.sub (hj.mul_const s),?_⟩
  rw [integral_sub hi (hj.mul_const s),integral_mul_const,
    integrate_to ht' hs' hf (d_first r),integrate_to ht' hs' (rate_cont r) (d_profile r)]
  linarith only [moment_eval r ht',moment_eval r ⟨hs,hst.trans ht⟩]

theorem band_average (hv : ∀ a ∈ V, ‖a‖ = 1) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ R) :
    Flux.below V r t - Flux.below V r s ≤ (H r t - H r s)*secant V s t := by
  obtain ⟨hi,he⟩ := integral_between V hr hu hs.le hst.le ht
  obtain ⟨hj,hf⟩ := band_moment r hs.le hst.le ht
  obtain ⟨_,_,hz,hz'⟩ := secant_data hv hs hst (by linarith [rRange.2])
  have h := setIntegral_mono_on hi (hj.mul_const (secant V s t)) measurableSet_Icc (by
    intro z h
    have hn := rate_nn hr (hs.le.trans h.1)
    change Layers.rate r z * (amount V z-amount V s) ≤ Layers.rate r z*(z-s)*secant V s t
    exact (mul_le_mul_of_nonneg_left (hz' z h) hn).trans_eq (mul_assoc ..).symm)
  rw [integral_mul_const] at h
  rw [he,hz,← hf,add_mul,mul_assoc]
  exact add_le_add le_rfl h

open Oler.Local
variable {X : Finset Space} {p : Space}

theorem upper_shift (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hs : 0 < s) (hst : s < t) (ht : t ≤ R) :
    above X p V r t - above X p V r s ≤
      (field r t-field r s)*secant V s t := by
  have hd : ∀ v ∈ V, ‖v‖ = 1 := fun _ h => (hv.2 _ h).1
  obtain ⟨_,_,hz,_⟩ := secant_data hd hs hst (by linarith [rRange.2])
  have hb := band_average hd hr hu hs hst ht
  have he := level_split hx hp hv hr hu hs.le (hst.le.trans ht)
  have hf := level_split hx hp hv hr hu (hs.trans hst).le ht
  rw [amount_eq hd (hs.trans hst).le (by linarith [rRange.2]),
    amount_eq hd hs.le (by linarith [rRange.2]),mass,mass,mass] at hz
  have hg : field r t-field r s = H r t-H r s + B₀ r*(t-s) := by
    have hh := ht.trans (interval hr hu).1.le
    rw [field,ite_eq_left hh,field,ite_eq_left (hst.le.trans hh)]
    unfold raw H B₀;ring
  rw [hg]
  linarith only [hb,he,hf,congrArg (fun z => B₀ r*z) hz]

end Liu.Link.Meridian

/-! ## SingleLevel — A single upper estimate at R suffices in Section 8 -/
namespace Liu.Link.Meridian
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}

open Oler.Local
variable {X : Finset Space} {p : Space}

theorem high_eq (hv : ∀ a ∈ V, ‖a‖ = 1) :
    High X p V r (perimeter V (π/4)) ↔ field r R*density V R ≤ above X p V r R := by
  have he : arccos R = π/4 := by
    rw [← ArcTube.quarter,arccos_cos (by positivity) (by linarith [pi_pos])]
  rw [High,← he,perimeter_level hv R_pos (by linarith [rRange.2]),
    mul_comm (density V R),← mul_assoc,div_mul_cancel₀ _ (by rw [root_R];exact R_pos.ne')]

theorem both_fluxes (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hf : High X p V r (perimeter V (π/4))) :
    BoundaryFlux X p V r 0.521 (perimeter V angle₀) := by
  have hd : ∀ v ∈ V, ‖v‖ = 1 := fun _ h => (hv.2 _ h).1
  have hs : (0:ℝ) < 0.521 := by norm_num
  have ht : (0.521:ℝ) < R := by linarith [rRange.1]
  have he : (0.521:ℝ) < 1 := by norm_num
  refine ⟨?_,lower_flux hd hr hu hs ht.le⟩
  have hp' : 0 < field r R := by
    rw [field,ite_eq_left (interval hr hu).1.le,unit_raw]
    linarith [(unit_bounds hr hu).1]
  have hl := (high_eq hd).mp hf
  have hk := upper_shift hx hp hv hr hu hs ht le_rfl
  obtain ⟨h₁,h₂,_⟩ := secant_data hd hs ht (by linarith [rRange.2])
  rw [angle₀,perimeter_level hd hs he,mul_comm (density V _),← mul_assoc,
    div_mul_cancel₀ _ (root_pos hs he).ne']
  linarith only [hl,hk,mul_le_mul_of_nonneg_left h₁ (positive hr hu).le,
    mul_le_mul_of_nonneg_left h₂ hp'.le]

end Liu.Link.Meridian

namespace Liu.Link
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Flux Layers

/-- Second-order cap union bound with first derivative supplied by Meridian.smooth. -/
def Bending : Prop :=
  ∀ V : Finset Space, (∀ v ∈ V, ‖v‖ = 1) → ∀ a ∈ Set.Ioo 0 (π/2),
    ∃ E : Finset ℝ, ∀ s ∈ Set.Ioo a (π/2), s ∉ E →
      (caps V s ≠ unit ∨ 2 ≤ (pieces V a).card) →
      ∃ d, HasDerivAt (perimeter V) d s ∧ d ≤ 2*π*(pieces V a).card - capArea V s

/-- The upper bound used by induction is evaluated at π/4. -/
def UpperAtR : Prop :=
  ∀ (X : Finset Space), UnitSet X → 4 ≤ X.card →
    (∀ p ∈ X, ∀ q ∈ X, dist p q < (X.card:ℝ)-1) →
    ∀ r, B.Threshold X.card r → ∀ i ∉ deep X,
      ¬ (closedBall (site X i) R ⊆ parallel X r) →
      let p := site X i
      (12-kappa X p ≤ 7 → ∀ V, Bridged X p V → High X p V r (perimeter V (π/4))) ∧
      (8 ≤ X.card → 7 < 12-kappa X p → 12-kappa X p ≤ 11 →
        High X p (neighbours X p) r (perimeter (neighbours X p) (π/4)))

theorem UpperAtR.critical (u : UpperAtR) : CriticalFlux := by
  intro X hx hn hd r hr i hi he
  obtain ⟨hl,hh⟩ := u X hx hn hd r hr i hi he
  exact ⟨fun ht V hv _ => Meridian.both_fluxes hx (site_mem i) hv.dirs
      (B.threshold_above_star (by omega) hr).le (B.radius_four hn hr).le (hl ht V hv),
    fun ht V hv _ => hl ht V hv,hh⟩

theorem Results.single_level (H : Results) (hc : Isoperimetry) (hb : Bending)
    (u : UpperAtR) {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.seams ⟨hc,Meridian.smooth,hb⟩ u.critical hx hne hr

end Liu.Link
