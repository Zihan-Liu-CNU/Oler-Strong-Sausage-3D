module

public import Packing.SingleLevel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## AxialMeasure — Area under an affine height change preserving longitude -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

def bearing (a x : Space) := direction (Meridian.lateral a x)
def zone (a : Space) (s t : ℝ) := unit ∩ {x | s ≤ ⟪x,a⟫ ∧ ⟪x,a⟫ < t}
def spread (a : Space) (D : Set Space) := angular.real (strip a (bearing a ⁻¹' D) 0)

theorem bearing_meas (a : Space) : Measurable (bearing a) :=
  direction_meas.comp (Meridian.lateral a).continuous_of_finiteDimensional.measurable

theorem zone_meas (a : Space) (s t : ℝ) : MeasurableSet (zone a s t) :=
  unit_meas.inter (measurableSet_Ico.preimage (show Measurable (fun x : Space => ⟪x,a⟫) from
    (continuous_id.inner continuous_const).measurable))

theorem axial (ha : ‖a‖ = 1) (hd : MeasurableSet D) (hs : 0 ≤ s) (ht : s ≤ 1) :
    angular.real (strip a (bearing a ⁻¹' D) s) = (1-s)*spread a D := by
  apply strip_area ha (hd.preimage (bearing_meas a)) _ _ hs ht
  · intro r hr y
    simp only [Set.mem_preimage,bearing,map_smul,direction_smul _ hr]
  intro r y
  simp only [Set.mem_preimage,bearing,map_add,map_smul,
    show Meridian.lateral a a = 0 from by simp [lat,ha],smul_zero,zero_add]

theorem portion (ha : ‖a‖ = 1) (hd : MeasurableSet D) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    angular.real (zone a s t ∩ (bearing a ⁻¹' D)) = (t-s)*spread a D := by
  have he : zone a s t ∩ (bearing a ⁻¹' D) =
      strip a (bearing a ⁻¹' D) s \ strip a (bearing a ⁻¹' D) t := by
    ext x
    simp only [zone,strip,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_ofPred_eq,← not_le]
    tauto
  have hh : strip a (bearing a ⁻¹' D) t ⊆ strip a (bearing a ⁻¹' D) s :=
    fun _ h => ⟨h.1,h.2.1,hst.trans h.2.2⟩
  rw [he,measureReal_sdiff hh (strip_meas (hd.preimage (bearing_meas a)) ..),
    axial ha hd hs (hst.trans ht),axial ha hd (hs.trans hst) ht]
  ring

def coords (a : Space) (f : ℝ → ℝ) (x : Space) := (f ⟪x,a⟫,bearing a x)

theorem coords_meas (a : Space) {f : ℝ → ℝ} (hf : Continuous f) : Measurable (coords a f) :=
  (hf.comp (continuous_id.inner continuous_const)).measurable.prodMk (bearing_meas a)

theorem rectangle (ha : ‖a‖ = 1) (hd : MeasurableSet D) (hs : 0 ≤ s)
    (ht : t ≤ 1) (hl : 0 < l) (y : ℝ) :
    angular.real ((coords a (fun z => m+l*z) ⁻¹' (Set.Ici y ×ˢ D)) ∩ zone a s t) =
      max 0 (t-max s ((y-m)/l))*spread a D := by
  let z := max s ((y-m)/l)
  have he : (coords a (fun z => m+l*z) ⁻¹' (Set.Ici y ×ˢ D)) ∩ zone a s t =
      zone a z t ∩ (bearing a ⁻¹' D) := by
    ext x
    simp only [coords,Set.mem_inter_iff,Set.mem_prod,Set.mem_preimage,Set.mem_Ici,zone,
      Set.mem_ofPred_eq,z,max_le_iff,div_le_iff₀ hl]
    rw [mul_comm ⟪x,a⟫,sub_le_iff_le_add']
    tauto
  rw [he]
  rcases le_total z t with h|h
  · rw [portion ha hd (hs.trans (le_max_left ..)) h ht,max_eq_right (sub_nonneg.mpr h)]
  have hz : zone a z t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    hx.2.2.not_ge (h.trans hx.2.1)
  rw [hz,Set.empty_inter,measureReal_empty,max_eq_left (sub_nonpos.mpr h),zero_mul]

theorem extend_rect {μ ν : Measure (ℝ × Space)} [IsFiniteMeasure μ]
    (h : ∀ y D, MeasurableSet D → μ (Set.Ici y ×ˢ D) = ν (Set.Ici y ×ˢ D)) : μ = ν := by
  apply Measure.ext_prod
  intro S D hs hd
  have e : (μ.restrict (Prod.snd ⁻¹' D)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' D)).map Prod.fst := by
    apply Measure.ext_of_Ici
    intro y
    rw [Measure.map_apply measurable_fst measurableSet_Ici,
      Measure.map_apply measurable_fst measurableSet_Ici,
      Measure.restrict_apply (measurable_fst measurableSet_Ici),
      Measure.restrict_apply (measurable_fst measurableSet_Ici)]
    exact h y D hd
  have he := congrArg (fun m : Measure ℝ => m S) e
  rw [Measure.map_apply measurable_fst hs,Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs),Measure.restrict_apply (measurable_fst hs)] at he
  exact he

end Liu.Link.Transport

/-! ## AxialShift — Exact Jacobian for the motion of a spherical band -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem distribution (ha : ‖a‖ = 1) (hs : 0 ≤ s) (ht : t ≤ 1) (hl : 0 < l)
    (h₁ : m+l*s = r) (h₂ : m+l*t = t) (hr : 0 ≤ r) :
    (angular.restrict (zone a r t)).map (coords a (fun z => 0+1*z)) =
      ENNReal.ofReal l • (angular.restrict (zone a s t)).map (coords a (fun z => m+l*z)) := by
  apply extend_rect
  intro y D hd
  have he : MeasurableSet (Set.Ici y ×ˢ D) := measurableSet_Ici.prod hd
  rw [smul_apply,Measure.map_apply (coords_meas _ (by fun_prop)) he,
    Measure.map_apply (coords_meas _ (by fun_prop)) he,
    Measure.restrict_apply (he.preimage (coords_meas _ (by fun_prop))),
    Measure.restrict_apply (he.preimage (coords_meas _ (by fun_prop))),smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le]
  change angular.real _ = l*angular.real _
  rw [rectangle ha hd hr ht zero_lt_one,rectangle ha hd hs ht hl,← mul_assoc,mul_max_of_nonneg _ _ hl.le,
    mul_zero,mul_sub,mul_max_of_nonneg _ _ hl.le,mul_div_cancel₀ _ hl.ne',sub_zero,div_one]
  have hh : t-max r y = l*t - max (l*s) (y-m) := by
    rw [show l*t = t-m by linarith,show l*s = r-m by linarith,max_sub_sub_right]
    ring
  rw [hh]

def point (a u : Space) (t : ℝ) := t • a + √(1-t^2) • u
def move (a : Space) (m l : ℝ) (x : Space) :=
  point a (bearing a x) (m+l*⟪x,a⟫)

theorem restore (ha : ‖a‖ = 1) (hx : x ∈ unit) (h₁ : 0 ≤ ⟪x,a⟫) (h₂ : ⟪x,a⟫ < 1) :
    point a (bearing a x) ⟪x,a⟫ = x := by
  have hn := sqrt_pos.mpr (show 0 < 1-⟪x,a⟫^2 by nlinarith)
  rw [point,bearing,direction,lat_norm ha hx,smul_inv_smul₀ hn.ne',lat,add_sub_cancel]

theorem transfer (ha : ‖a‖ = 1) (hs : 0 ≤ s) (ht : t ≤ 1) (hl : 0 < l)
    (h₁ : m+l*s = r) (h₂ : m+l*t = t) (hr : 0 ≤ r)
    {A B : Set Space} (hb : MeasurableSet B) (hA : A ⊆ zone a s t)
    (h : ∀ x ∈ A, move a m l x ∈ B) : l*angular.real A ≤ angular.real B := by
  let P := fun z : ℝ × Space => point a z.2 z.1
  have hm : MeasurableSet (P ⁻¹' B) := hb.preimage
    (show Continuous P from by unfold P point;fun_prop).measurable
  have eq := congrArg (fun μ : Measure (ℝ × Space) => μ (P ⁻¹' B)) (distribution ha hs ht hl h₁ h₂ hr)
  change Measure.map _ _ _ = (ENNReal.ofReal l • Measure.map _ _) _ at eq
  rw [smul_apply,Measure.map_apply (coords_meas _ (by fun_prop)) hm,
    Measure.map_apply (coords_meas _ (by fun_prop)) hm,
    Measure.restrict_apply (hm.preimage (coords_meas _ (by fun_prop))),
    Measure.restrict_apply (hm.preimage (coords_meas _ (by fun_prop))),smul_eq_mul] at eq
  have hh := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le] at hh
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := angular)
    (show A ⊆ coords a (fun z => m+l*z) ⁻¹' (P ⁻¹' B) ∩ zone a s t from
      fun x hx => ⟨h _ hx,hA hx⟩) (measure_ne_top _ _)) hl.le) ?_
  apply le_trans (le_of_eq hh.symm)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro x ⟨hx,hz⟩
  change point a (bearing a x) (0+1*⟪x,a⟫) ∈ B at hx
  rwa [zero_add,one_mul,restore ha hz.1 (hr.trans hz.2.1) (hz.2.2.trans_le ht)] at hx

end Liu.Link.Transport

/-! ## AxialTravel — Chord length and occlusion errors along a meridian -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem bearing_data (ha : ‖a‖ = 1) (hx : x ∈ unit) (h₁ : 0 < ⟪x,a⟫)
    (h₂ : ⟪x,a⟫ < 1) : ‖bearing a x‖ = 1 ∧ ⟪bearing a x,a⟫ = 0 := by
  have hn : 0 < ‖Meridian.lateral a x‖ := by rw [lat_norm ha hx];exact root_pos h₁ h₂
  refine ⟨unit_norm (unit_mem (norm_pos_iff.mp hn)),?_⟩
  rw [bearing,direction,real_inner_smul_left,lat,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ha]
  ring

theorem point_data (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪u,a⟫ = 0)
    (ht : 0 < t) (h : t < 1) : point a u t ∈ unit ∧ ⟪point a u t,a⟫ = t := by
  constructor
  · rw [unit,mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      point,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      ha,hu,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u a,ho,sq_sqrt (by nlinarith : 0 ≤ 1-t^2)]
    ring
  rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    ha,ho];ring

theorem chord_length (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪u,a⟫ = 0)
    (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ‖point a u t - point a u s‖ * √(1-t^2) ≤ t-s := by
  have ht' := hs.trans_le hst
  have h₁ := root_pos hs (hst.trans_lt ht)
  have h₂ := root_pos ht' ht
  have h₃ : √(1-t^2) ≤ √(1-s^2) := sqrt_le_sqrt (by nlinarith)
  have he : (√(1-s^2)-√(1-t^2)) * √(1-t^2) ≤ (t-s)*t := by
    have h := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₃)
    nlinarith only [h,sq_sqrt (by nlinarith : 0 ≤ 1-s^2),sq_sqrt (by nlinarith : 0 ≤ 1-t^2),
      sq_nonneg (t-s)]
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h₃) h₂.le) he 2
  rw [← sq_le_sq₀ (by positivity) (sub_nonneg.mpr hst),mul_pow,point,point,add_sub_add_comm,
    ← sub_smul,← sub_smul,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,ha,hu,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm u a,ho]
  linarith only [hsq,congrArg (fun z => (t-s)^2*z) (sq_sqrt (by nlinarith : 0 ≤ 1-t^2))]

theorem travel (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪u,a⟫ = 0)
    {b : ℝ} (hb : R < b) (hb' : b < 0.79) (hs : 0 < s) (hst : s ≤ t)
    (ht : R ≤ t) (htb : t < b) (hh : 0 < h)
    (he : (t-s)*(b-R) = h*(b-t)) :
    ‖point a u t - point a u s‖ ≤ h/R := by
  have hn : R-2*(t-R) ≤ √(1-t^2) := by
    have he := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 7*R-5*t by linarith [rRange.1])
    exact le_sqrt_of_sq_le (by nlinarith only [he,R_sq])
  have hd : (b-t)*R ≤ (b-R)*√(1-t^2) := by
    linarith only [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hb.le),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3*R-2*b by linarith [rRange.1])]
  have hp := root_pos (hs.trans_le hst) (by linarith : t < 1)
  have h₁ := chord_length ha hu ho hs hst (by linarith)
  have h₂ := sub_pos.mpr hb
  rw [le_div_iff₀ R_pos]
  apply le_of_mul_le_mul_left _ (mul_pos hp h₂)
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg R_pos.le h₂.le),
    congrArg (fun z => z*R) he,mul_le_mul_of_nonneg_left hd hh.le]

end Liu.Link.Transport

/-! ## AxialBlock — Preservation of strict maximizers outside a boundary layer of thickness h+h² -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem increase (ha : ‖a‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ a)
    (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hh : ⟪point a u s,v⟫ ≤ s) : ⟪point a u t,v⟫ < t := by
  have h₁ : ⟪u,v⟫ ≤ coeff a v s := by
    rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left] at hh
    rw [coeff,← mul_div_assoc,le_div_iff₀ (root_pos hs (hst.trans ht))]
    linarith
  have h₂ := h₁.trans_lt (coeff_strict ha hv hne hs hst ht)
  rw [coeff,← mul_div_assoc,lt_div_iff₀ (root_pos (hs.trans hst) ht)] at h₂
  rw [point,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith

theorem blocking (hv : ‖v‖ = 1) (hx : x ∈ unit) (hy : y ∈ unit) (hh : 0 < h)
    (hd : ‖y-x‖ ≤ h/R) (hc : R ≤ ⟪y,v⟫) : ⟪y,v⟫ - ⟪x,v⟫ ≤ h+h^2 := by
  have hn : ‖v-⟪y,v⟫ • y‖ ≤ R := by
    rw [← sq_le_sq₀ (norm_nonneg _) R_pos.le,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      unit_norm hy,hv,mul_one,sq_abs,real_inner_smul_right,real_inner_comm y v]
    nlinarith [R_sq,R_pos]
  have h₁ := (real_inner_le_norm (y-x) (v-⟪y,v⟫ • y)).trans
    (mul_le_mul hd hn (norm_nonneg _) (div_nonneg hh.le R_pos.le))
  rw [div_mul_cancel₀ _ R_pos.ne',inner_sub_right,real_inner_smul_right,
    inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,unit_norm hy,real_inner_comm y x] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [norm_sub_sq_real,unit_norm hx,unit_norm hy,div_pow,R_sq] at h₂
  have h₃ := real_inner_le_norm y v
  rw [unit_norm hy,hv] at h₃
  have h₄ := real_inner_le_norm y x
  rw [unit_norm hy,unit_norm hx] at h₄
  nlinarith only [h₁,h₂,h₃,h₄,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]

def skin (X : Finset Space) (p : Space) (h : ℝ) :=
  ⋃ q ∈ Loss.nearby X p, sky X p ∩
    {x | R*‖q-p‖ - (h+h^2) ≤ ⟪x,direction (q-p)⟫}

theorem skin_meas (X : Finset Space) (p : Space) (h : ℝ) : MeasurableSet (skin X p h) :=
  MeasurableSet.biUnion (Loss.nearby X p).countable_toSet fun _ _ =>
    (sky_compact ..).measurableSet.inter
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

theorem clear_move (hx : UnitSet X) (hp : p ∈ X) (hs : x ∈ sky X p)
    (ht : projection V x < 0.775) (hv : neighbours X p ⊆ V)
    (hh : 0 < h) (hh' : h < 0.0009) (hn : x ∉ skin X p h)
    (hy : y ∈ unit) (hd : ‖y-x‖ ≤ h/R) : y ∈ sky X p := by
  rw [sky_eq]
  refine ⟨hy,?_⟩
  intro q hq _
  by_contra! he
  have hpq := mem_erase.mp hq
  have hl : 1 ≤ ‖q-p‖ := by nlinarith [hx hpq.2 hp hpq.1,norm_nonneg (q-p)]
  have hu := unit_norm (unit_mem (sub_ne_zero.mpr hpq.1))
  have hc := blocking hu hs.1 hy hh hd (le_trans (by nlinarith [R_pos]) he.le)
  have hi : ⟪x,direction (q-p)⟫ ≤ projection V x :=
    le_sup' (fun z => ⟪x,z⟫) (mem_insert_of_mem (hv (mem_image_of_mem _ hq)))
  have hb : ‖p-q‖ ≤ 1.10 := by
    rw [norm_sub_rev]
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h R_pos,rRange.1]
  exact hn (Set.mem_iUnion₂.mpr ⟨q,mem_filter.mpr ⟨hq,hb⟩,hs,by
    change R*‖q-p‖-(h+h^2) ≤ ⟪x,direction (q-p)⟫
    linarith only [he,hc]⟩)

end Liu.Link.Transport

/-! ## AxialBelt — Moving bands assigned to maximizing directions into pairwise disjoint targets -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

def belt (X : Finset Space) (p : Space) (V : Finset Space) (s t : ℝ) :=
  sky X p ∩ {x | s < projection V x ∧ projection V x < t}

def land (X : Finset Space) (p : Space) (V : Finset Space) (a : Space) (t : ℝ) :=
  belt X p V R t ∩ {x | ∀ b ∈ V.erase a, ⟪x,b⟫ < ⟪x,a⟫}

theorem belt_meas (X : Finset Space) (p : Space) (V : Finset Space) (s t : ℝ) :
    MeasurableSet (belt X p V s t) :=
  (sky_compact ..).measurableSet.inter (measurableSet_Ioo.preimage (projection_cont V).measurable)

theorem land_meas (X : Finset Space) (p : Space) (V : Finset Space) (a : Space) (t : ℝ) :
    MeasurableSet (land X p V a t) := by
  refine (belt_meas ..).inter ?_
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.biInter (V.erase a).countable_toSet fun b _ =>
    (isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)).measurableSet

theorem landed (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (ht : R < t) (ht' : t < 0.775) (hh : 0 < h) (hh' : h < 0.0009)
    (hl : 0 < l) (h₁ : m+l*(R-h) = R) (h₂ : m+l*t = t)
    (ha : a ∈ V) (he : x ∈ belt X p V (R-h) t \ skin X p h)
    (hm : projection V x = ⟪x,a⟫) :
    move a m l x ∈ land X p V a t := by
  have hn := (hv.2 _ ha).1
  have hx' := he.1.1.1
  have hs : R-h < ⟪x,a⟫ := hm ▸ he.1.2.1
  have hs' : ⟪x,a⟫ < t := hm ▸ he.1.2.2
  let z := m+l*⟪x,a⟫
  have hz : R < z := lt_of_eq_of_lt h₁.symm (add_lt_add_right (mul_lt_mul_of_pos_left hs hl) m)
  have hz' : z < t := lt_of_lt_of_eq
    (add_lt_add_right (mul_lt_mul_of_pos_left hs' hl) m) h₂
  have hg : (z-⟪x,a⟫)*(t-R) = h*(t-z) := by
    unfold z
    linear_combination (t-⟪x,a⟫)*h₁ - (R-h-⟪x,a⟫)*h₂
  have hd : ⟪x,a⟫ < z := sub_pos.mp (pos_of_mul_pos_left
    (lt_of_lt_of_eq (mul_pos hh (sub_pos.mpr hz')) hg.symm) (sub_pos.mpr ht).le)
  have hl' : 0 < ⟪x,a⟫ := by linarith [rRange.1]
  have hu : z < 1 := by linarith
  obtain ⟨hb,ho⟩ := bearing_data hn hx' hl' (hd.trans hu)
  obtain ⟨hy,hy'⟩ := point_data hn hb ho (R_pos.trans hz) hu
  have hd' : ‖move a m l x - x‖ ≤ h/R := by
    have := travel hn hb ho ht (by linarith) hl' hd.le hz.le hz' hh hg
    rwa [restore hn hx' hl'.le (hd.trans hu)] at this
  have hc := clear_move hx hp he.1.1 (he.1.2.2.trans ht') hv.1 hh hh' he.2 hy hd'
  have hrel (b) (h : b ∈ V.erase a) : ⟪move a m l x,b⟫ < z := by
    obtain ⟨hne,hb'⟩ := mem_erase.mp h
    apply increase hn (hv.2 _ hb').1 hne hl' hd hu
    rw [restore hn hx' hl'.le (hd.trans hu),← hm]
    exact le_sup' _ (mem_insert_of_mem hb')
  have heq : projection V (move a m l x) = z := by
    refine le_antisymm (sup'_le _ _ fun b h => ?_) (le_trans hy'.symm.le
      (show ⟪move a m l x,a⟫ ≤ projection V (move a m l x) from le_sup' _ (mem_insert_of_mem ha)))
    rcases mem_insert.mp h with rfl|h
    · rw [inner_zero_right];exact (R_pos.trans hz).le
    by_cases he : b = a
    · subst b;exact hy'.le
    exact (hrel _ (mem_erase.mpr ⟨he,h⟩)).le
  exact ⟨⟨hc,heq.symm ▸ hz,heq.symm ▸ hz'⟩,fun b h => (hrel b h).trans_eq hy'.symm⟩

end Liu.Link.Transport

/-! ## AxialSum — Summing over maximizers and subtracting the visible boundary layer -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem belt_bound (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (ht : R < t) (ht' : t < 0.775) (hh : 0 < h) (hh' : h < 0.0009) :
    angular.real (belt X p V (R-h) t) - angular.real (belt X p V R t) ≤
      h/(t-R) * angular.real (belt X p V R t) + angular.real (skin X p h) := by
  let l := (t-R)/(t-R+h)
  let m := t-l*t
  have hn : 0 < R-h := by linarith [rRange.1]
  have hs := sub_pos.mpr ht
  have hl : 0 < l := by unfold l;positivity
  have h₁ : m+l*(R-h) = R := by unfold m l;field_simp;ring
  have h₂ : m+l*t = t := by unfold m;ring
  let B := belt X p V (R-h) t \ skin X p h
  let A := fun a => B ∩ {x | projection V x = ⟪x,a⟫}
  let C := fun a => land X p V a t
  have hsub : B ⊆ ⋃ a ∈ V, A a := by
    intro x h
    have hu := hn.trans h.1.2.1
    obtain ⟨a,ha,he⟩ := (projection_max (le_refl (projection V x)) (projection_nn _ _)).resolve_left hu.ne'
    exact Set.mem_iUnion₂.mpr ⟨a,ha,h,le_antisymm he
      (le_sup' (fun v => ⟪x,v⟫) (mem_insert_of_mem ha))⟩
  have hd : (V : Set Space).PairwiseDisjoint C := by
    intro a ha b hb hne
    exact Set.disjoint_left.mpr fun _ h k =>
      (h.2 b (mem_erase.mpr ⟨hne.symm,hb⟩)).not_ge (k.2 a (mem_erase.mpr ⟨hne,ha⟩)).le
  have hf : l*angular.real B ≤ angular.real (belt X p V R t) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)) hl.le)
    rw [mul_sum]
    apply le_trans (b := ∑ a ∈ V, angular.real (C a))
    · refine sum_le_sum fun a ha => transfer (hv.2 _ ha).1 hn.le (by linarith) hl h₁ h₂
        R_pos.le (land_meas ..) ?_ (fun _ h => landed hx hp hv ht ht' hh hh' hl h₁ h₂ ha h.1 h.2)
      rintro x ⟨h,hx'⟩
      change projection V x = ⟪x,a⟫ at hx'
      exact ⟨h.1.1.1,le_trans h.1.2.1.le hx'.le,hx'.symm.trans_lt h.1.2.2⟩
    rw [← measureReal_biUnion_finset hd (fun _ _ => land_meas ..) (fun _ _ => measure_ne_top _ _)]
    exact measureReal_mono (fun _ h => by obtain ⟨_,_,h⟩ := Set.mem_iUnion₂.mp h;exact h.1)
  have hu : angular.real (belt X p V (R-h) t) ≤ angular.real B + angular.real (skin X p h) :=
    (measureReal_mono (show belt X p V (R-h) t ⊆ B ∪ skin X p h from
      fun _ h => or_iff_not_imp_right.mpr (fun hn => ⟨h,hn⟩)) (measure_ne_top _ _)).trans
        (measureReal_union_le ..)
  have hh₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 1+h/(t-R) by positivity)
  rw [← mul_assoc,show (1+h/(t-R))*l=1 by unfold l;field_simp] at hh₁
  linarith only [hu,hh₁]

theorem cost_bound (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (ht : R < t) (ht' : t < 0.775) (hh : 0 < h) (hh' : h < 0.0009) :
    Meridian.mass V R - Meridian.mass V (R-h) ≤
      h/(t-R)*(4*π*angular.real (belt X p V R t)) + 4*π*angular.real (skin X p h) := by
  have hd : ∀ a ∈ V, ‖a‖ = 1 := fun _ ha => (hv.2 _ ha).1
  have he : belt X p V (R-h) t \ belt X p V R t = sublevel V R \ sublevel V (R-h) := by
    ext x
    constructor
    · rintro ⟨⟨hx,h₁,h₂⟩,hn⟩
      exact ⟨⟨hx.1,le_of_not_gt (fun h => hn ⟨hx,h,h₂⟩)⟩,fun h => h₁.not_ge h.2⟩
    rintro ⟨hx',hn⟩
    exact ⟨⟨sublevel_sky hx hp hv.1 le_rfl hx',lt_of_not_ge fun h => hn ⟨hx'.1,h⟩,
      lt_of_le_of_lt hx'.2 ht⟩,fun h => h.2.1.not_ge hx'.2⟩
  have h₁ : belt X p V R t ⊆ belt X p V (R-h) t :=
    fun _ h => ⟨h.1,lt_trans (sub_lt_self _ hh) h.2.1,h.2.2⟩
  have h₂ : sublevel V (R-h) ⊆ sublevel V R :=
    fun _ h => ⟨h.1,le_trans h.2 (sub_le_self _ hh.le)⟩
  have hh₁ := belt_bound hx hp hv ht ht' hh hh'
  rw [← measureReal_sdiff h₁ (belt_meas ..),he,measureReal_sdiff h₂ (sublevel_meas ..)] at hh₁
  rw [Meridian.mass,Meridian.mass,complement_area hd R_pos.le (by linarith [rRange.2]),
    complement_area hd (by linarith [rRange.1]) (by linarith [rRange.2])]
  linarith only [mul_le_mul_of_nonneg_left hh₁ (show 0 ≤ 4*π by positivity)]

end Liu.Link.Transport

/-! ## AxialFrame — Rotating occluding-circle directions into two-site power diagram coordinates -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

open Oler.Edge Oler.Power.Axial
def gate (X : Finset Space) (p q : Space) :=
  unit ∩ {u | point (direction (q-p)) u (R*‖q-p‖) ∈ sky X p}

theorem gate_meas (X : Finset Space) (p q : Space) : MeasurableSet (gate X p q) :=
  unit_meas.inter ((sky_compact X p).measurableSet.preimage
    (show Continuous (fun u => point (direction (q-p)) u (R*‖q-p‖)) by unfold point;fun_prop).measurable)

theorem forward (W : Wheel X p q) :
    lin (align W.F) (direction (q-p)) = loc (1,0) := by
  rw [direction,map_smul,Oler.Power.diff,align_left,align_right,right,left,ls,lm,
    norm_sub_rev,axis_length W.F]
  have hp := ap W.F.e
  simp only [sub_self,smul_zero]
  congr 2
  field_simp;ring

theorem radial_scale (W : Wheel X p q) :
    R * √(1-(R*‖q-p‖)^2) = W.F.e.m := by
  rw [norm_sub_rev,axis_length W.F,
    ← sq_eq_sq₀ (mul_nonneg R_pos.le (sqrt_nonneg _)) W.F.e.mpos.le,mul_pow,sq_sqrt]
  · rw [mul_pow,R_sq];linarith [W.F.e.radii]
  rw [mul_pow,R_sq]
  nlinarith [W.F.e.radii,sq_nonneg W.F.e.m]

theorem rim_point (W : Wheel X p q) (y : Plane) :
    align W.F (onSphere p R (point (direction (q-p))
      ((lin (align W.F)).symm (direction (loc (0,y)))) (R*‖q-p‖))) =
      loc (0,(W.F.e.m/‖y‖) • y) := by
  let f := align W.F
  have ha (x : Space) : f (x+p) = lin f x + f p := by
    have h := Oler.Power.diff f (x+p) p
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have h₁ : ‖loc (0,y)‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Rays.loc_norm];ring
  rw [onSphere,ha,map_smul,point,map_add,map_smul,map_smul,LinearIsometryEquiv.apply_symm_apply,
    forward W,show f p = L W.F.e from align_left W.F,smul_add,smul_smul,smul_smul,
    radial_scale W,direction,smul_smul,h₁,lm,lm,la,L,left,la]
  have he : R*(R*‖q-p‖) = W.F.e.a := by
    rw [norm_sub_rev,axis_length W.F,← mul_assoc,← pow_two,R_sq];ring
  rw [he];simp [div_eq_mul_inv]

theorem disk_subset (W : Wheel X p q) :
    {y : Plane | (lin (align W.F)).symm (loc (0,y)) ∈
      bearing (direction (q-p)) ⁻¹' gate X p q} ⊆ C W.F.e (X.image (align W.F)) := by
  intro y hy z hz
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hz
  let f := lin (align W.F)
  have he : ⟪f.symm (loc (0,y)),direction (q-p)⟫ = 0 := by
    rw [← f.inner_map_map,LinearIsometryEquiv.apply_symm_apply,forward W,Rays.axis_inner];ring
  change direction (Meridian.lateral _ (f.symm (loc (0,y)))) ∈ gate X p q at hy
  rw [lat,he,zero_smul,sub_zero,direction_map] at hy
  rw [← rim_point W,(align W.F).dist_eq]
  exact hy.2.2.2 z' hz'

end Liu.Link.Transport

/-! ## AxialAngle — Bounding visible longitude by the actual two-site azimuth -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

open Oler.Edge Oler.Power.Axial
def angleCost (X : Finset Space) (p q : Space) :=
  4*π * spread (direction (q-p)) (gate X p q)

theorem gate_cost (W : Wheel X p q) : angleCost X p q ≤ theta X (two p q) p q := by
  let f := align W.F
  let e := W.F.e
  let a := direction (q-p)
  let D := bearing a ⁻¹' gate X p q
  let g := (lin f).symm
  have ha : ‖a‖ = 1 := unit_norm (unit_mem (sub_ne_zero.mpr (frame_ne W.F).symm))
  have h₁ (r : ℝ) (hr : 0 < r) (y) : r • y ∈ D ↔ y ∈ D := by
    simp only [D,Set.mem_preimage,bearing,map_smul,direction_smul _ hr]
  have h₂ (r : ℝ) (y) : r • a + y ∈ D ↔ y ∈ D := by
    simp only [D,Set.mem_preimage,bearing,map_add,map_smul,
      show Meridian.lateral a a = 0 from by simp [lat,ha],smul_zero,zero_add]
  have hg : g (loc (1,0)) = a := (lin f).symm_apply_eq.mpr (forward W).symm
  have he := strip_disk ((gate_meas X p q).preimage (bearing_meas a)) h₁ h₂ g hg le_rfl zero_le_one
  have hk : act f (two p q) = two (L e) (Axial.H e) := by
    simp [act,two,f,align_left,align_right,L,Axial.H,e]
  have hf : Good e (X.image f) := ⟨Circular.unit_image W.unit f,hk ▸ W.pair.iso f⟩
  have ht := W.pair.theta_iso f W.unit (by simp [two]) (by simp [two]) (frame_ne W.F)
  rw [hk,show f p = L e from align_left W.F,show f q = Axial.H e from align_right W.F,
    theta_value hf] at ht
  have h₃ : diskArea {y : Plane | g (loc (0,y)) ∈ D} ≤ N e (X.image f) :=
    measureReal_mono (Set.inter_subset_inter (disk_subset W) (Set.Subset.refl _))
      (measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne)
  rw [← ht]
  change 4*π*angular.real (strip a D 0) ≤ _
  rw [he]
  convert mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2) using 1
  field_simp;ring

theorem paid (hx : UnitSet X) (hp : p ∈ X) (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    unitValue r * (∑ q ∈ Loss.nearby X p, angleCost X p q) ≤ 4*π*Loss.charge X r p := by
  rw [Loss.charge,mul_div_cancel₀ _ (by positivity : 4*π ≠ 0),mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨W⟩ := Loss.exists_wheel hx hp hq
  obtain ⟨hh,hl⟩ := mem_filter.mp hq
  obtain ⟨hn,hq'⟩ := mem_erase.mp hh
  have hs : 1 ≤ ‖p-q‖ := by nlinarith [hx hp hq' hn.symm,norm_nonneg (p-q)]
  rw [mul_comm]
  exact mul_le_mul (gate_cost W)
    (by linarith [short_edge hr (by linarith) hs hl]) (by linarith [(unit_bounds hr hu).1])
    (by unfold theta; positivity)

end Liu.Link.Transport

/-! ## AxialLimit — Continuity of outer approximation for visible longitudes including the empty case -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

def outer (X : Finset Space) (p q : Space) (h : ℝ) :=
  unit ∩ {u | point (direction (q-p)) u (R*‖q-p‖) ∈ cthickening (2*(h+h^2)) (sky X p)}

def toll (X : Finset Space) (p q : Space) (h : ℝ) :=
  4*π * spread (direction (q-p)) (outer X p q h)

theorem outer_meas (X : Finset Space) (p q : Space) (h : ℝ) : MeasurableSet (outer X p q h) :=
  unit_meas.inter (isClosed_cthickening.measurableSet.preimage
    (show Continuous (fun u => point (direction (q-p)) u (R*‖q-p‖)) by unfold point;fun_prop).measurable)

theorem outer_zero (X : Finset Space) (p q : Space) : outer X p q 0 = gate X p q := by
  simp [outer,gate,cthickening_zero,(sky_compact X p).isClosed.closure_eq]

theorem outside_limit (S : Set Space) (hs : IsClosed S) (x : Space) :
    ∀ᶠ h : ℝ in 𝓝 0, (x ∈ cthickening (2*(h+h^2)) S ↔ x ∈ S) := by
  by_cases hx : x ∈ S
  · exact Eventually.of_forall fun _ => iff_of_true (self_subset_cthickening _ hx) hx
  have hn : 0 < infEDist x S := by
    by_contra! he
    have ht : x ∈ cthickening 0 S := mem_cthickening_iff.mpr (by simpa using he)
    rw [cthickening_zero,hs.closure_eq] at ht
    exact hx ht
  have h : Tendsto (fun z : ℝ => ENNReal.ofReal (2*(z+z^2))) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℝ => ENNReal.ofReal (2*(z+z^2))) from
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun z : ℝ => 2*(z+z^2)))).tendsto 0
  filter_upwards [h.eventually (gt_mem_nhds hn)] with z hz
  exact iff_of_false (fun he => (not_lt_of_ge (mem_cthickening_iff.mp he)) hz) hx

theorem toll_limit (X : Finset Space) (p q : Space) :
    Tendsto (toll X p q) (𝓝 0) (𝓝 (angleCost X p q)) := by
  let a := direction (q-p)
  let S := fun h => strip a (bearing a ⁻¹' outer X p q h) 0
  have hm (h) : MeasurableSet (S h) :=
    strip_meas ((outer_meas ..).preimage (bearing_meas a)) _ _
  let F := fun h => (S h).indicator (fun _ => (1:ℝ))
  have he (h) : toll X p q h = 4*π*(∫ x, F h x ∂angular) := by
    unfold F
    rw [integral_indicator (hm h),setIntegral_const,smul_eq_mul,mul_one];rfl
  rw [show angleCost X p q = toll X p q 0 from by rw [angleCost,toll,outer_zero],funext he]
  apply tendsto_const_nhds.mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun h => (measurable_const.indicator (hm h)).aestronglyMeasurable)
    (Eventually.of_forall fun h => ae_of_all _ fun x => ?_) (integrable_const _) ?_
  · simp [F,Set.indicator];split <;> norm_num
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [outside_limit _ (sky_compact X p).isClosed
    (point a (bearing a x) (R*‖q-p‖))] with z hz
  have hi : x ∈ S z ↔ x ∈ S 0 := by
    simp only [S,outer,strip,Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq]
    simp only [a] at hz ⊢
    simp only [hz,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,cthickening_zero,
      (sky_compact X p).isClosed.closure_eq]
  simp [F,Set.indicator,hi]

end Liu.Link.Transport

/-! ## AxialSkin — Summation of boundary layers over neighbors including overlaps and endpoints -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem outer_mem (ha : ‖a‖ = 1) (hx : x ∈ sky X p)
    (hs : 0 < ⟪x,a⟫) (ht : ⟪x,a⟫ < t) (ht' : t < 0.8)
    (hd : t-(h+h^2) ≤ ⟪x,a⟫) :
    bearing a x ∈ unit ∧ point a (bearing a x) t ∈ cthickening (2*(h+h^2)) (sky X p) := by
  obtain ⟨hb,ho⟩ := bearing_data ha hx.1 hs (by linarith)
  refine ⟨by simpa [unit,mem_sphere] using hb,mem_cthickening_of_dist_le _ _ _ _ hx ?_⟩
  have hl := chord_length ha hb ho hs ht.le (by linarith)
  rw [restore ha hx.1 hs.le (by linarith)] at hl
  have hn : 0.5 ≤ √(1-t^2) := le_sqrt_of_sq_le (by nlinarith)
  rw [dist_eq_norm]
  linarith only [hd,hl,mul_le_mul_of_nonneg_left hn (norm_nonneg (point a (bearing a x) t-x))]

theorem strip_bound (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ Loss.nearby X p)
    (hh : 0 < h) (hh' : h < 0.0009) :
    4*π*angular.real (sky X p ∩ {x | R*‖q-p‖ - (h+h^2) ≤ ⟪x,direction (q-p)⟫}) ≤
      (h+h^2)*toll X p q h := by
  obtain ⟨hq,hl⟩ := mem_filter.mp hq
  obtain ⟨hn,hq'⟩ := mem_erase.mp hq
  rw [norm_sub_rev] at hl
  have hd : 1 ≤ ‖q-p‖ := by nlinarith [hx hq' hp hn,norm_nonneg (q-p)]
  let a := direction (q-p)
  let t := R*‖q-p‖
  have ha : ‖a‖ = 1 := unit_norm (unit_mem (sub_ne_zero.mpr hn))
  have ht : R ≤ t := by unfold t;nlinarith [R_pos]
  have ht' : t < 0.8 := by unfold t;nlinarith [rRange.2,R_pos]
  have hs : 0 < t-(h+h^2) := by nlinarith [rRange.1]
  let B := zone a (t-(h+h^2)) t ∩ bearing a ⁻¹' outer X p q h
  have he : (sky X p ∩ {x | t - (h+h^2) ≤ ⟪x,a⟫}) ≤ᵐ[angular] B := by
    filter_upwards [circle_null ha (R_pos.le.trans ht) (by linarith : t < 1)] with x hx' hm
    have h₁ : ⟪x,a⟫ ≤ t := (clear_iff (unit_norm hm.1.1) hn).mp (hm.1.2.2 q hq')
    have h₂ := lt_of_le_of_ne h₁ hx'
    exact ⟨⟨hm.1.1,hm.2,h₂⟩,outer_mem ha hm.1 (hs.trans_le hm.2) h₂ ht' hm.2⟩
  have hh₁ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
  change angular.real _ ≤ angular.real B at hh₁
  unfold B at hh₁
  rw [portion ha (outer_meas ..) hs.le (by nlinarith) (by linarith),sub_sub_cancel] at hh₁
  rw [toll,mul_left_comm (h+h^2)]
  exact mul_le_mul_of_nonneg_left hh₁ (by positivity)

theorem skin_bound (hx : UnitSet X) (hp : p ∈ X) (hh : 0 < h) (hh' : h < 0.0009) :
    4*π*angular.real (skin X p h) ≤ (h+h^2) * ∑ q ∈ Loss.nearby X p, toll X p q h := by
  unfold skin
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le ..) (by positivity))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ hq => strip_bound hx hp hq hh hh'

end Liu.Link.Transport

/-! ## AxialDerivative — Differentiating the finite-step area inequality at zero -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem limit_bound (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (ht : R < t) (ht' : t < 0.775) :
    density V R ≤ 4*π*angular.real (belt X p V R t)/(t-R) +
      ∑ q ∈ Loss.nearby X p, angleCost X p q := by
  have hm := derivative (V := V) (fun _ ha => (hv.2 _ ha).1) R_pos (by linarith [rRange.2])
  have hr : Tendsto (fun h : ℝ => R-h) (𝓝[>] 0) (𝓝[≠] R) := by
    rw [tendsto_nhdsWithin_iff]
    have ho : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa using (tendsto_const_nhds (x := R)).sub ho,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (sub_lt_self R (show 0 < h from hh)).ne
  have hl := (hasDerivAt_iff_tendsto_slope.mp hm).comp hr
  have hq : Tendsto (fun h : ℝ => ∑ q ∈ Loss.nearby X p, toll X p q h) (𝓝[>] 0)
      (𝓝 (∑ q ∈ Loss.nearby X p, angleCost X p q)) :=
    tendsto_finsetSum _ fun _ _ => tendsto_nhdsWithin_of_tendsto_nhds (toll_limit ..)
  have ho : Tendsto (fun h : ℝ => 1+h) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous (fun h : ℝ => 1+h) by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto
  have hf := (tendsto_const_nhds (x := 4*π*angular.real (belt X p V R t)/(t-R))).add (ho.mul hq)
  rw [one_mul] at hf
  refine le_of_tendsto_of_tendsto hl hf ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 0.0009 by norm_num))] with h hh hh'
  change 0 < h at hh
  have hb := (cost_bound hx hp hv ht ht' hh hh').trans
    (add_le_add le_rfl (skin_bound hx hp hh hh'))
  simp only [Function.comp_apply,slope_def_field,sub_right_comm R h R,sub_self,zero_sub,
    div_neg]
  rw [← neg_div,neg_sub,div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

theorem lower_P (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : R ≤ t) :
    0.34 ≤ P r t - A₀ := by
  have hm : R ≤ min t (endPoint r) := le_min ht (interval hr hu).1.le
  have hs : min t (endPoint r) < 1 := by linarith [min_le_right t (endPoint r),(interval hr hu).2]
  have h := root_pos (R_pos.trans_le hm) hs
  have hr' : 0 < r := by linarith [B.rStar_bounds.1]
  have hl : P r R ≤ P r t := by
    unfold P length
    rw [min_eq_left (interval hr hu).1.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hr'.le h (sqrt_le_sqrt (by nlinarith [R_pos]))) 3)
      (by have := B.rho_pos; positivity)
  have he : P r R = 4*factorR r*r/3*(4*R) := by
    rw [← profile_eq hr hu le_rfl,profile,P₀,root_R,
      show R^3 = R/2 from by rw [pow_succ,R_sq];ring]
    have := R_pos
    field_simp
    rw [R_sq]; ring
  linarith only [hl,he,Flux.slope hr]

end Liu.Link.Transport

/-! ## UpperFlux — Upper flux in Section 8 from actual band areas and two-site angular costs -/
namespace Liu.Link.Transport
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module
variable {a b c d x y w : Space} {U : Set Space} {E : Finset (Space × Space)}

open Flux Layers LensArea
local instance : IsProbabilityMeasure angular := angular_prob
variable {V : Finset Space} {t s r k : ℝ}
open Meridian Oler.Local Oler.Power
variable {X : Finset Space} {p q u v : Space} {D : Set Space} {h j m l : ℝ}

theorem belt_integral (X : Finset Space) (p : Space) (V : Finset Space)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (t : ℝ) :
    angular.real (belt X p V R t)*0.34 ≤
      ∫ x in sky X p \ sublevel V R, P r (projection V x)-A₀ ∂angular := by
  let A := sky X p \ sublevel V R
  let S := belt X p V R t
  have hsub : S ⊆ A := fun _ h => ⟨h.1,fun h' => h.2.1.not_ge h'.2⟩
  have hi : IntegrableOn (fun x => P r (projection V x)-A₀) A angular :=
    (((continuous_density hr hu V).continuousOn.integrableOn_compact
      (sky_compact X p)).sub (integrableOn_const (C := A₀))).mono_set Set.sdiff_subset
  have hh : IntegrableOn (S.indicator (fun _ => (0.34:ℝ))) A angular :=
    (integrable_const _).indicator (belt_meas ..)
  have h := setIntegral_mono_on hh hi ((sky_meas ..).diff (sublevel_meas ..)) (by
    intro x hx
    have ht : R < projection V x := lt_of_not_ge fun h => hx.2 ⟨hx.1.1,h⟩
    have hl := lower_P hr hu ht.le
    rw [Set.indicator_apply]
    split
    · exact hl
    linarith only [hl])
  rw [setIntegral_indicator (belt_meas ..),Set.inter_eq_self_of_subset_right hsub,
    setIntegral_const,smul_eq_mul] at h
  exact h

theorem high (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : High X p V r (perimeter V (π/4)) := by
  rw [high_eq (fun _ ha => (hv.2 _ ha).1),field,ite_eq_left (interval hr hu).1.le,
    unit_raw,Flux.above]
  have hb := unit_bounds hr hu
  have hp' : 0 < unitValue r := by linarith [hb.1]
  let t := R + unitValue r/0.34
  have ht : R < t := lt_add_of_pos_right _ (div_pos hp' (by norm_num))
  have ht' : t < 0.775 := by
    unfold t;rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 0.34)]
    linarith [hb.2,rRange.2]
  apply le_trans (mul_le_mul_of_nonneg_left (limit_bound hx hp hv ht ht') hp'.le)
  have he : unitValue r * (4*π*angular.real (belt X p V R t)/(t-R)) =
      4*π*(angular.real (belt X p V R t)*0.34) := by
    rw [show t-R = unitValue r/0.34 by unfold t;ring]
    field_simp
  rw [mul_add,he]
  linarith only [paid hx hp hr hu,mul_le_mul_of_nonneg_left (belt_integral X p V hr hu t)
    (show 0 ≤ 4*π by positivity)]

theorem upper_at_R : UpperAtR := by
  intro X hx hn _ r hr i _ _
  have hl := (B.threshold_above_star (by omega) hr).le
  have hu := (B.radius_four hn hr).le
  exact ⟨fun _ _ hv => high hx (site_mem i) hv.dirs hl hu,
    fun _ _ _ => high hx (site_mem i) (true_directions hx (site_mem i)) hl hu⟩

theorem critical : CriticalFlux := upper_at_R.critical

end Liu.Link.Transport

namespace Liu.Link
open Oler MeasureTheory Layers

/-- Reduction from the two upstream estimates to second variation of a finite cap union. -/
theorem Results.variation (H : Results) (hc : ConnectedVariation) (hb : Bending)
    {X : Finset Space} (hx : UnitSet X) (hne : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    B.chain X.card r ≤ volume.real (parallel X r) ∨
      (X.card:ℝ)/Real.sqrt 2 < volume.real (parallel X r) :=
  H.single_level hc.isoperimetry hb Transport.upper_at_R hx hne hr

end Liu.Link
