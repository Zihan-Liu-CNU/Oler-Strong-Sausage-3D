module

public import Packing.Isoperimetry

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace

/-! ## Azimuth — Short-edge sectors and the real integral in (8.3) -/
namespace Liu.Link.Flux
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

def A₀ := 1 + 12*b
def D₀ := 2*π/3
def h (l : ℝ) := √(R^2-l^2/4)
def g (l : ℝ) := B.rho*π/12*l*(2-l^2) - A₀*(1-R*l) + 2*b*kiss l
def integrand (v y : ℝ) := y * (1-y/v)
def J (r l : ℝ) := 2*(B.rho*π)*l * ∫ y in r..max r (h l), integrand (h l) y
def unitValue (r : ℝ) := factorR r * delta r - A₀*(1-R) + 2*b

variable {l r : ℝ}

theorem bRange : 0.03594 < b ∧ b < 0.035942 := B.b_bounds
theorem rRange : 0.7071065 < R ∧ R < 0.707107 := by
  unfold R
  constructor <;> linarith [rho_bounds.1,rho_bounds.2]

theorem unit_height : h 1 = 1/2 := by
  rw [h,R_sq]
  exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

theorem height (hl : 1 ≤ l) (hu : l ≤ 1.10) : 0 < h l ∧ h l ≤ 1/2 := by
  rw [← unit_height]
  unfold h
  exact ⟨sqrt_pos.mpr (by nlinarith [R_sq]),sqrt_le_sqrt (by nlinarith)⟩

theorem integral_half (r : ℝ) :
    (∫ y in r..1/2, integrand (1/2) y) = 1/24 - r^2/2 + 2*r^3/3 := by
  have he : integrand (1/2) = fun y => y-2*y^2 := by funext y; unfold integrand; ring
  rw [he,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => 2*x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_pow,integral_id]
  norm_num
  ring

theorem unit_loss (hr : r ≤ 1/2) : J r 1 = 2*(B.rho*π)*(1/24 - r^2/2 + 2*r^3/3) := by
  rw [J,unit_height,max_eq_right hr,integral_half,mul_one]

theorem unit_identity (hr : r ≤ 1/2) : g 1 - J r 1 = unitValue r := by
  rw [unit_loss hr,g,unitValue,factorR,delta,show kiss 1 = 1 by norm_num [kiss]]
  ring

theorem continuous_y (v : ℝ) : Continuous (integrand v) := by unfold integrand; fun_prop

theorem integral_order {a c d : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) (hd : a ≤ d) (hu : d ≤ 1/2) :
    (∫ y in a..d, integrand (1/2) y) ≤ ∫ y in c..1/2, integrand (1/2) y := by
  refine intervalIntegral.integral_mono_interval ha hd hu ?_
    ((continuous_y _).intervalIntegrable ..)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact mul_nonneg (hc.trans hy.1.le) (by linarith [hy.2])

theorem loss_small (hr : B.rStar ≤ r) (hu : r ≤ 1/2) : J r 1 < 0.004 := by
  have h₁ := integral_order (by norm_num : (0:ℝ) ≤ 0.474)
    (show 0.474 ≤ r by linarith [B.rStar_bounds.1]) hu le_rfl
  rw [integral_half,integral_half] at h₁
  rw [unit_loss hu]
  have hp := B.rho_pos
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hp pi_pos).le,B.density_bounds.2]

theorem loss_order (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hl : 1 ≤ l) (hu : l ≤ 1.10) :
    J r l ≤ l*J r 1 := by
  obtain ⟨hv,hv'⟩ := height hl hu
  have he : (∫ y in r..max r (h l), integrand (h l) y) ≤
      ∫ y in r..1/2, integrand (1/2) y := by
    refine le_trans ?_ (integral_order hr le_rfl (le_max_left r (h l)) (max_le hr' hv'))
    refine intervalIntegral.integral_mono_on (le_max_left _ _)
      ((continuous_y _).intervalIntegrable ..) ((continuous_y _).intervalIntegrable ..) ?_
    intro y hy
    have hy' := hr.trans hy.1
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_left hy' hv hv') _) hy'
  unfold J
  rw [unit_height,max_eq_right hr',mul_one]
  conv_rhs => rw [← mul_assoc,mul_comm l]
  exact mul_le_mul_of_nonneg_left he
    (mul_nonneg (show 0 ≤ 2*(B.rho*π) by have := B.rho_pos; positivity) (show 0 ≤ l by linarith))

theorem score_order (hl : 1 ≤ l) (hu : l ≤ 1.10) : g 1 + 0.10*(l-1) ≤ g l := by
  have he : kiss l = (1.26-l)/0.26 := by
    rw [kiss,max_eq_right (by linarith)]
    norm_num
  have hf : g l - g 1 = (l-1)*(B.rho*π/12*(1-l-l^2)+A₀*R-2*b/0.26) := by
    rw [g,g,he,show kiss 1=1 by norm_num [kiss]]
    ring
  have ha : 1.43128 ≤ A₀ := by unfold A₀; linarith [bRange.1]
  have hm := mul_le_mul ha rRange.1.le (by norm_num) (by linarith)
  have hn := mul_le_mul_of_nonneg_left (show -1.31 ≤ 1-l-l^2 by nlinarith)
    (mul_pos B.rho_pos pi_pos).le
  have h₀ : 0.10 ≤ B.rho*π/12*(1-l-l^2)+A₀*R-2*b/0.26 := by
    have hmu := B.density_bounds.2
    have hbu := bRange.2
    rw [show 2*b/0.26 = 100*b/13 by ring]
    linarith [hmu,hbu]
  linarith only [hf,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hl)]

/-- Equation (8.3) with equality for unit edges and a reserve for other lengths. -/
theorem short_edge (hr : B.rStar ≤ r) (hr' : r ≤ 1/2) (hl : 1 ≤ l) (hu : l ≤ 1.10) :
    unitValue r + 0.096*(l-1) ≤ g l - J r l := by
  have h₁ := loss_order (by linarith [B.rStar_bounds.1] : 0 ≤ r) hr' hl hu
  have h₂ := mul_le_mul_of_nonneg_left (loss_small hr hr').le (sub_nonneg.mpr hl)
  linarith only [h₁,h₂,unit_identity hr',score_order hl hu]

end Liu.Link.Flux

/-! ## Tangent — Derivation of (8.1) and (8.2) from the flux function -/
namespace Liu.Link.Flux
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

def endPoint (r : ℝ) := √(1-2*r^2)
def raw (r t : ℝ) := factorR r * (t-4*r*t/(3*√(1-t^2))) -
    (A₀-factorR r)*(1-t) + 2*b
def field (r t : ℝ) := if t ≤ endPoint r then raw r t
    else raw r (endPoint r) + (A₀-D₀)*(t-endPoint r)

variable {r t : ℝ}

theorem interval (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    R < endPoint r ∧ endPoint r < 0.7416 := by
  have h₀ := B.rStar_bounds.1
  have he := sq_sqrt (show 0 ≤ 1-2*r^2 by nlinarith)
  unfold endPoint
  constructor <;> nlinarith [R_sq,sqrt_nonneg (1-2*r^2)]

theorem monotone {u v c : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (ht : v ≤ 1/2)
    (_hc : 0 ≤ c) (hh : c ≤ 4/3) :
    factorR u*(1-c*u) ≤ factorR v*(1-c*v) := by
  have hh' : v^2+u*v+u^2 ≤ 3/4*(u+v) := by nlinarith [sq_nonneg (u-v)]
  have hl : 0 ≤ u+v-c*(v^2+u*v+u^2) := by
    linarith [mul_le_mul hh hh' (by nlinarith) (by norm_num)]
  unfold factorR
  rw [mul_assoc (B.rho*π),mul_assoc (B.rho*π)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos B.rho_pos pi_pos).le
  linarith only [mul_nonneg (sub_nonneg.mpr hv) hl]

theorem critical : factorR B.rStar = 1 := B.critical_scale

theorem positive (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 < field r 0.521 := by
  have ht : 0.521 ≤ endPoint r := by linarith [(interval hr hu).1,rRange.1]
  let c : ℝ := 4*0.521/(3*√(1-0.521^2))
  have hs : (0.8535:ℝ) ≤ √(1-0.521^2) := le_sqrt_of_sq_le (by norm_num)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : c ≤ 0.814 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he := monotone (by linarith [B.rStar_bounds.1]) hr (by linarith) hc (by linarith)
  rw [critical,one_mul] at he
  have h₀ : c*B.rStar ≤ 0.814*0.474425 :=
    mul_le_mul hh B.rStar_bounds.2.le (by linarith [B.rStar_bounds.1]) (by norm_num)
  rw [field,ite_eq_left ht,raw,show 4*r*0.521/(3*√(1-0.521^2)) = c*r by unfold c; ring,A₀]
  linarith only [he,h₀,bRange.1,bRange.2]

theorem unit_bounds (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    0.0200 < unitValue r ∧ unitValue r < 0.023 := by
  have h₁ := monotone (by linarith [B.rStar_bounds.1]) hr (by linarith)
    (by norm_num : (0:ℝ) ≤ 4/3) le_rfl
  have h₂ := monotone (by linarith [B.rStar_bounds.1]) hu (by norm_num)
    (by norm_num : (0:ℝ) ≤ 4/3) le_rfl
  rw [critical] at h₁
  have h₃ : factorR 0.496 ≤ 4.443*0.496^2 := by unfold factorR; linarith [B.density_bounds.2]
  have ha : 1.43128 ≤ A₀ := by unfold A₀; linarith [bRange.1]
  have hb : A₀ ≤ 1.431304 := by unfold A₀; linarith [bRange.2]
  have hl := mul_le_mul ha (show 0.292893 ≤ 1-R by linarith [rRange.2]) (by norm_num) (by linarith)
  have hh := mul_le_mul hb (show 1-R ≤ 0.2928935 by linarith [rRange.1])
    (by linarith [rRange.2]) (by norm_num)
  unfold unitValue delta
  constructor <;> linarith only [h₁,h₂,h₃,hl,hh,bRange.1,bRange.2,B.rStar_bounds.2]

theorem root_R : √(1-R^2) = R := by
  rw [show 1-R^2 = R^2 by linarith [R_sq],sqrt_sq (by linarith [rRange.1])]

theorem unit_raw (r : ℝ) : raw r R = unitValue r := by
  have h : R ≠ 0 := by linarith [rRange.1]
  rw [raw,root_R,show 4*r*R/(3*R) = 4*r/3 by field_simp,unitValue,delta]
  ring

theorem slope (hr : B.rStar ≤ r) : A₀ - 4*factorR r*r/3*(4*R) < -0.34 := by
  have hr' : 0.4744 < r := by linarith [B.rStar_bounds.1]
  have h₁ : 1 ≤ factorR r := by
    rw [← critical]
    unfold factorR
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [B.rStar_bounds.1]) hr 2)
      (mul_pos B.rho_pos pi_pos).le
  have h₂ := mul_le_mul h₁ hr'.le (by norm_num) (by linarith)
  have h₃ := mul_le_mul h₂ rRange.1.le (by norm_num) (by linarith)
  unfold A₀
  linarith only [h₃,bRange.2]

theorem tangent (hr : B.rStar ≤ r) (hl : R ≤ t) (hu : t < 1) :
    raw r t ≤ unitValue r - 0.34*(t-R) := by
  let v := √(1-t^2)
  have hp : 0 < v := sqrt_pos.mpr (by nlinarith [rRange.1])
  have he : v^2 = 1-t^2 := sq_sqrt (by nlinarith [rRange.1])
  have hm : v ≤ 2*R-t := by
    apply le_of_sq_le_sq _ (by linarith [rRange.1])
    nlinarith [R_sq,sq_nonneg (t-R)]
  have h₀ : 4*R*v ≤ 2 := by nlinarith [rRange.1,R_sq]
  have ht : 1+4*R*(t-R) ≤ t/v := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hl),hm]
  have hf : 0 ≤ 4*factorR r*r/3 := by
    have h : 0 < r := by linarith [B.rStar_bounds.1]
    have := B.rho_pos
    unfold factorR
    positivity
  rw [raw,show 4*r*t/(3*√(1-t^2)) = 4*r/3*(t/v) by unfold v; ring,unitValue,delta]
  linarith only [mul_le_mul_of_nonneg_left ht hf,
    mul_le_mul_of_nonneg_right (slope hr).le (sub_nonneg.mpr hl)]

theorem ext_slope : A₀-D₀ < -0.66 := by
  unfold A₀ D₀
  linarith [pi_gt_d6,bRange.2]

theorem linear_upper (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hl : R ≤ t) (ht : t < 1) :
    field r t ≤ unitValue r - 0.34*(t-R) := by
  unfold field
  split
  · exact tangent hr hl ht
  next hn =>
    obtain ⟨h₁,h₂⟩ := interval hr hu
    linarith only [tangent hr h₁.le (by linarith),
      mul_le_mul_of_nonneg_right (show A₀-D₀ ≤ -0.34 by linarith [ext_slope])
        (sub_nonneg.mpr (le_of_not_ge hn))]

theorem end_negative (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : field r 0.76 < 0 := by
  obtain ⟨h₁,h₂⟩ := interval hr hu
  rw [field,ite_eq_right (by linarith)]
  linarith only [tangent hr h₁.le (by linarith),h₂,rRange.2,(unit_bounds hr hu).2,
    mul_le_mul_of_nonneg_right ext_slope.le (show 0 ≤ 0.76-endPoint r by linarith)]

theorem ratio (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hl : R ≤ t) (ht : t < 1) :
    max 0 (field r t) / √(1-t^2) ≤ field r R / √(1-R^2) := by
  obtain ⟨hf,hg⟩ := unit_bounds hr hu
  have hp : 0 < R := by linarith [rRange.1]
  have hs : R-(t-R)*3 ≤ √(1-t^2) := by
    by_cases h : 0 ≤ R-(t-R)*3
    · apply le_sqrt_of_sq_le
      nlinarith [R_sq,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ R-3*(t-R) by linarith)]
    exact (le_of_not_ge h).trans (sqrt_nonneg _)
  have he : field r R = unitValue r := by rw [field,ite_eq_left (interval hr hu).1.le,unit_raw]
  rw [he,root_R,div_le_div_iff₀ (sqrt_pos.mpr (by nlinarith)) hp, max_mul_of_nonneg _ _ hp.le]
  apply max_le
  · rw [zero_mul]; exact mul_nonneg (by linarith) (sqrt_nonneg _)
  have ht' : 3*unitValue r ≤ 0.34*R := by linarith [rRange.1]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ unitValue r by linarith),
    mul_le_mul_of_nonneg_right (linear_upper hr hu hl ht) hp.le,
    mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hl)]

end Liu.Link.Flux

/-! ## Rays — Radial lower bounds in exposed cones and power diagram volume -/
namespace Liu.Link.Flux
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

open Power Rays
variable {X : Finset Space} {p q u v : Space} {t r d : ℝ}

/-- Truncated length including the endpoint t = 1. -/
def length (r t : ℝ) := r / √(1-(min t (endPoint r))^2)
def P (r t : ℝ) := 4*π*B.rho/3*(length r t)^3

theorem end_sq (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    endPoint r ^ 2 = 1-2*r^2 :=
  sq_sqrt (by nlinarith [B.rStar_bounds.1])

theorem length_bounds (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t) :
    0 < length r t ∧ length r t ≤ R := by
  let a := min t (endPoint r)
  obtain ⟨hl,hv⟩ := interval hr hu
  have h₁ : 0 ≤ a := le_min ht (Rpos.le.trans hl.le)
  have h₂ : a ≤ endPoint r := min_le_right _ _
  have h₃ := sqrt_pos.mpr (show 0 < 1-a^2 by nlinarith)
  have h₄ : 0 < r := by linarith [B.rStar_bounds.1]
  refine ⟨div_pos h₄ h₃,(div_le_iff₀ h₃).mpr ?_⟩
  apply le_of_sq_le_sq _ (mul_pos Rpos h₃).le
  rw [mul_pow,R_sq,sq_sqrt (by nlinarith)]
  nlinarith [end_sq hr hu]

theorem saturated (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : endPoint r ≤ t) :
    length r t = R := by
  have hp : 0 < r := by linarith [B.rStar_bounds.1]
  rw [length,min_eq_right ht,end_sq hr hu,sub_sub_cancel,
    sqrt_mul (by norm_num),sqrt_sq hp.le,R_eq]
  field_simp

theorem radial_lemma (hp : p ∈ X) (hv : ‖v‖ = 1) (hn : ‖u‖ = 1)
    (hseg : p + (0.55:ℝ) • v ∈ Tube.hull X)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t) (hdot : t ≤ ⟪u,v⟫)
    (hd : 0 ≤ d) (hmax : d ≤ length r t) : p + d • u ∈ parallel X r := by
  let a := min t (endPoint r)
  have h₁ : 0 ≤ a := le_min ht (Rpos.le.trans (interval hr hu).1.le)
  have h₂ : a ≤ 0.7416 := (min_le_right _ _).trans (interval hr hu).2.le
  have hl := hmax.trans (length_bounds hr hu ht).2
  have hc : d*a ≤ 0.55 := by
    linarith only [mul_le_mul (hl.trans rRange.2.le) h₂ h₁ (by norm_num)]
  have hx : p + (d*a) • v ∈ Tube.hull X := by
    have hh := (convex_convexHull ℝ (X:Set Space)).add_smul_mem
      (subset_convexHull ℝ _ hp) hseg (show d*a/0.55 ∈ Set.Icc (0:ℝ) 1 from
        ⟨div_nonneg (mul_nonneg hd h₁) (by norm_num),(div_le_one (by norm_num)).mpr hc⟩)
    rwa [smul_smul,div_mul_cancel₀ _ (by norm_num : (0.55:ℝ) ≠ 0)] at hh
  apply ball_in_parallel hx r
  have hr' : 0 < r := by linarith [B.rStar_bounds.1]
  have hh : 0 < 1-a^2 := by nlinarith
  have hh' := (le_div_iff₀ (sqrt_pos.mpr hh)).mp hmax
  have hh'' := pow_le_pow_left₀ (show 0 ≤ d*√(1-a^2) by positivity) hh' 2
  rw [mul_pow,sq_sqrt hh.le] at hh''
  have he : a ≤ ⟪u,v⟫ := (min_le_left _ _).trans hdot
  rw [mem_closedBall,dist_eq_norm,add_sub_add_left_eq_sub]
  apply le_of_sq_le_sq _ hr'.le
  rw [norm_sub_sq_real,norm_smul,norm_smul,hn,hv,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hd,abs_of_nonneg (mul_nonneg hd h₁),real_inner_smul_left,real_inner_smul_right]
  linarith only [hh'',mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg d) h₁)]

theorem actual_ray (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q) :
    p + (0.55:ℝ) • direction (q-p) ∈ Tube.hull X := by
  have hv : 1 ≤ ‖q-p‖ := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact hx hq hp hne.symm
  have hh := (convex_convexHull ℝ (X:Set Space)).add_smul_mem
    (subset_convexHull ℝ _ hp) (y := q-p) (by simpa using subset_convexHull ℝ (X:Set Space) hq)
    (show 0.55/‖q-p‖ ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity,
      (div_le_one (by linarith)).mpr (by linarith)⟩)
  rwa [direction,smul_smul,← div_eq_mul_inv]

/-- Retained volume on measurable directions where T ≥ t. At t = 0 no extra rays are needed. -/
theorem retained_volume (hx : UnitSet X) (hp : p ∈ X) {S : Set Space} (hm : MeasurableSet S)
    (hs : S ⊆ sky X p) (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : 0 ≤ t)
    (hv : ∀ u ∈ S, t = 0 ∨ ∃ v : Space, ‖v‖ = 1 ∧
      p+(0.55:ℝ) • v ∈ Tube.hull X ∧ t ≤ ⟪u,v⟫) :
    P r t * angular.real S ≤ B.rho * volume.real
      (region X {p} ∩ parallel X r ∩ {x : Space | direction (x-p) ∈ S}) := by
  obtain ⟨h₁,h₂⟩ := length_bounds hr hu ht
  have hsub : Cells.sectorBall p S (length r t) ⊆
      region X {p} ∩ parallel X r ∩ {x : Space | direction (x-p) ∈ S} := by
    rintro x ⟨hd,hx'⟩
    refine ⟨⟨ray_reverse hx hp (ball_subset_ball h₂ hx') (hs hd),?_⟩,hd⟩
    have h₃ : ‖x-p‖ < length r t := by rwa [← dist_eq_norm,← mem_ball]
    rcases hv _ hd with hz|⟨v,he,hv',hdot⟩
    · have hl : length r t = r := by
        simp [length,hz,min_eq_left (Rpos.le.trans (interval hr hu).1.le)]
      exact ball_in_parallel (subset_convexHull ℝ _ hp) r (by rw [← hl]; exact ball_subset_closedBall hx')
    have hn : ‖direction (x-p)‖ = 1 := by simpa [unit,mem_sphere] using (hs hd).1
    have he' := radial_lemma hp he hn hv' hr hu ht hdot (norm_nonneg _) h₃.le
    rwa [radial_id,add_sub_cancel] at he'
  have h₃ := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset
    (Set.inter_subset_left.trans Set.inter_subset_left) (region_finite _ _))
  rw [Cells.sector_volume h₁ hm] at h₃
  unfold P
  linarith only [mul_le_mul_of_nonneg_left h₃ B.rho_pos.le]

end Liu.Link.Flux
