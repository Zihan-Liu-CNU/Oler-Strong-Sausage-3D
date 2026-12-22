module

public import Packing.SausageCases

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Topology

/-! ## LayerMoments — Kernel and three moments for the layer integral in Section 10 -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

def P₀ (r : ℝ) := factorR r*4*r/3
def profile (r t : ℝ) := P₀ r/√(1-t^2)^3
def rate (r t : ℝ) := 3*P₀ r*t/√(1-t^2)^5

theorem R_pos : 0 < R := by linarith [rRange.1]
theorem pos (ht : t ∈ Set.Icc 0 R) : 0 < 1-t^2 := by
  nlinarith [ht.1,ht.2,R_sq]

theorem profile_eq (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (ht : t ≤ R) :
    profile r t = P r t := by
  rw [P,length,min_eq_left (ht.trans (interval hr hu).1.le),div_pow,profile,P₀,factorR]
  ring

theorem rate_nn (hr : B.rStar ≤ r) (ht : 0 ≤ t) : 0 ≤ rate r t := by
  have h : 0 < r := by linarith [B.rStar_bounds.1]
  have := B.rho_pos
  unfold rate P₀ factorR
  positivity

theorem rate_cont (r : ℝ) : ContinuousOn (rate r) (Set.Icc 0 R) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht => pow_ne_zero _ (sqrt_pos.mpr (pos ht)).ne')

theorem root_deriv (ht : t ∈ Set.Icc 0 R) :
    HasDerivAt (fun x : ℝ => √(1-x^2)) (-(2*t)/(2*√(1-t^2))) t := by
  simpa using (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt (pos ht).ne'

theorem d_profile (r : ℝ) (ht : t ∈ Set.Icc 0 R) :
    HasDerivAt (profile r) (rate r t) t := by
  have h := sqrt_pos.mpr (pos ht)
  apply ((hasDerivAt_const t (P₀ r)).div ((root_deriv ht).pow 3) (pow_ne_zero _ h.ne')).congr_deriv
  unfold rate
  norm_num [Pi.div_apply]
  field_simp

theorem d_first (r : ℝ) (ht : t ∈ Set.Icc 0 R) :
    HasDerivAt (fun x => P₀ r*(x/√(1-x^2))^3) (t*rate r t) t := by
  have h := sqrt_pos.mpr (pos ht)
  apply ((((hasDerivAt_id' t).div (root_deriv ht) h.ne').pow 3).const_mul (P₀ r)).congr_deriv
  unfold rate
  norm_num [Pi.div_apply]
  field_simp
  linarith only [congrArg (fun w => w * (P₀ r*t^2)) (sq_sqrt (pos ht).le)]

theorem d_root (r : ℝ) (ht : t ∈ Set.Icc 0 R) :
    HasDerivAt (fun x => (3*P₀ r/2)/√(1-x^2)^2) (√(1-t^2)*rate r t) t := by
  have h := sqrt_pos.mpr (pos ht)
  apply ((hasDerivAt_const t (3*P₀ r/2)).div ((root_deriv ht).pow 2) (pow_ne_zero _ h.ne')).congr_deriv
  unfold rate
  norm_num [Pi.div_apply]
  field_simp

theorem eval {f g : ℝ → ℝ} (hx : x ∈ Set.Icc 0 R) (hg : ContinuousOn g (Set.Icc 0 R))
    (hd : ∀ {t}, t ∈ Set.Icc 0 R → HasDerivAt f (g t) t) :
    ∫ t in Set.Icc x R, g t = f R-f x := by
  have hi : Set.uIcc x R ⊆ Set.Icc 0 R := by
    rw [Set.uIcc_of_le hx.2]
    exact Set.Icc_subset_Icc hx.1 le_rfl
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd (hi hy))
    (hg.mono hi).intervalIntegrable

theorem moments (r : ℝ) :
    (∫ t in Set.Icc 0 R, rate r t) = P₀ r/R^3-P₀ r ∧
    (∫ t in Set.Icc 0 R, t*rate r t) = P₀ r ∧
    (∫ t in Set.Icc 0 R, √(1-t^2)*rate r t) = 3*P₀ r/2 := by
  have ht : (0:ℝ) ∈ Set.Icc 0 R := ⟨le_rfl,R_pos.le⟩
  refine ⟨?_,?_,?_⟩
  · rw [eval ht (rate_cont r) (d_profile r)]
    simp [profile,root_R]
  · rw [eval (g := fun t => t*rate r t) ht ((show ContinuousOn (fun t : ℝ => t) (Set.Icc 0 R) by fun_prop).mul (rate_cont r)) (d_first r)]
    simp [root_R,div_self R_pos.ne']
  rw [eval (g := fun t => √(1-t^2)*rate r t) ht ((show ContinuousOn (fun t : ℝ => √(1-t^2)) (Set.Icc 0 R)
    by fun_prop).mul (rate_cont r)) (d_root r)]
  simp only [R_sq]
  norm_num
  ring

end Liu.Link.Layers

/-! ## LayerCake — Layer integration of the projection function by Fubini -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

def kernel (V : Finset Space) (r : ℝ) (u : Space) (t : ℝ) :=
  if projection V u ≤ t then rate r t else 0

theorem kernel_integrable (V : Finset Space) (r : ℝ) :
    Integrable (Function.uncurry (kernel V r))
      ((angular.restrict (sublevel V R)).prod (volume.restrict (Set.Icc 0 R))) := by
  have hm : MeasurableSet {w : Space × ℝ | projection V w.1 ≤ w.2} :=
    (isClosed_le ((projection_cont V).comp continuous_fst) continuous_snd).measurableSet
  have hi : Integrable (rate r) (volume.restrict (Set.Icc 0 R)) :=
    (rate_cont r).integrableOn_compact isCompact_Icc
  exact ((hi.comp_snd (angular.restrict (sublevel V R))).indicator hm).congr (by
    filter_upwards with w
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,Function.uncurry,kernel])

theorem vertical (hr : B.rStar ≤ r) (hu : r ≤ 0.496) {u : Space} (hs : u ∈ sublevel V R) :
    (∫ t in Set.Icc 0 R, kernel V r u t) = P₀ r/R^3-P r (projection V u) := by
  have he : Set.Icc 0 R ∩ Set.Ici (projection V u) = Set.Icc (projection V u) R := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(projection_nn _ _).trans h.1,h.2⟩,h.1⟩⟩
  have hh : kernel V r u = (Set.Ici (projection V u)).indicator (rate r) := by
    ext t
    simp only [kernel,Set.indicator_apply,Set.mem_Ici]
  rw [hh,setIntegral_indicator measurableSet_Ici,he,
    eval ⟨projection_nn _ _,hs.2⟩ (rate_cont r) (d_profile r),
    profile_eq hr hu hs.2,profile,root_R]

theorem horizontal (V : Finset Space) (r : ℝ) (ht : t ∈ Set.Icc 0 R) :
    (∫ u in sublevel V R, kernel V r u t ∂angular) = rate r t * angular.real (sublevel V t) := by
  have hm : MeasurableSet {u | projection V u ≤ t} :=
    (isClosed_le (projection_cont V) continuous_const).measurableSet
  have he : sublevel V R ∩ {u | projection V u ≤ t} = sublevel V t := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,le_trans h.2 ht.2⟩,h.2⟩⟩
  have hh : (fun u => kernel V r u t) =
      {u | projection V u ≤ t}.indicator (fun _ => rate r t) := by
    ext
    simp only [kernel,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [hh,setIntegral_indicator hm,he,setIntegral_const,smul_eq_mul,mul_comm]

def uncovered (V : Finset Space) (t : ℝ) := 4*π*angular.real (sublevel V t)
def polar (V : Finset Space) := 4*π*angular.real (zeros V)
def layer (V : Finset Space) (r : ℝ) (t : ℝ) := rate r t * uncovered V t

theorem layer_integrable (V : Finset Space) (r : ℝ) :
    IntegrableOn (layer V r) (Set.Icc 0 R) := by
  apply IntegrableOn.congr_fun ((kernel_integrable V r).integral_prod_right.const_mul (4*π))
    _ measurableSet_Icc
  intro t ht
  change 4*π*(∫ u in sublevel V R, kernel V r u t ∂angular) = _
  rw [horizontal V r ht,layer,uncovered]
  ring

theorem layer_cake (V : Finset Space) (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    4*π*(∫ u in sublevel V R, P₀ r/R^3-P r (projection V u) ∂angular) =
      ∫ t in Set.Icc 0 R, layer V r t := by
  rw [setIntegral_congr_fun (sublevel_meas V R)
    (g := fun u => ∫ t in Set.Icc 0 R, kernel V r u t)
    (fun _ h => (vertical hr hu h).symm),
    integral_integral_swap (f := kernel V r) (kernel_integrable V r),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [horizontal V r ht,layer,uncovered]
  ring

end Liu.Link.Layers

/-! ## LayerScore — Equation (10.3) using only the upper flux at R -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

theorem below_eq (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    below V r R = (factorR r-P₀ r/R^3)*uncovered V R +
      (∫ t in Set.Icc 0 R, layer V r t) - factorR r*delta r*polar V := by
  have hz : zeros V ⊆ sublevel V R := fun _ h => ⟨h.1, le_trans (le_of_eq h.2) R_pos.le⟩
  have hm : MeasurableSet (zeros V) :=
    unit_meas.inter (isClosed_eq (projection_cont V) continuous_const).measurableSet
  have hi : IntegrableOn (fun u => P r (projection V u)) (sublevel V R) angular :=
    ((continuous_density hr hu V).continuousOn.integrableOn_compact
      (sky_compact X p)).mono_set (sublevel_sky hx hp D.1 le_rfl)
  have hl : IntegrableOn (fun u => factorR r - P r (projection V u)) (sublevel V R) angular :=
    (integrableOn_const (C := factorR r) (μ := angular) (s := sublevel V R)).sub hi
  rw [Flux.below,setIntegral_sdiff hm hl hz,polar_payment hr hu,← layer_cake V hr hu,
    integral_sub integrableOn_const hi,integral_sub integrableOn_const hi,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,uncovered,polar]
  ring

theorem complementary (D : Directions X p V) :
    capArea V (π/4) = 4*π-uncovered V R := by
  have he := complement_area (fun v h => (D.2 v h).1) R_pos.le (by linarith [rRange.2])
  rw [show arccos R = π/4 by rw [← ArcTube.quarter,arccos_cos (by positivity)
    (by linarith [pi_pos])]] at he
  rw [he,uncovered]
  ring

/-- The equality retains the actual upper flux and polar measure. -/
theorem exact_score (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    4*π*Q X r p V = 4*π*(b*kappa X p-B.excess r) + (P₀ r/R^3-A₀)*uncovered V R -
      (∫ t in Set.Icc 0 R, layer V r t) + above X p V r R + factorR r*delta r*polar V := by
  rw [level_split hx hp D hr hu R_pos.le le_rfl,below_eq hx hp D hr hu,
    show arccos R = π/4 by rw [← ArcTube.quarter,arccos_cos (by positivity)
      (by linarith [pi_pos])],complementary D]
  unfold B₀ A₀ B.excess factorR
  ring

def High (X : Finset Space) (p : Space) (V : Finset Space) (r L : ℝ) :=
  field r R/√(1-R^2)*L ≤ above X p V r R

def augmented (X : Finset Space) (p : Space) (V : Finset Space) (r z : ℝ) :=
  Q X r p V + z*uncovered V R/(4*π)

theorem formula_10_3 (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) {L : ℝ} (hf : High X p V r L) (z : ℝ) :
    4*π*(b*kappa X p-B.excess r)+(P₀ r/R^3-A₀+z)*uncovered V R -
      (∫ t in Set.Icc 0 R, layer V r t) + unitValue r/R*L + factorR r*delta r*polar V ≤
      4*π*augmented X p V r z := by
  rw [High,field,ite_eq_left (interval hr hu).1.le,unit_raw,root_R] at hf
  rw [augmented,mul_add,mul_div_cancel₀ _ (by positivity : 4*π ≠ 0),exact_score hx hp D hr hu]
  linarith only [hf]

end Liu.Link.Layers

/-! ## LayerCompare — Integrating the exterior area comparison with its polar area term -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Two

def major (C U N r : ℝ) :=
  C*(P₀ r/R^3-P₀ r) + ((U-C)/R-(N-C))*P₀ r + (N-C)*(3*P₀ r/2)

theorem compare (hr : B.rStar ≤ r) {C U N : ℝ}
    (h : ∀ t ∈ Set.Icc 0 R, uncovered V t ≤ C+(U-C)*t/R+(N-C)*(√(1-t^2)-t)) :
    (∫ t in Set.Icc 0 R, layer V r t) ≤ major C U N r := by
  let f := fun t => C*rate r t
  let g := fun t => ((U-C)/R-(N-C))*(t*rate r t)
  let l := fun t => (N-C)*(√(1-t^2)*rate r t)
  have hf : IntegrableOn f (Set.Icc 0 R) := (continuousOn_const.mul (rate_cont r)).integrableOn_compact isCompact_Icc
  have hg : IntegrableOn g (Set.Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.mul (rate_cont r))).integrableOn_compact isCompact_Icc
  have hl : IntegrableOn l (Set.Icc 0 R) :=
    (continuousOn_const.mul ((show ContinuousOn (fun t : ℝ => √(1-t^2)) (Set.Icc 0 R)
      by fun_prop).mul (rate_cont r))).integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ t in Set.Icc 0 R, f t + g t + l t := by
      apply setIntegral_mono_on (layer_integrable ..) ((hf.add hg).add hl) measurableSet_Icc
      intro t ht
      exact (mul_le_mul_of_nonneg_left (h t ht) (rate_nn hr ht.1)).trans_eq (by
        simp only [Pi.add_apply,f,g,l]; ring)
    _ = _ := by
      rw [integral_add (f := fun t => f t + g t) (hf.add hg) hl,integral_add hf hg]
      unfold f g l
      rw [integral_const_mul,integral_const_mul,integral_const_mul,
        (moments r).1,(moments r).2.1,(moments r).2.2]
      rfl

theorem collection (r k g U N z : ℝ) :
    let C := 4*π-2*π*g
    4*π*(b*k-B.excess r)+(P₀ r/R^3-A₀+z)*U - major C U N r +
      unitValue r/R*((U-C)-(N-C)/R) + factorR r*delta r*N =
    4*π*(Xcoef r*(4*π-U-g*(2*π*(1-R))) + Ycoef r*(N-C) +
      b*(g-(12-k)) + z*U/(4*π)) := by
  dsimp only
  have hi : R⁻¹ = 2*R := by
    apply mul_left_cancel₀ R_pos.ne'
    rw [mul_inv_cancel₀ R_pos.ne']
    linarith only [R_sq]
  have ht : (R^3)⁻¹ = 4*R := by
    rw [← inv_pow,hi]
    linarith only [congrArg (fun w => w*R) R_sq]
  have ha : B.excess r = factorR r-1 := rfl
  have hx : 4*π*Xcoef r = (A₀-factorR r-2*b)/R := by
    have := R_pos
    unfold Xcoef
    field_simp
  have hy : 4*π*Ycoef r = 2*A₀*(1-R)-4*b-factorR r*(1-2*r/3) :=
    mul_div_cancel₀ _ (by positivity)
  rw [ha,major,unitValue]
  conv_rhs =>
    rw [mul_add,mul_add,mul_add,← mul_assoc _ (Xcoef r),← mul_assoc _ (Ycoef r),hx,hy,
      mul_div_cancel₀ _ (by positivity : 4*π ≠ 0)]
  simp only [P₀,delta,A₀,div_eq_mul_inv,ht,hi]
  apply sub_eq_zero.mp
  ring_nf
  simp only [R_sq,show R^3 = R/2 by rw [pow_succ,R_sq]; ring]
  ring

end Liu.Link.Layers

/-! ## ExteriorScore — Equation (10.4) and the two-component case from exterior variation and upper flux -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Two

structure Comparison (X : Finset Space) (p : Space) (V : Finset Space) (r g : ℝ) where
  perim : ℝ → ℝ
  stop : ℝ
  bad : Finset ℝ
  geom : Caps.Exterior (fun s => 4*π-capArea V s) perim (4*π-2*π*g) stop bad
  high : High X p V r (perim (π/4))

theorem formula_10_4 (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) {g : ℝ} (d : Comparison X p V r g) (z : ℝ) :
    Xcoef r*(4*π-uncovered V R-g*(2*π*(1-R))) +
      Ycoef r*(polar V-(4*π-2*π*g)) + b*(g-(12-kappa X p)) + z*uncovered V R/(4*π) ≤
        augmented X p V r z := by
  obtain ⟨h₁,h₂⟩ := exterior_bounds (fun v hv => (D.2 v hv).1) d.geom
  have hm := compare (V := V) (C := 4*π-2*π*g) (U := uncovered V R) (N := polar V) hr h₁
  have hh := mul_le_mul_of_nonneg_left h₂
    (div_nonneg (by linarith [(unit_bounds hr hu).1] : 0 ≤ unitValue r) R_pos.le)
  apply le_of_mul_le_mul_left _ (show 0 < 4*π by positivity)
  rw [← collection]
  exact le_trans (add_le_add (add_le_add (sub_le_sub le_rfl hm) hh) le_rfl)
    (formula_10_3 hx hp D hr hu d.high z)

theorem two_flux (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (d : Comparison X p V r 2) :
    FluxBound X p V r := by
  rw [FluxBound,complementary D]
  have h := formula_10_4 hx hp D hr hu d 0
  rw [show 4*π-2*π*2 = 0 by ring,sub_zero,augmented,zero_mul,zero_div,add_zero,add_zero] at h
  rw [add_right_comm] at h
  exact h

theorem one_flux (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (d : Comparison X p V r 1) (z : ℝ) :
    Xcoef r*(4*π-uncovered V R-2*π*(1-R)) + Ycoef r*(polar V-2*π) +
      b*(1-(12-kappa X p)) + z*uncovered V R/(4*π) ≤ augmented X p V r z := by
  have h := formula_10_4 hx hp D hr hu d z
  rw [show 4*π-2*π*1 = 2*π by ring,one_mul] at h
  exact h

end Liu.Link.Layers
