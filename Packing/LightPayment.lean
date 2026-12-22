module

public import Packing.Formula
public import Packing.PolarArea
public import Mathlib.Analysis.Convex.Measure
public import Packing.ExteriorComparison

/-! ## CapLevels — Equal closed caps about actual directions and their null boundaries -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Power Oler.Local Oler.Rays MeasureTheory Real Metric Finset

local instance : IsProbabilityMeasure angular := angular_prob
variable {p v : Space} {X V : Finset Space} {t : ℝ}

/-- Every small circle has zero normalized solid angle. -/
theorem circle_null (hv : ‖v‖ = 1) (ht : 0 ≤ t) (hu : t < 1) :
    ∀ᵐ u : Space ∂angular, ⟪u,v⟫ ≠ t := by
  let C := {x : Space | t*‖x‖ ≤ ⟪x,v⟫}
  have hc : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    change t*‖x‖ ≤ ⟪x,v⟫ at hx
    change t*‖y‖ ≤ ⟪y,v⟫ at hy
    change t*‖a • x + b • y‖ ≤ ⟪a • x + b • y,v⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  apply Measure.ae_smul_measure
  apply (ae_map_iff direction_meas.aemeasurable
    (show MeasurableSet {u : Space | ⟪u,v⟫ ≠ t} from
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet.compl)).mpr
  apply ae_restrict_of_ae
  rw [ae_iff]
  apply measure_mono_null _ (hc.addHaar_frontier volume)
  intro x hx
  have he : ⟪direction x,v⟫ = t := not_not.mp hx
  have h : ⟪x,v⟫ = t*‖x‖ := by
    by_cases hz : x = 0
    · simp [hz]
    rw [direction,real_inner_smul_left] at he
    rw [← he]
    field_simp [norm_ne_zero_iff.mpr hz]
  refine ⟨subset_closure (show x ∈ C from h.ge),?_⟩
  intro hx'
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx')
  let z := (ε/2) • v
  have hz : ‖z‖ = ε/2 := by simp [z,norm_smul,hv,abs_of_pos hε]
  have hn := norm_sub_norm_le x z
  rw [hz] at hn
  have hi : t*‖x-z‖ ≤ ⟪x-z,v⟫ := he' (by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hz]; linarith)
  rw [inner_sub_left,h,show ⟪z,v⟫ = ε/2 by
    rw [show z = (ε/2) • v from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]; ring] at hi
  nlinarith [mul_le_mul_of_nonneg_left hn ht]

def sublevel (V : Finset Space) (t : ℝ) := unit ∩ {u : Space | projection V u ≤ t}
def caps (V : Finset Space) (s : ℝ) := unit ∩ {u : Space | ∃ v ∈ V, cos s ≤ ⟪u,v⟫}
def capArea (V : Finset Space) (s : ℝ) := 4*π*angular.real (caps V s)

theorem sublevel_meas (V : Finset Space) (t : ℝ) : MeasurableSet (sublevel V t) :=
  unit_meas.inter (isClosed_le (projection_cont V) continuous_const).measurableSet

theorem complement_area (hv : ∀ v ∈ V, ‖v‖ = 1) (ht : 0 ≤ t) (hu : t < 1) :
    capArea V (arccos t) = 4*π*(1-angular.real (sublevel V t)) := by
  have hn : ∀ᵐ u : Space ∂angular, ∀ v ∈ V, ⟪u,v⟫ ≠ t :=
    (ae_ball_iff V.countable_toSet).mpr fun v h => circle_null (hv v h) ht hu
  have he : caps V (arccos t) =ᵐ[angular] unit \ sublevel V t := by
    filter_upwards [hn] with u h
    rw [caps,cos_arccos (by linarith) hu.le]
    constructor
    · rintro ⟨hu',v,hv',hv''⟩
      refine ⟨hu',fun h' => h v hv' ?_⟩
      exact le_antisymm ((le_sup' (fun w => ⟪u,w⟫)
        (show v ∈ insert (0:Space) V from mem_insert_of_mem hv')).trans h'.2) hv''
    rintro ⟨hu',h'⟩
    have hx : t < projection V u := lt_of_not_ge fun h => h' ⟨hu',h⟩
    rcases projection_max le_rfl (projection_nn V u) with he|⟨v,hv',hv''⟩
    · linarith
    exact ⟨hu',v,hv',hx.le.trans hv''⟩
  rw [capArea,measureReal_congr he,measureReal_sdiff (show sublevel V t ⊆ unit from Set.inter_subset_left)
    (sublevel_meas _ _),unit_mass]

theorem sublevel_sky (hx : UnitSet X) (hp : p ∈ X) (hv : neighbours X p ⊆ V) (ht : t ≤ R) :
    sublevel V t ⊆ sky X p := by
  rw [sky_eq]
  rintro u ⟨hu,h⟩
  refine ⟨hu,?_⟩
  intro q hq _
  have hm := hv (mem_image_of_mem (fun q => direction (q-p)) hq)
  have hd := hx (mem_erase.mp hq).2 hp (mem_erase.mp hq).1
  have hl : 1 ≤ ‖q-p‖ := by nlinarith [norm_nonneg (q-p)]
  exact ((le_sup' (fun w => ⟪u,w⟫)
    (show direction (q-p) ∈ insert (0:Space) V from mem_insert_of_mem hm)).trans h).trans
      (ht.trans (le_mul_of_one_le_right Rpos.le hl))

end Liu.Link.Flux
end
end

/-!
## LevelSplit — Decomposition of (7.3) into cap area and two fluxes

In the paper's 4π normalization the polar cone integral cancels the exterior angle share.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Power Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
local instance : IsProbabilityMeasure angular := angular_prob
variable {p : Space} {X V : Finset Space} {r c : ℝ}

def B₀ (r : ℝ) := A₀ - factorR r
def H (r t : ℝ) := factorR r * (t-4*r*t/(3*√(1-t^2)))
def above (X : Finset Space) (p : Space) (V : Finset Space) (r c : ℝ) :=
  4*π*(Loss.charge X r p +
    ∫ u in sky X p \ sublevel V c, P r (projection V u) - A₀ ∂angular)
def below (V : Finset Space) (r c : ℝ) :=
  4*π*(∫ u in sublevel V c \ zeros V, factorR r - P r (projection V u) ∂angular)

theorem B₀_bound (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0.33 < B₀ r := by
  have h : r^2 ≤ 0.496^2 := by nlinarith [B.rStar_bounds.1]
  have hh : factorR r ≤ 4.443*0.496^2 :=
    mul_le_mul B.density_bounds.2.le h (sq_nonneg _) (by norm_num)
  unfold B₀ A₀
  linarith [bRange.1]

theorem polar_payment (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (V : Finset Space) :
    (∫ u in zeros V, factorR r - P r (projection V u) ∂angular) =
      factorR r * delta r * angular.real (zeros V) := by
  have hm : MeasurableSet (zeros V) :=
    unit_meas.inter (isClosed_eq (projection_cont V) continuous_const).measurableSet
  have he : min 0 (endPoint r) = 0 := min_eq_left (Rpos.le.trans (interval hr hu).1.le)
  have h : factorR r - P r 0 = factorR r * delta r := by
    simp only [P,length,he,zero_pow (by decide : 2 ≠ 0),sub_zero,sqrt_one,div_one,delta,factorR]
    ring
  rw [setIntegral_congr_fun hm (g := fun _ => factorR r * delta r)
      (fun u hu => by rw [show projection V u = 0 from hu.2,h]),
    setIntegral_const,smul_eq_mul,mul_comm]

theorem level_split (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hc : 0 ≤ c) (hc' : c ≤ R) :
    4*π*Q X r p V =
      B₀ r * capArea V (arccos c) - 4*π*b*(12-kappa X p) +
      above X p V r c - below V r c := by
  have hs := sublevel_sky hx hp hv.1 hc'
  have hz : zeros V ⊆ sublevel V c := fun _ h => ⟨h.1,le_trans (le_of_eq h.2) hc⟩
  have hm : MeasurableSet (zeros V) :=
    unit_meas.inter (isClosed_eq (projection_cont V) continuous_const).measurableSet
  have hi : IntegrableOn (fun u => P r (projection V u)) (sky X p) angular :=
    (continuous_density hr hu V).continuousOn.integrableOn_compact (sky_compact ..)
  have hi' := hi.mono_set hs
  have hh : IntegrableOn (fun u => P r (projection V u) - A₀) (sky X p) angular :=
    hi.sub integrableOn_const
  have hl : IntegrableOn (fun u => factorR r - P r (projection V u)) (sublevel V c) angular :=
    (integrableOn_const (C := factorR r) (μ := angular) (s := sublevel V c)).sub hi'
  rw [above,below,setIntegral_sdiff (sublevel_meas V c) hh hs,
    setIntegral_sdiff hm hl hz,polar_payment hr hu,
    integral_sub hi' integrableOn_const,integral_sub integrableOn_const hi',
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    complement_area (fun v h => (hv.2 v h).1) hc (by linarith [rRange.2])]
  unfold Q angularScore B₀ A₀ B.excess factorR
  ring

end Liu.Link.Flux
end
end

/-! ## PerimeterPayment — Equation (8.5) and a sufficient local condition using component areas and two flux bounds -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector

def lambda (r c : ℝ) := (1-c-2*b/B₀ r)/√(1-c^2)
def angle₀ := arccos 0.521
def radiusₑ (r : ℝ) := angle₀ - arctan (lambda r 0.521)

structure BoundaryFlux (X : Finset Space) (p : Space) (V : Finset Space) (r c L : ℝ) : Prop where
  high : field r c / √(1-c^2)*L ≤ above X p V r c
  low : below V r c ≤ H r c / √(1-c^2)*L

variable {p : Space} {X V : Finset Space} {r c L : ℝ}

theorem lambda_nn (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 ≤ lambda r 0.521 := by
  have hh := B₀_bound hr hu
  apply div_nonneg _ (sqrt_nonneg _)
  rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < B₀ r)]
  linarith [bRange.2]

theorem formula_8_5 (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hc : 0 ≤ c) (hc' : c ≤ R)
    (hf : BoundaryFlux X p V r c L) :
    B₀ r * (capArea V (arccos c) - lambda r c * L) - 4*π*b*(12-kappa X p) ≤
      4*π*Q X r p V := by
  have he : field r c / √(1-c^2) - H r c / √(1-c^2) = -B₀ r * lambda r c := by
    have hb : 0 < B₀ r := by linarith [B₀_bound hr hu]
    have hs : 0 < √(1-c^2) := sqrt_pos.mpr (by nlinarith [rRange.2])
    rw [field,ite_eq_left (hc'.trans (interval hr hu).1.le),lambda,
      show raw r c = H r c - B₀ r*(1-c) + 2*b from rfl]
    field_simp
    ring
  rw [level_split hx hp hv hr hu hc hc']
  linarith only [hf.high,hf.low,congrArg (· * L) he]

theorem component_bound (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    {ι : Type} (I : Finset ι) (a : ι → ℝ) (perim : ℝ → ℝ) (E : Finset ℝ)
    (hf : BoundaryFlux X p V r 0.521 (perim angle₀))
    (hd : Caps.Variation (capArea V) perim (radiusₑ r) angle₀ I.card E)
    (hs : capArea V (radiusₑ r) = ∑ i ∈ I, a i) :
    B₀ r * (∑ i ∈ I, (2*π + √(1+(lambda r 0.521)^2)*(a i-2*π))) -
      4*π*b*(12-kappa X p) ≤ 4*π*Q X r p V := by
  have h := Caps.lemma81_sum I a hd (lambda_nn hr hu) hs
  exact (sub_le_sub (mul_le_mul_of_nonneg_left h (by linarith [B₀_bound hr hu] : 0 ≤ B₀ r)) (le_refl _)).trans
    (formula_8_5 hx hp hv hr hu (by norm_num) (by linarith [rRange.1]) hf)

/-- Apply (10.1) and (10.2) to the areas of closed caps. -/
theorem exterior_bounds (hv : ∀ v ∈ V, ‖v‖ = 1) {β C : ℝ} {E : Finset ℝ}
    {perim : ℝ → ℝ} (h : Caps.Exterior (fun s => 4*π-capArea V s) perim C β E) :
    let U := 4*π*angular.real (sublevel V R)
    let N := 4*π*angular.real (zeros V)
    (∀ t ∈ Set.Icc 0 R, 4*π*angular.real (sublevel V t) ≤
      C + (U-C)*t/R + (N-C)*(√(1-t^2)-t)) ∧ (U-C)-(N-C)/R ≤ perim (π/4) := by
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 R) :
      4*π - capArea V (arccos t) = 4*π*angular.real (sublevel V t) := by
    rw [complement_area hv ht.1 (by linarith [ht.2,rRange.2])]; ring
  have hR : arccos R = π/4 := by
    rw [show R = cos (π/4) from cos_pi_div_four.symm,arccos_cos (by positivity)
      (by linarith [pi_pos])]
  have hz : sublevel V 0 = zeros V := by
    ext u
    exact and_congr_right fun _ =>
      ⟨fun h => le_antisymm h (projection_nn _ _),fun h => le_of_eq h⟩
  have a := he R ⟨by linarith [rRange.1],le_rfl⟩
  have b := he 0 ⟨le_rfl,by linarith [rRange.1]⟩
  rw [hR] at a
  rw [arccos_zero,hz] at b
  have hh := Caps.lemma101 h
  simp only [a,b] at hh
  exact ⟨fun t ht => (he t ht).symm.le.trans (hh.1 t ht),hh.2⟩

end Liu.Link.Flux
end
end

/-! ## SingleCap — Section 11 with at most one weight per component -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {p : Space} {X V : Finset Space} {r d : ℝ}

def scaleₑ (r : ℝ) := √(1+(lambda r 0.521)^2)
def single (r : ℝ) := 2*π*(1-cos (radiusₑ r))

theorem trig (r : ℝ) :
    scaleₑ r * cos (radiusₑ r) = 0.521 + lambda r 0.521 * √(1-0.521^2) ∧
    scaleₑ r * sin (radiusₑ r) = √(1-0.521^2) - lambda r 0.521 * 0.521 := by
  unfold radiusₑ angle₀ scaleₑ
  rw [cos_sub,sin_sub,cos_arccos (by norm_num) (by norm_num),sin_arccos,cos_arctan,sin_arctan]
  have hs : 0 < √(1+(lambda r 0.521)^2) := by positivity
  constructor <;> field_simp

theorem single_identity (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    B₀ r * (2*π + scaleₑ r*(single r-2*π)) = 4*π*b := by
  have hb : 0 < B₀ r := by linarith [B₀_bound hr hu]
  have hs : 0 < √(1-(0.521:ℝ)^2) := by positivity
  have hh := (trig r).1
  rw [lambda,div_mul_cancel₀ _ hs.ne'] at hh
  field_simp at hh
  unfold single
  linarith only [congrArg (· * π) hh]

theorem single_gain {n : ℕ} (hn : 13 ≤ n) (hr : B.Threshold n r) :
    4*0.062 < B₀ r * scaleₑ r * sin (radiusₑ r) := by
  have hb : 0.402 < B₀ r := by
    have hh := (B.excess_bounds hn hr).2
    unfold B.excess at hh
    unfold B₀ A₀ factorR
    linarith [bRange.1]
  have hb' : 0 < B₀ r := by linarith
  have hs : 0.853 < √(1-(0.521:ℝ)^2) := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hv : 0 < √(1-(0.521:ℝ)^2) := by linarith
  rw [mul_assoc,(trig r).2,lambda]
  field_simp
  have hu : √(1-(0.521:ℝ)^2) ≤ 0.854 := by
    rw [sqrt_le_iff]; norm_num
  have he := sq_sqrt (show (0:ℝ) ≤ 1-0.521^2 by norm_num)
  linarith only [hb,bRange.1,hu,congrArg (fun z => B₀ r*z) he]

theorem single_bound (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    {ι : Type} (I : Finset ι) (a : ι → ℝ) (perim : ℝ → ℝ) (E : Finset ℝ)
    (hf : BoundaryFlux X p V r 0.521 (perim angle₀))
    (hd : Caps.Variation (capArea V) perim (radiusₑ r) angle₀ I.card E)
    (hs : capArea V (radiusₑ r) = ∑ i ∈ I, a i)
    (hm : 12-kappa X p ≤ I.card) :
    B₀ r * scaleₑ r * (∑ i ∈ I, (a i - single r)) ≤ 4*π*Q X r p V := by
  have hh := component_bound hx hp hv hr hu I a perim E hf hd hs
  have he (x : ℝ) : B₀ r * (2*π + scaleₑ r*(x-2*π)) =
      4*π*b + B₀ r * scaleₑ r * (x-single r) := by
    linarith only [single_identity hr hu]
  change B₀ r * (∑ i ∈ I, (2*π + scaleₑ r*(a i-2*π))) - _ ≤ _ at hh
  rw [Finset.mul_sum] at hh
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum _ _ (B₀ r * scaleₑ r)] at hh
  have hb : 0 < b := by linarith [bRange.1]
  linarith only [hh,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*π*b)]

theorem single_payment {I : Type} {J : Finset I} {a : I → ℝ}
    {n : ℕ} (hn : 13 ≤ n) (hr : B.Threshold n r) (hd : 0 < d)
    (hs : π*sin (radiusₑ r)/d ≤ ∑ i ∈ J, (a i-single r))
    (hq : B₀ r * scaleₑ r * (∑ i ∈ J, (a i-single r)) ≤ 4*π*Q X r p V) :
    0.062/d ≤ Q X r p V := by
  have hb : 0 < B₀ r := by
    linarith [B₀_bound (B.threshold_above_star (by omega) hr).le (B.radius_four (by omega) hr).le]
  have he : 0 < scaleₑ r := by unfold scaleₑ; positivity
  have hh := (mul_le_mul_of_nonneg_left hs (mul_pos hb he).le).trans hq
  rw [← mul_div_assoc,div_le_iff₀ hd] at hh
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*π)
  linarith only [hh,mul_lt_mul_of_pos_left (single_gain hn hr) pi_pos]

end Liu.Link.Flux
end
end

/-!
## ExactCap — Exact cap area by slicing

Each section contains the corresponding open disk, giving the reverse bound to the upstream
estimate.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Rays MeasureTheory Real Metric Set Edge Slicing

variable {v : Space} {c l x z : ℝ}

private theorem slice_lower (hl : 0 < l) (_hc : 0 ≤ c) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hb : x^2 + z ≤ 1) (ha : c^2*(x^2+z) ≤ x^2) :
    π*z ≤ area (wedge (loc (l,0)) c) x := by
  have hs : ball (0:Plane) (√z) ⊆ slice (wedge (loc (l,0)) c) x := by
    intro y hy
    rw [mem_ball,dist_zero_right,lt_sqrt (norm_nonneg y)] at hy
    have h : ‖loc (x,y)‖^2 < x^2+z := by rw [loc_norm]; linarith
    refine ⟨mem_ball.mpr ?_,?_⟩
    · rw [dist_zero_right]; nlinarith [norm_nonneg (loc (x,y))]
    change c*‖loc (x,y)‖*‖loc (l,0)‖ ≤ ⟪loc (x,y),loc (l,0)⟫
    rw [axis_norm hl.le,Rays.axis_inner]
    apply mul_le_mul_of_nonneg_right _ hl.le
    apply le_of_sq_le_sq _ hx
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h.le (sq_nonneg _)).trans ha
  have hf : volume (slice (wedge (loc (l,0)) c) x) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ (show volume (ball (0:Plane) 1) ≠ ⊤ from measure_ball_lt_top.ne)
    intro y hy
    rw [mem_ball,dist_zero_right]
    nlinarith [(in_slice hl hy).1,sq_nonneg x]
  have h := measureReal_mono hs hf
  rwa [disk,max_eq_left hz] at h

theorem cone_volume (hv : 0 < ‖v‖) (hc : 0 ≤ c) (hu : c ≤ 1) :
    volume.real (wedge v c) = 2*π*(1-c)/3 := by
  refine le_antisymm (wedge_bound hv hc hu) ?_
  let S := wedge (loc (‖v‖,0)) c
  obtain ⟨hi,he⟩ := Slicing.integrate (wedge_meas (loc (‖v‖,0)) c) (wedge_finite _ _)
  have h₁ : π*(1-c^2)*c/3 ≤ ∫ x in (0:ℝ)..c, area S x := by
    rcases hc.eq_or_lt with h|h
    · simp [← h]
    have hcomp (x : ℝ) (hx : x ∈ Icc 0 c) :
        π*((1-c^2)/c^2)*x^2 ≤ area S x := by
      have hn : 0 ≤ 1-c^2 := by nlinarith
      rw [mul_assoc]
      apply slice_lower hv hc hx.1 (by positivity)
      · field_simp
        nlinarith [hx.1,hx.2]
      field_simp
      nlinarith
    have hh := intervalIntegral.integral_mono_on hc
      ((show Continuous (fun x : ℝ => π*((1-c^2)/c^2)*x^2) by fun_prop).intervalIntegrable _ _)
      hi.intervalIntegrable hcomp
    rw [intervalIntegral.integral_const_mul,integral_pow] at hh
    refine le_trans (le_of_eq ?_) hh
    norm_num
    field_simp
  have h₂ : ∫ x in c..(1:ℝ), π*(1-x^2) ≤ ∫ x in c..(1:ℝ), area S x := by
    apply intervalIntegral.integral_mono_on hu
      ((show Continuous (fun x : ℝ => π*(1-x^2)) by fun_prop).intervalIntegrable _ _)
      hi.intervalIntegrable
    intro x hx
    apply slice_lower hv hc (hc.trans hx.1)
    · nlinarith [hx.1,hx.2]
    · linarith
    rw [add_sub_cancel]
    nlinarith [hx.1]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul] at h₂
  rw [align v c,← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (outside hv hc),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := 0) (b := c)) hi.intervalIntegrable]
  norm_num at h₂
  unfold S at h₁ h₂
  linarith only [h₁,h₂]

theorem cap_measure (hv : ‖v‖ = 1) (hc : 0 ≤ c) (hu : c ≤ 1) :
    angular.real (unit ∩ {u : Space | c ≤ ⟪u,v⟫}) = (1-c)/2 := by
  let U := unit ∩ {u : Space | c ≤ ⟪u,v⟫}
  have hm : MeasurableSet U := unit_meas.inter
    (isClosed_le (continuous_const (y := c)) (continuous_id.inner (continuous_const (y := v)))).measurableSet
  have he : direction ⁻¹' U ∩ ball (0:Space) 1 =ᵐ[volume] wedge v c := by
    have hz : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with x hx
    change (direction x ∈ unit ∧ c ≤ ⟪direction x,v⟫) ∧ x ∈ ball (0:Space) 1 ↔ _
    rw [and_iff_right (unit_mem hx),and_comm]
    apply and_congr_right
    intro _
    change c ≤ ⟪direction x,v⟫ ↔ c*‖x‖*‖v‖ ≤ ⟪x,v⟫
    rw [direction,real_inner_smul_left,le_inv_mul_iff₀ (norm_pos_iff.mpr hx),hv,mul_one,mul_comm]
  rw [angular_real hm,measureReal_congr he,cone_volume (by rw [hv]; norm_num) hc hu]
  field_simp
  ring

end Liu.Link.Flux
end
end

/-! ## Components — Componentwise compensation for spherical subsets -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r s : ℝ}

def ContainsCap (S : Set Space) (s : ℝ) :=
  ∃ v : Space, ‖v‖ = 1 ∧ unit ∩ {u : Space | cos s ≤ ⟪u,v⟫} ⊆ S

theorem ContainsCap.lower {S : Set Space} (h : ContainsCap S s) (hs : 0 ≤ cos s) :
    2*π*(1-cos s) ≤ 4*π*angular.real S := by
  obtain ⟨v,hv,h⟩ := h
  have hh := measureReal_mono (μ := angular) h
  rw [cap_measure hv hs (cos_le_one _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le]

theorem rad_range (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    -(π/2) ≤ radiusₑ r ∧ radiusₑ r ≤ π/3 := by
  have ht : angle₀ ≤ π/3 := by
    have h := arccos_le_arccos (show cos (π/3) ≤ 0.521 by rw [cos_pi_div_three]; norm_num)
    rwa [arccos_cos (by positivity) (by linarith [pi_pos])] at h
  have hn : 0 ≤ angle₀ := arccos_nonneg _
  unfold radiusₑ
  constructor
  · linarith [arctan_lt_pi_div_two (lambda r 0.521)]
  linarith [arctan_nonneg.mpr (lambda_nn hr hu)]

theorem radius_cos (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 ≤ cos (radiusₑ r) := by
  obtain ⟨ha,hb⟩ := rad_range hr hu
  exact cos_nonneg_of_mem_Icc ⟨ha,by linarith [pi_pos]⟩

/-- The proof uses a cap in each piece, weight control by component count, variation and flux bounds. -/
structure Components (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) where
  n : ℕ
  S : Fin n → Set Space
  cover : caps V (radiusₑ r) = ⋃ i, S i
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)
  measurable : ∀ i, MeasurableSet (S i)
  base : ∀ i, ContainsCap (S i) (radiusₑ r)
  weights : 12-kappa X p ≤ n
  perim : ℝ → ℝ
  bad : Finset ℝ
  flux : BoundaryFlux X p V r 0.521 (perim angle₀)
  variation : Caps.Variation (capArea V) perim (radiusₑ r) angle₀ n bad

namespace Components

variable (D : Components X p V r)

def extra (i : Fin D.n) := 4*π*angular.real (D.S i) - single r

theorem extra_nn (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (i : Fin D.n) :
    0 ≤ D.extra i := sub_nonneg.mpr ((D.base i).lower (radius_cos hr hu))

theorem estimate (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) :
    B₀ r * scaleₑ r * (∑ i, D.extra i) ≤ 4*π*Q X r p V := by
  apply single_bound hx hp hv hr hu univ (fun i => 4*π*angular.real (D.S i))
    D.perim D.bad D.flux
  · simpa using D.variation
  · rw [capArea,D.cover,measureReal_iUnion_fintype D.disjoint D.measurable,Finset.mul_sum]
  simpa using D.weights

include D in
theorem nonnegative (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 ≤ Q X r p V := by
  have hb : 0 < B₀ r := by linarith [B₀_bound hr hu]
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*π)
  exact (mul_nonneg (mul_nonneg hb.le (sqrt_nonneg _))
    (sum_nonneg fun i _ => D.extra_nn hr hu i)).trans (D.estimate hx hp hv hr hu)

theorem enlarged (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (i : Fin D.n) (h : ContainsCap (D.S i) (radiusₑ r + s))
    (hs : 0 ≤ s) (hs' : s ≤ π/6) :
    B₀ r * scaleₑ r * sin (radiusₑ r) * sin s / 2 ≤ Q X r p V := by
  obtain ⟨ha,hb⟩ := rad_range hr hu
  have he := h.lower (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
  rw [cos_add] at he
  have h₁ : 2*π*sin (radiusₑ r)*sin s ≤ D.extra i := by
    unfold extra single
    linarith only [he,mul_le_mul_of_nonneg_left (cos_le_one s)
      (mul_nonneg pi_pos.le (radius_cos hr hu))]
  have h₂ := h₁.trans (single_le_sum (f := D.extra) (fun j _ => D.extra_nn hr hu j) (mem_univ i))
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by linarith [B₀_bound hr hu] : 0 ≤ B₀ r)
    (show 0 ≤ scaleₑ r from sqrt_nonneg _))).trans (D.estimate hx hp hv hr hu)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*π)
  linarith only [h₃]

end Components
end Liu.Link.Flux
end
end

/-! ## LightPayment — Three consequences for AngularPayment with single-weight components -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Topology
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector Filter
variable {X V : Finset Space} {p : Space} {r d z : ℝ}

theorem payment_of_bound (hv : Directions X p V) (h : z ≤ Q X r p V) :
    AngularPayment X r p z :=
  .inl fun _ hε => ⟨V,hv,h.trans (le_add_of_nonneg_right hε.le)⟩

theorem full_payment (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (h : caps V angle₀ = unit)
    (hf : BoundaryFlux X p V r 0.521 0) (hm : 12-kappa X p ≤ 2) (hz : z ≤ 0.008) :
    AngularPayment X r p z := by
  have hh := formula_8_5 hx hp hv hr hu (by norm_num) (by linarith [rRange.1]) hf
  have ha : capArea V (arccos 0.521) = 4*π := by
    rw [capArea,show arccos 0.521 = angle₀ from rfl,h,unit_mass,mul_one]
  rw [ha,mul_zero,sub_zero] at hh
  apply payment_of_bound hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*π)
  refine le_trans ?_ hh
  have hb := mul_le_mul_of_nonneg_left hm (by linarith [bRange.1] : 0 ≤ b)
  linarith only [mul_le_mul_of_nonneg_left (show z ≤ B₀ r - b*(12-kappa X p)
    by linarith [B₀_bound hr hu,bRange.2]) pi_pos.le]

theorem simple_payment (hx : UnitSet X) (hp : p ∈ X) (hv : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (D : Components X p V r) :
    AngularPayment X r p 0 :=
  payment_of_bound hv (D.nonnegative hx hp hv hr hu)

/-- Each strictly smaller disk may use its own finite set of directions. -/
def Enlargements (X : Finset Space) (p : Space) (r d : ℝ) : Prop :=
  ∀ s ∈ Set.Ioo 0 (arcsin (1/(2*d))), ∃ V, Directions X p V ∧
    ∃ D : Components X p V r, ∃ i, ContainsCap (D.S i) (radiusₑ r+s)

theorem enlarged_payment (hx : UnitSet X) (hp : p ∈ X) (hn : 4 ≤ X.card)
    (hr : B.Threshold X.card r) (hd : 1 ≤ d) (h : Enlargements X p r d) :
    AngularPayment X r p (min (B.p X.card) (0.062/d)) := by
  have hr' := (B.threshold_above_star (by omega) hr).le
  have hu := (B.radius_four hn hr).le
  have hp' : 0 < d := by linarith
  let t := arcsin (1/(2*d))
  have ht : 0 < t := arcsin_pos.mpr (by positivity)
  have hv : 1/(2*d) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht' : t ≤ π/6 := by
    have hh := arcsin_le_arcsin hv
    rwa [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hh
  by_cases hk : X.card ≤ 12
  · obtain ⟨V,hV,D,_⟩ := h (t/2) ⟨by linarith,by linarith⟩
    apply payment_of_bound hV
    rw [B.p_formula,ite_eq_left hk]
    exact (min_le_left _ _).trans (D.nonnegative hx hp hV hr' hu)
  let f := fun s => B₀ r * scaleₑ r * sin (radiusₑ r) * sin s / 2
  have hh : 0.062/d < f t := by
    have ht₁ : sin t = 1/(2*d) := sin_arcsin (by
      have : 0 < 1/(2*d) := by positivity
      linarith) (by linarith)
    unfold f
    rw [ht₁]
    field_simp
    linarith only [single_gain (by omega) hr]
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∀ᶠ s in 𝓝[<] t, 0.062/d < f s :=
    (hf.continuousWithinAt (x := t) (s := Set.Iio t)).eventually_const_lt hh
  obtain ⟨s,hs,hs'⟩ := (he.and (show ∀ᶠ s in 𝓝[<] t, s ∈ Set.Ioo 0 t from
    Ioo_mem_nhdsLT ht)).exists
  obtain ⟨V,hV,D,i,hi⟩ := h s hs'
  exact payment_of_bound hV ((min_le_right _ _).trans (hs.le.trans
    (D.enlarged hx hp hV hr' hu i hi hs'.1.le (hs'.2.le.trans ht'))))

end Liu.Link.Flux
end
end
