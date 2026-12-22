module

public import Packing.ExteriorScore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace Topology

/-! ## Erosion — Endpoint comparison by ratios of half-angle sines in Section 10.1 -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

variable {U W d : ℝ}

def beta (U : ℝ) := arccos (1-U/(2*π))
def residual (U d : ℝ) := 2*π*(1-cos (max (beta U-d) 0))
def erosion (U t : ℝ) := residual U (arccos t-π/4)

theorem beta_mono (h : U ≤ W) : beta U ≤ beta W :=
  arccos_le_arccos (sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity)) _)

theorem half_square (x : ℝ) : 2*π*(1-cos x) = 4*π*sin (x/2)^2 := by
  have he := cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [congrArg (fun y => π*y) he,congrArg (fun y => π*y) (sin_sq_add_cos_sq (x/2))]

theorem beta_area (hu : 0 ≤ U) (hu' : U ≤ 4*π) : 4*π*sin (beta U/2)^2 = U := by
  have h₁ : 0 ≤ U/(2*π) := by positivity
  have h₂ : U/(2*π) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [← half_square,beta,cos_arccos (by linarith) (by linarith)]
  field_simp
  ring

theorem ratio {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (h : x ≤ y) (hd : 0 ≤ d) :
    sin (max (x-d) 0/2)*sin (y/2) ≤ sin (max (y-d) 0/2)*sin (x/2) := by
  rcases le_total x d with hxd|hxd
  · rw [max_eq_right (sub_nonpos.mpr hxd),zero_div,sin_zero,zero_mul]
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by have : max (y-d) 0 ≤ π := max_le (by linarith) pi_pos.le; linarith [pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
  rw [max_eq_left (sub_nonneg.mpr hxd),max_eq_left (sub_nonneg.mpr (hxd.trans h)),
    sub_div,sub_div,sin_sub,sin_sub]
  have hh := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ d/2)
    (by linarith [pi_pos])) (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ y/2-x/2)
    (by linarith [pi_pos]))
  rw [sin_sub] at hh
  linarith only [hh]

theorem residual_scale (hu : 0 ≤ U) (hw : W ≤ 4*π) (h : U ≤ W) (hd : 0 ≤ d) :
    W*residual U d ≤ U*residual W d := by
  have hx : 0 ≤ beta U := arccos_nonneg _
  have hy : beta W ≤ π := arccos_le_pi _
  have hm := beta_mono h
  have hr := ratio hx hy hm hd
  have hp : max (beta U-d) 0 ≤ π := max_le (by linarith) pi_pos.le
  have hs := pow_le_pow_left₀ (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos])) (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos]))) hr 2
  rw [residual,residual,half_square,half_square]
  conv_lhs => lhs; rw [← beta_area (hu.trans h) hw]
  conv_rhs => lhs; rw [← beta_area hu (h.trans hw)]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (4*π))]

theorem erosion_scale (hu : 0 ≤ U) (hw : W ≤ 4*π) (h : U ≤ W) (ht : t ∈ Set.Icc 0 R) :
    W*erosion U t ≤ U*erosion W t := by
  apply residual_scale hu hw h
  have hh := arccos_le_arccos (ht.2.trans_eq ArcTube.quarter.symm)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at hh
  exact sub_nonneg.mpr hh

theorem circle_scale (hu : 0 ≤ U) (hw : W ≤ 4*π) (h : U ≤ W) :
    U*√(W*(4*π-W)) ≤ W*√(U*(4*π-U)) := by
  have hw' := hu.trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (mul_nonneg hw' (sub_nonneg.mpr hw)),
    sq_sqrt (mul_nonneg hu (sub_nonneg.mpr (h.trans hw)))]
  linarith only [mul_nonneg (show 0 ≤ 4*π*U*W by positivity) (sub_nonneg.mpr h)]

end Liu.Link.Layers

/-! ## SmallExterior — Equation (10.5) and test (11.5) for small uncovered area -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

variable {U W z : ℝ}

def debit (r U : ℝ) := ∫ t in Set.Icc 0 R, rate r t*erosion U t
def correction (r U z : ℝ) :=
  ((P₀ r/R^3-A₀+z)*U-debit r U+unitValue r/R*√(U*(4*π-U)))/(4*π)

theorem eroded_integrable (r U : ℝ) :
    IntegrableOn (fun t => rate r t*erosion U t) (Set.Icc 0 R) := by
  have hc : Continuous (erosion U) := by unfold erosion residual; fun_prop
  exact ((rate_cont r).mul hc.continuousOn).integrableOn_compact isCompact_Icc

theorem debit_scale (hr : B.rStar ≤ r) (hu : 0 ≤ U) (hw : W ≤ 4*π) (h : U ≤ W) :
    W*debit r U ≤ U*debit r W := by
  unfold debit
  rw [← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on ((eroded_integrable r U).const_mul W)
    ((eroded_integrable r W).const_mul U) measurableSet_Icc
  intro t ht
  rw [mul_left_comm W,mul_left_comm U]
  exact mul_le_mul_of_nonneg_left (erosion_scale hu hw h ht) (rate_nn hr ht.1)

theorem endpoint_min (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hl : 0 ≤ U) (hw : W ≤ 4*π) (h : U ≤ W) (z : ℝ) :
    min 0 (correction r W z) ≤ correction r U z := by
  rcases (hl.trans h).eq_or_lt with he|he
  · rw [show U = W by linarith]
    exact min_le_right ..
  have ht : U*correction r W z ≤ W*correction r U z := by
    rw [correction,correction,← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [debit_scale hr hl hw h,mul_le_mul_of_nonneg_left (circle_scale hl hw h)
      (div_nonneg (by linarith [(unit_bounds hr hu).1] : 0 ≤ unitValue r) R_pos.le)]
  apply le_of_mul_le_mul_left _ he
  exact le_trans (mul_le_mul_of_nonpos_right h (min_le_left ..))
    ((mul_le_mul_of_nonneg_left (min_le_right ..) hl).trans ht)

structure Small (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) where
  L : ℝ
  high : High X p V r L
  perim : √(uncovered V R*(4*π-uncovered V R)) ≤ L
  areas : ∀ t ∈ Set.Icc 0 R, uncovered V t ≤ erosion (uncovered V R) t

theorem formula_10_5 (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (d : Small X p V r) (z : ℝ) :
    b*kappa X p-B.excess r+correction r (uncovered V R) z ≤ augmented X p V r z := by
  have hd : (∫ t in Set.Icc 0 R, layer V r t) ≤ debit r (uncovered V R) := by
    apply setIntegral_mono_on (layer_integrable ..) (eroded_integrable ..) measurableSet_Icc
    exact fun _ ht => mul_le_mul_of_nonneg_left (d.areas _ ht) (rate_nn hr ht.1)
  have ht := mul_le_mul_of_nonneg_left d.perim
    (div_nonneg (by linarith [(unit_bounds hr hu).1] : 0 ≤ unitValue r) R_pos.le)
  have hn : 0 ≤ factorR r*delta r*polar V := by
    have h : 0 ≤ delta r := by unfold delta; linarith
    have := B.rho_pos
    unfold factorR polar
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*π by positivity)
  rw [mul_add,correction,mul_div_cancel₀ _ (by positivity : 4*π ≠ 0)]
  linarith only [formula_10_3 hx hp D hr hu d.high z,ht,hd,hn]

theorem formula_11_5 (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (d : Small X p V r) (z : ℝ)
    (hw : W ≤ 4*π) (hh : uncovered V R ≤ W) :
    b*kappa X p-B.excess r+min 0 (correction r W z) ≤ augmented X p V r z := by
  have hl : 0 ≤ uncovered V R := by unfold uncovered; positivity
  exact le_trans (add_le_add le_rfl (endpoint_min hr hu hl hw hh z))
    (formula_10_5 hx hp D hr hu d z)

end Liu.Link.Layers

/-! ## CapGrowth — Cap growth from the spherical isoperimetric bound and the area derivative -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

variable {U W d a s : ℝ}

def circle (U : ℝ) := √(U*(4*π-U))
def grow (d U : ℝ) := 2*π*(1-cos (min π (beta U+d)))

theorem beta_cos (hl : 0 ≤ U) (hu : U ≤ 4*π) : cos (beta U) = 1-U/(2*π) := by
  have h₁ : 0 ≤ U/(2*π) := by positivity
  have h₂ : U/(2*π) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact cos_arccos (by linarith) (by linarith)

theorem beta_sin (hl : 0 ≤ U) (hu : U ≤ 4*π) : 2*π*sin (beta U) = circle U := by
  rw [beta,sin_arccos,circle,← sq_eq_sq₀ (by positivity) (by positivity),
    sq_sqrt (mul_nonneg hl (sub_nonneg.mpr hu)),mul_pow]
  have he : (2*π)^2*(1-(1-U/(2*π))^2) = U*(4*π-U) := by field_simp; ring
  rw [sq_sqrt (nonneg_of_mul_nonneg_right (he.symm ▸ (mul_nonneg hl (sub_nonneg.mpr hu)))
    (by positivity : 0 < (2*π)^2))]
  exact he

theorem beta_deriv (hl : 0 < U) (hu : U < 4*π) : HasDerivAt beta (1/circle U) U := by
  have h₁ : 0 < U/(2*π) := by positivity
  have h₂ : U/(2*π) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hd := (hasDerivAt_arccos (show 1-U/(2*π) ≠ -1 by linarith) (by linarith)).comp U
    (((hasDerivAt_id' U).div_const (2*π)).const_sub 1)
  apply hd.congr_deriv
  rw [← beta_sin hl.le hu.le,beta,sin_arccos]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem area_nn (V : Finset Space) (s : ℝ) : 0 ≤ capArea V s := by unfold capArea; positivity

theorem area_top (V : Finset Space) (s : ℝ) : capArea V s ≤ 4*π := by
  apply mul_le_of_le_one_right (by positivity)
  exact (measureReal_mono (μ := angular) (show caps V s ⊆ unit from Set.inter_subset_left)).trans_eq
    unit_mass

theorem area_mono (V : Finset Space) (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ π) :
    capArea V a ≤ capArea V s :=
  mul_le_mul_of_nonneg_left (measureReal_mono (caps_mono_radius V ha has hs)) (by positivity)

/-- Both geometric inputs are specified on the given closed interval. -/
structure IsoData (V : Finset Space) (a s : ℝ) : Prop where
  cont : ContinuousOn (capArea V) (Set.Icc a s)
  iso : ∀ t ∈ Set.Ioo a s, capArea V t < 4*π →
    ∃ L, HasDerivAt (capArea V) L t ∧ circle (capArea V t) ≤ L

theorem advance (h : IsoData V a s) (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ π)
    (hl : 0 < capArea V a) (hu : capArea V s < 4*π) :
    beta (capArea V a)+(s-a) ≤ beta (capArea V s) := by
  rcases has.eq_or_lt with he|he
  · simp [he]
  let f := fun x => beta (capArea V x)
  have hc : ContinuousOn f (Set.Icc a s) :=
    (show Continuous beta by unfold beta; fun_prop).comp_continuousOn h.cont
  have hd (x : ℝ) (hx : x ∈ Set.Ioo a s) : ∃ v, HasDerivAt f v x ∧ 1 ≤ v := by
    have hl' := hl.trans_le (area_mono V ha hx.1.le (hx.2.le.trans hs))
    have hu' := (area_mono V (ha.trans hx.1.le) hx.2.le hs).trans_lt hu
    obtain ⟨L,hL,hc⟩ := h.iso x hx hu'
    refine ⟨_,(beta_deriv hl' hu').comp x hL,?_⟩
    rw [one_div,le_inv_mul_iff₀ (show 0 < circle (capArea V x) from
      sqrt_pos.mpr (mul_pos hl' (sub_pos.mpr hu'))),mul_one]
    exact hc
  obtain ⟨x,hx,hh⟩ := exists_hasDerivAt_eq_slope f (deriv f) he hc
    (fun x hx => by obtain ⟨v,hv,_⟩ := hd x hx; rwa [hv.deriv])
  obtain ⟨v,hv,hv'⟩ := hd x hx
  rw [hv.deriv,eq_div_iff (sub_pos.mpr he).ne'] at hh
  unfold f at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr has)]

theorem growth (h : IsoData V a s) (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ π)
    (hl : 0 < U) (hu : U ≤ capArea V a) : grow (s-a) U ≤ capArea V s := by
  have hn : 0 ≤ beta U := arccos_nonneg _
  rcases (area_top V s).eq_or_lt with he|he
  · rw [he,grow]
    linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (min π (beta U+(s-a)))) pi_pos.le]
  have hh := advance h ha has hs (hl.trans_le hu) he
  have hd : min π (beta U+(s-a)) ≤ beta (capArea V s) :=
    (min_le_right ..).trans ((add_le_add (beta_mono hu) le_rfl).trans hh)
  have ht := cos_le_cos_of_nonneg_of_le_pi (le_min pi_pos.le (by linarith))
    (show beta (capArea V s) ≤ π from arccos_le_pi _) hd
  rw [beta_cos (area_nn ..) he.le] at ht
  rw [grow,mul_comm,← le_div_iff₀ (by positivity)]
  linarith

end Liu.Link.Layers

/-! ## ErodedAreas — Simultaneous comparison of all layers by isoperimetric growth -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

variable {U d W a s : ℝ}

theorem dual (U d : ℝ) :
    4*π-grow d (4*π-U) = residual U d := by
  have he : beta (4*π-U) = π-beta U := by
    rw [beta,beta,show 1-(4*π-U)/(2*π) = -(1-U/(2*π)) by field_simp; ring,arccos_neg]
  have hh : min π (π-beta U+d) = π-max (beta U-d) 0 := by
    rcases le_total (beta U) d with h|h
    · rw [max_eq_right (by linarith),min_eq_left (by linarith),sub_zero]
    rw [max_eq_left (by linarith),min_eq_right (by linarith)]
    ring
  rw [grow,residual,he,hh,cos_pi_sub]
  ring

theorem sublevel_complement (D : Directions X p V) (ht : t ∈ Set.Icc 0 R) :
    uncovered V t = 4*π-capArea V (arccos t) := by
  rw [complement_area (fun v hv => (D.2 v hv).1) ht.1 (by linarith [ht.2,rRange.2]),
    uncovered]
  ring

theorem polar_complement (D : Directions X p V) : polar V = 4*π-capArea V (π/2) := by
  have hh := sublevel_complement D (show (0:ℝ) ∈ Set.Icc 0 R from ⟨le_rfl,R_pos.le⟩)
  have he : sublevel V 0 = zeros V := by
    ext u
    exact and_congr_right fun _ =>
      ⟨fun h => le_antisymm h (projection_nn _ _),fun h => le_of_eq h⟩
  rw [uncovered,he,arccos_zero] at hh
  exact hh

theorem eroded (D : Directions X p V) (h : IsoData V (π/4) (π/2))
    (hu : uncovered V R < 4*π) (ht : t ∈ Set.Icc 0 R) :
    uncovered V t ≤ erosion (uncovered V R) t := by
  have ha := arccos_le_arccos (ht.2.trans_eq ArcTube.quarter.symm)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at ha
  have hb := arccos_le_arccos ht.1
  rw [arccos_zero] at hb
  have h' : IsoData V (π/4) (arccos t) :=
    ⟨h.cont.mono (Set.Icc_subset_Icc le_rfl hb),
      fun x hx => h.iso x ⟨hx.1,hx.2.trans_le hb⟩⟩
  rw [sublevel_complement D ht,erosion,← dual (uncovered V R)]
  exact sub_le_sub_left (growth h' (by positivity) ha (by linarith [pi_pos]) (sub_pos.mpr hu)
    (complementary D).symm.le) _

structure SmallData (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) where
  L : ℝ
  iso : IsoData V (π/4) (π/2)
  high : High X p V r L
  circle_le : circle (capArea V (π/4)) ≤ L

def SmallData.small (d : SmallData X p V r) (D : Directions X p V)
    (hu : uncovered V R < 4*π) : Small X p V r where
  L := d.L
  high := d.high
  perim := by
    have hh := d.circle_le
    rw [circle,complementary D,sub_sub_cancel,mul_comm] at hh
    exact hh
  areas := fun _ ht => eroded D d.iso hu ht

theorem grow_bounds (D : Directions X p V)
    (h : IsoData V Graph.theta (π/2)) (hl : 0 < s) (hu : s ≤ capArea V Graph.theta) :
    uncovered V R ≤ 4*π-grow (π/4-Graph.theta) s ∧
      polar V ≤ 4*π-grow (π/2-Graph.theta) s := by
  have h' : IsoData V Graph.theta (π/4) := by
    have ht : π/4 ≤ π/2 := by linarith [pi_pos]
    exact ⟨h.cont.mono (Set.Icc_subset_Icc le_rfl ht),
      fun x hx => h.iso x ⟨hx.1,hx.2.trans_le ht⟩⟩
  have h₁ := growth h' (by unfold Graph.theta; positivity)
    (by unfold Graph.theta; linarith [pi_pos]) (by linarith [pi_pos]) hl hu
  rw [complementary D] at h₁
  rw [polar_complement D]
  exact ⟨by linarith,sub_le_sub_left (growth h (by unfold Graph.theta; positivity)
    (by unfold Graph.theta; linarith [pi_pos]) (by linarith [pi_pos]) hl hu) _⟩

end Liu.Link.Layers

/-! ## GrowthSum — Concentrating two areas at the endpoints in (10.6) -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Graph
variable {h x y d U W : ℝ}

theorem circle_sum (hh : 0 ≤ h) (hx : h ≤ x) (hy : h ≤ y) (hu : x+y-h ≤ 4*π) :
    circle h+circle (x+y-h) ≤ circle x+circle y := by
  let w := x+y-h
  have hw : w ≤ 4*π := hu
  have ha : 0 ≤ x := by linarith
  have hb : 0 ≤ y := by linarith
  have hw' : 0 ≤ w := by unfold w; linarith
  have hs {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4*π) : circle t ^ 2 = t*(4*π-t) :=
    sq_sqrt (mul_nonneg ht (sub_nonneg.mpr ht'))
  have h₁ := hs hh (by linarith)
  have h₂ := hs ha (by linarith)
  have h₃ := hs hb (by linarith)
  have h₄ := hs hw' hw
  have hd := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hp : circle h*circle w ≤ circle x*circle y := by
    apply le_of_sq_le_sq _ (by unfold circle; positivity)
    rw [mul_pow,mul_pow,h₁,h₂,h₃,h₄,mul_mul_mul_comm,mul_mul_mul_comm x]
    apply mul_le_mul
    · unfold w; linarith only [hd]
    · unfold w; linarith only [hd]
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr hw)
    positivity
  apply le_of_sq_le_sq _ (by unfold circle; positivity)
  unfold w at hp h₄
  linarith only [h₁,h₂,h₃,h₄,hd,hp]

theorem grow_mono (hd : 0 ≤ d) (h : U ≤ W) : grow d U ≤ grow d W := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi
    (le_min pi_pos.le (add_nonneg (arccos_nonneg _) hd))
    (min_le_left ..) (min_le_min le_rfl (add_le_add (beta_mono h) le_rfl))) _

def h₀ := 2*π*(1-cos theta)
def a₀ := 2*π*(1-R)
def gap := π/4-theta

theorem hpos : 0 < h₀ := by unfold h₀; linarith [area34]
theorem gap_pos : 0 ≤ gap := by unfold gap theta; linarith [pi_pos]

theorem beta_h : beta h₀ = theta := by
  have hp : 2*π ≠ 0 := by positivity
  rw [beta,h₀,mul_div_cancel_left₀ _ hp,sub_sub_cancel,arccos_cos
    (by unfold theta; positivity) (by unfold theta; linarith [pi_pos])]

theorem grow_h : grow gap h₀ = a₀ := by
  rw [grow,beta_h,gap,add_sub_cancel, min_eq_right (by linarith [pi_pos]),ArcTube.quarter]
  rfl

theorem grow_expand (hu : 0 ≤ U) (hw : U ≤ 4*π-h₀) :
    grow gap U = 2*π*(1-cos gap)+U*cos gap+circle U*sin gap := by
  have hh : beta (4*π-h₀) = π-theta := by
    rw [beta,show 1-(4*π-h₀)/(2*π) = -(1-h₀/(2*π)) by field_simp; ring,arccos_neg,
      show arccos (1-h₀/(2*π)) = theta from beta_h]
  have ha := beta_mono hw
  rw [hh] at ha
  have hh' : U ≤ 4*π := by linarith [hpos]
  have ht : beta U+gap ≤ π := by unfold gap theta at *; linarith [pi_pos]
  rw [grow,min_eq_right ht,cos_add,beta_cos hu hh',← beta_sin hu hh']
  field_simp
  ring

theorem grow_sum (hx : h₀ ≤ x) (hy : h₀ ≤ y) (hu : x+y ≤ 4*π) :
    a₀ + grow gap (x+y-h₀) ≤ grow gap x + grow gap y := by
  have hh := hpos
  rw [← grow_h,grow_expand hh.le (by linarith),grow_expand (by linarith) (by linarith),
    grow_expand (by linarith) (by linarith),grow_expand (by linarith) (by linarith)]
  have hs := sin_nonneg_of_nonneg_of_le_pi gap_pos (by unfold gap theta; linarith [pi_pos])
  linarith only [mul_le_mul_of_nonneg_right (circle_sum hh.le hx hy (by linarith)) hs]

end Liu.Link.Layers

/-! ## SplitArea — Equation (10.6) by grouping 45-degree components into two families -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Graph
variable {s : ℝ} {W : Finset Space}

theorem subset_area (hw : W ⊆ V) (s : ℝ) : capArea W s ≤ capArea V s := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  rintro _ ⟨h,v,hv,he⟩
  exact ⟨h,v,hw hv,he⟩

theorem weighted_area (D : Directions X p V) :
    capArea ((weighted X p).image (ray p)) theta ≤ capArea V theta := by
  apply subset_area
  intro v hv
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  exact D.1 (weighted_true hq)

theorem base_area (hn : ∀ v ∈ V, ‖v‖ = 1) (hv : V.Nonempty) :
    h₀ ≤ capArea V theta := by
  obtain ⟨v,hv⟩ := hv
  exact ContainsCap.lower (show ContainsCap (caps V theta) theta from
    ⟨v,hn v hv,disk_in_caps hv _⟩) (by linarith [cos34])

def group (V : Finset Space) (S : Set Space) :=
  V.filter fun v => part V (π/4) v = S

theorem groups (hn : ∀ v ∈ V, ‖v‖ = 1) (hc : 1 < (pieces V (π/4)).card) :
    ∃ A B : Finset Space, A ⊆ V ∧ B ⊆ V ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ s ∈ Set.Icc 0 (π/4), capArea V s = capArea A s + capArea B s := by
  obtain ⟨S,hS,T,hT,hst⟩ := Finset.one_lt_card.mp hc
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hT
  let A := group V (part V (π/4) a)
  let B := V \ A
  have hA : A ⊆ V := Finset.filter_subset ..
  have hB : B ⊆ V := Finset.sdiff_subset
  refine ⟨A,B,hA,hB,⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩,
    ⟨w,Finset.mem_sdiff.mpr ⟨hw,fun h => hst (Finset.mem_filter.mp h).2.symm⟩⟩,?_⟩
  intro s hs
  have he : caps V s = caps A s ∪ caps B s := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,h⟩
      by_cases h' : v ∈ A
      · exact .inl ⟨hu,v,h',h⟩
      exact .inr ⟨hu,v,Finset.mem_sdiff.mpr ⟨hv,h'⟩,h⟩
    rintro (⟨hu,v,hv,h⟩|⟨hu,v,hv,h⟩)
    · exact ⟨hu,v,hA hv,h⟩
    exact ⟨hu,v,hB hv,h⟩
  have hd : Disjoint (caps A s) (caps B s) := by
    have aux {v u : Space} (hv : v ∈ V) (hu : u ∈ unit) (hh : cos s ≤ ⟪u,v⟫) :
        u ∈ part V (π/4) v :=
      part_disk hv (hn _ hv) Two.qi ⟨hu,(cos_le_cos_of_nonneg_of_le_pi hs.1
        (by linarith [pi_pos]) hs.2).trans hh⟩
    apply Set.disjoint_left.mpr
    rintro u ⟨hu,v,hv,h⟩ ⟨_,y,hy,hy'⟩
    have hh := part_eq_of_mem (aux (hB hy) hu hy') (aux (hA hv) hu h)
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hB hy,hh.trans (Finset.mem_filter.mp hv).2⟩)
  rw [capArea,he,measureReal_union hd (caps_closed ..).measurableSet,mul_add]
  rfl

def GroupIso (V : Finset Space) : Prop :=
  ∀ A ⊆ V, A.Nonempty → IsoData A theta (π/4)

theorem group_grow (hn : ∀ v ∈ V, ‖v‖ = 1) (hi : GroupIso V)
    (hw : W ⊆ V) (hh : W.Nonempty) :
    h₀ ≤ capArea W theta ∧ grow gap (capArea W theta) ≤ capArea W (π/4) := by
  have hl := base_area (fun v hv => hn v (hw hv)) hh
  exact ⟨hl,growth (hi W hw hh) (by unfold theta; positivity) (sub_nonneg.mp gap_pos)
    (by linarith [pi_pos]) (hpos.trans_le hl) le_rfl⟩

theorem formula_10_6 (D : Directions X p V) (hi : GroupIso V)
    (hc : 1 < (pieces V (π/4)).card) (hs : s ≤ capArea V theta) :
    uncovered V R ≤ 4*π-a₀-grow gap (s-h₀) := by
  have hn := fun v hv => (D.2 v hv).1
  obtain ⟨A,B,ha,hb,ha',hb',ht⟩ := groups hn hc
  obtain ⟨h₁,h₂⟩ := group_grow hn hi ha ha'
  obtain ⟨h₃,h₄⟩ := group_grow hn hi hb hb'
  have he := ht theta ⟨by unfold theta; positivity,sub_nonneg.mp gap_pos⟩
  have he' := ht (π/4) ⟨by positivity,le_rfl⟩
  rw [complementary D] at he'
  have hh := grow_sum h₁ h₃ (he.symm.le.trans (area_top ..))
  have hm := grow_mono gap_pos (sub_le_sub_right (hs.trans_eq he) h₀)
  linarith only [hh,hm,he',h₂,h₄]

end Liu.Link.Layers

/-! ## SiteBounds — Tests (11.3) and (11.5) and the actual gain at heavy sites -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Two Graph
open Oler.Power (sky)
variable {s z W : ℝ}

def upper (s : ℝ) := 4*π-grow gap s
def normalUpper (s : ℝ) := 4*π-grow (π/2-theta) s
def splitUpper (s : ℝ) := 4*π-a₀-grow gap (s-h₀)
def largeTest (r m s z : ℝ) :=
  Xcoef r*(4*π-upper s-a₀)-b*(m-1)-
    min (Ycoef r) 0*(2*π-normalUpper s)-2*π*max (Ycoef r) 0+z*a₀/(4*π)
def endTest (r m W z : ℝ) :=
  b*(12-m)-B.excess r+min 0 (correction r W z)

theorem sign_term {y N ν : ℝ} (hn : 0 ≤ N) (hν : N ≤ ν) :
    -min y 0*(2*π-ν)-2*π*max y 0 ≤ y*(N-2*π) := by
  rcases le_total y 0 with hy|hy
  · rw [min_eq_left hy,max_eq_right hy]
    linarith only [mul_le_mul_of_nonpos_left hν hy]
  rw [min_eq_right hy,max_eq_left hy]
  linarith only [mul_nonneg hy hn]

theorem formula_11_3 (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (d : Comparison X p V r 1)
    (hz : 0 ≤ z) (ha : a₀ ≤ uncovered V R)
    (hu : uncovered V R ≤ upper s) (hn' : polar V ≤ normalUpper s) :
    largeTest r (12-kappa X p) s z ≤ augmented X p V r z := by
  apply le_trans _ (one_flux hx hp D (B.threshold_above_star (by omega) hr).le
    (B.radius_four hn hr).le d z)
  have hs := sign_term (y := Ycoef r) (by unfold polar; positivity) hn'
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hz)
    (show 0 ≤ 4*π by positivity)
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ Xcoef r by linarith [(coeff hn hr).1])
  unfold largeTest a₀ at *
  linarith only [hs,ht,hh]

theorem gain_eq (hx : UnitSet X) (hp : p ∈ X) (r : ℝ) :
    augmented X p (neighbours X p) r (2*boost X p) =
      Q X r p (neighbours X p) + Sector.bonus X p := by
  have he : sky X p ∩ {u | projection (neighbours X p) u ≤ R} =
      sublevel (neighbours X p) R := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨sublevel_sky hx hp (Finset.Subset.refl _) le_rfl h,h.2⟩⟩
  rw [augmented,Sector.bonus,he,uncovered]
  field_simp

theorem end_test (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (d : SmallData X p V r)
    (hw : W < 4*π) (hh : uncovered V R ≤ W) (z : ℝ) :
    endTest r (12-kappa X p) W z ≤ augmented X p V r z := by
  rw [endTest,sub_sub_cancel]
  exact formula_11_5 hx hp D (B.threshold_above_star (by omega) hr).le
    (B.radius_four hn hr).le (d.small D (hh.trans_lt hw)) z hw.le hh

/-- The one-component test splits according to coverage of a₀. -/
structure Ordinary (X : Finset Space) (p : Space) (V : Finset Space) (r z s : ℝ) : Prop where
  iso : IsoData V theta (π/2)
  small : uncovered V R < a₀ → Nonempty (SmallData X p V r)
  large : a₀ ≤ uncovered V R → Nonempty (Comparison X p V r 1)
  endpoint : B.p X.card ≤ endTest r (12-kappa X p) (min a₀ (upper s)) z
  numeric : a₀ ≤ upper s → B.p X.card ≤ largeTest r (12-kappa X p) s z

theorem ordinary (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (hz : 0 ≤ z)
    (hl : 0 < s) (hs : s ≤ capArea V theta) (d : Ordinary X p V r z s) :
    B.p X.card ≤ augmented X p V r z := by
  obtain ⟨hu,hN⟩ := grow_bounds D d.iso hl hs
  rcases lt_or_ge (uncovered V R) a₀ with ha|ha
  · obtain ⟨h⟩ := d.small ha
    have hh : a₀ < 4*π := by unfold a₀; nlinarith [R_pos,pi_pos]
    exact d.endpoint.trans (end_test hx hp D hn hr h
      ((min_le_left ..).trans_lt hh) (le_min ha.le hu) z)
  obtain ⟨h⟩ := d.large ha
  exact (d.numeric (ha.trans hu)).trans (formula_11_3 hx hp D hn hr h hz ha hu hN)

theorem split_test (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (hc : 1 < (pieces V (π/4)).card)
    (hi : GroupIso V) (d : SmallData X p V r) (hs : s ≤ capArea V theta)
    (hw : splitUpper s < 4*π) (ht : B.p X.card ≤ endTest r (12-kappa X p) (splitUpper s) z) :
    B.p X.card ≤ augmented X p V r z :=
  ht.trans (end_test hx hp D hn hr d hw (formula_10_6 D hi hc hs) z)

end Liu.Link.Layers

/-! ## SiteTests — Connect the local real tests, spherical inputs, weighted graph, area and compensation. -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

open Two Graph
variable {s z : ℝ} {T : Finset Space}

def graphLower (k m E : ℝ) := 1.07418*k-0.05514*E-0.425*0.26*min (k-1) 7*(k-m)

def Certificate (p : Space) (T : Finset Space) (s : ℝ) :=
  0 < s ∧ ∃ E, totalDegree p T ≤ 2*E ∧ s ≤ graphLower T.card (Graph.weight p T) E

theorem Certificate.area (h : Certificate p T s) (hx : UnitSet X) (hp : p ∈ X)
    (ht : T ⊆ weighted X p) : s ≤ capArea (T.image (ray p)) theta := by
  obtain ⟨_,E,he,hs⟩ := h
  exact hs.trans (area_from_edges hx hp ht he)

theorem Certificate.all (h : Certificate p (weighted X p) s) (hx : UnitSet X) (hp : p ∈ X)
    (D : Directions X p V) : s ≤ capArea V theta :=
  (h.area hx hp (Finset.Subset.refl _)).trans (weighted_area D)

theorem Certificate.small (p : Space) (T : Finset Space) (hs : 0 < s)
    (hl : s ≤ graphLower T.card (Graph.weight p T) ((T.card:ℝ)*(T.card-1)/2)) :
    Certificate p T s :=
  ⟨hs,_,by linarith only [small_edges p T],hl⟩

theorem block_bound (hx : UnitSet X) (hp : p ∈ X) (D : Directions X p V)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) (S : Set Space)
    (h : Certificate p (block X p V S) s)
    (hi : IsoData ((block X p V S).image (ray p)) theta (π/4))
    (ht : B.p X.card ≤ Xcoef r*(grow gap s-a₀) -
      b*(Graph.weight p (block X p V S)-1) + Two.penalty r) :
    B.p X.card ≤ cost X p V r S + Two.penalty r := by
  have hh := growth hi (by unfold theta; positivity) (sub_nonneg.mp gap_pos)
    (by linarith [pi_pos]) h.1 (h.area hx hp (Finset.filter_subset ..))
  have he : capArea ((block X p V S).image (ray p)) (π/4) ≤ area S := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine measureReal_mono ?_
    rintro u ⟨hu,v,hv,h₁⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hw,hS⟩ := Finset.mem_filter.mp hq
    rw [← hS]
    exact part_disk (D.1 (weighted_true hw)) (ray_unit hw) qi ⟨hu,h₁⟩
  have hc := mul_le_mul_of_nonneg_left (hh.trans he) (show 0 ≤ Xcoef r by linarith [(coeff hn hr).1])
  unfold cost
  unfold a₀ gap at *
  linarith only [ht,hc]

def ConnectedTest (X : Finset Space) (p : Space) (V : Finset Space) (r z : ℝ) :=
  ∃ s, Certificate p (weighted X p) s ∧ Ordinary X p V r z s

def TwoTest (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) :=
  Nonempty (Comparison X p V r 2) ∧
    ∀ S ∈ pieces V (π/4), 3 ≤ (block X p V S).card → (block X p V S).card+2 ≤ X.card →
      IsoData ((block X p V S).image (ray p)) theta (π/4) ∧
      ∃ s, Certificate p (block X p V S) s ∧
        B.p X.card ≤ Xcoef r*(grow gap s-a₀)-b*(Graph.weight p (block X p V S)-1)+Two.penalty r

def SplitTest (X : Finset Space) (p : Space) (V : Finset Space) (r z : ℝ) :=
  GroupIso V ∧ Nonempty (SmallData X p V r) ∧
    ∃ s, Certificate p (weighted X p) s ∧ splitUpper s < 4*π ∧
      B.p X.card ≤ endTest r (12-kappa X p) (splitUpper s) z

structure LightTest (X : Finset Space) (p : Space) (r : ℝ) : Prop where
  direct : DirectInputs X p r
  one : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 1 →
    ConnectedTest X p V r 0
  two : ∀ V, Bridged X p V → ¬ Singletons X p V → (pieces V (π/4)).card = 2 →
    TwoTest X p V r

def HeavyTest (X : Finset Space) (p : Space) (r : ℝ) :=
  let V := neighbours X p
  let z := 2*boost X p
  ((pieces V (π/4)).card = 1 → ConnectedTest X p V r z) ∧
  (1 < (pieces V (π/4)).card → SplitTest X p V r z)

theorem LightTest.multi (d : LightTest X p r) (hx : UnitSet X) (hp : p ∈ X)
    (hn : 4 ≤ X.card) (hr : B.Threshold X.card r) : MultiInputs X p r := by
  constructor
  · intro U D hs he
    obtain ⟨s,hc,h⟩ := d.one U D hs he
    have ht := ordinary hx hp D.dirs hn hr le_rfl hc.1 (hc.all hx hp D.dirs) h
    simpa [augmented] using ht
  intro U D hs he
  obtain ⟨⟨h⟩,hd⟩ := d.two U D hs he
  refine ⟨two_flux hx hp D.dirs (B.threshold_above_star (by omega) hr).le
    (B.radius_four hn hr).le h,?_⟩
  intro S hS hl hu
  obtain ⟨hi,s,hc,ht⟩ := hd S hS hl hu
  exact block_bound hx hp D.dirs hn hr S hc hi ht

theorem HeavyTest.pay (d : HeavyTest X p r) (hx : UnitSet X) (hp : p ∈ X)
    (hn : 8 ≤ X.card) (hr : B.Threshold X.card r) :
    B.p X.card ≤ Q X r p (neighbours X p) + Sector.bonus X p := by
  rw [← gain_eq hx hp]
  have D := true_directions hx hp
  have hh : (neighbours X p).Nonempty := by
    apply Finset.Nonempty.image
    rw [← Finset.card_pos,Finset.card_erase_of_mem hp]
    omega
  have hh' : 0 < (pieces (neighbours X p) (π/4)).card :=
    Finset.card_pos.mpr (hh.image _)
  rcases eq_or_lt_of_le (show 1 ≤ (pieces (neighbours X p) (π/4)).card from hh') with he|he
  · obtain ⟨s,hc,h⟩ := d.1 he.symm
    exact ordinary hx hp D (by omega) hr (mul_nonneg (by norm_num) (boost_bounds X p).1)
      hc.1 (hc.all hx hp D) h
  obtain ⟨hi,⟨h⟩,s,hc,hw,ht⟩ := d.2 he
  exact split_test hx hp D (by omega) hr he hi h (hc.all hx hp D) hw ht

end Liu.Link.Layers

/-! ## IsoPrimitive — Closed form for J in Section 10.1 by evaluating the weighted integral at two endpoints -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

variable {U : ℝ}

def alpha (U : ℝ) := cos (beta U+π/4)
def eta (U : ℝ) := sin (beta U+π/4)
def cutoff (U : ℝ) := max 0 (alpha U)
def G (U t : ℝ) := (1-alpha U*t^3)/√(1-t^2)^3-3*eta U/(2*(1-t^2))
def closedJ (U : ℝ) := 2*π*(G U R-G U (cutoff U))
def basis (r U t : ℝ) := profile r t-alpha U*(P₀ r*(t/√(1-t^2))^3)-
  eta U*((3*P₀ r/2)/√(1-t^2)^2)
def integrandJ (r U t : ℝ) := rate r t*(1-alpha U*t-eta U*√(1-t^2))

theorem basis_deriv (r U : ℝ) (ht : t ∈ Set.Icc 0 R) :
    HasDerivAt (basis r U) (integrandJ r U t) t := by
  apply (((d_profile r ht).sub ((d_first r ht).const_mul (alpha U))).sub
    ((d_root r ht).const_mul (eta U))).congr_deriv
  unfold integrandJ
  ring

theorem basis_value (r U : ℝ) (ht : t ∈ Set.Icc 0 R) : basis r U t = P₀ r*G U t := by
  rw [basis,profile,G,sq_sqrt (pos ht).le,div_pow]
  rw [div_mul_eq_div_div]
  ring

theorem phase_range (hu : U ≤ 5) : 0 ≤ beta U+π/4 ∧ beta U+π/4 ≤ π := by
  have h : beta U ≤ π/2 := arccos_le_pi_div_two.mpr (sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by linarith [pi_gt_three])))
  exact ⟨add_nonneg (arccos_nonneg _) (by positivity),by linarith [pi_pos]⟩

theorem cutoff_range (hu : U ≤ 5) : cutoff U ∈ Set.Icc 0 R := by
  refine ⟨le_max_left ..,max_le R_pos.le ?_⟩
  rw [alpha,← ArcTube.quarter]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (phase_range hu).2
    (le_add_of_nonneg_left (arccos_nonneg _))

theorem erode_ite (r : ℝ) (hu : U ≤ 5) (ht : t ∈ Set.Icc 0 R) :
    rate r t*erosion U t =
      (Set.Ici (cutoff U)).indicator (fun y => 2*π*integrandJ r U y) t := by
  have he : arccos (alpha U) = beta U+π/4 :=
    arccos_cos (phase_range hu).1 (phase_range hu).2
  simp only [Set.indicator_apply,Set.mem_Ici]
  rw [erosion,residual,
    show beta U-(arccos t-π/4) = beta U+π/4-arccos t by ring]
  split
  next h =>
    have hh := arccos_le_arccos ((le_max_right ..).trans (show max 0 (alpha U) ≤ t from h))
    rw [he] at hh
    rw [max_eq_left (sub_nonneg.mpr hh),cos_sub,cos_arccos (by linarith [ht.1])
      (by linarith [ht.2,rRange.2]),sin_arccos,integrandJ,alpha,eta]
    ring
  next h =>
    have ha : t ≤ alpha U := le_of_not_ge fun hh => h (max_le ht.1 hh)
    have hh := arccos_le_arccos ha
    rw [he] at hh
    rw [max_eq_right (sub_nonpos.mpr hh),cos_zero]
    ring

theorem debit_closed (r : ℝ) (hu : U ≤ 5) : debit r U = P₀ r*closedJ U := by
  have hc := cutoff_range hu
  have he : Set.Icc 0 R ∩ Set.Ici (cutoff U) = Set.Icc (cutoff U) R := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hc.1.trans h.1,h.2⟩,h.1⟩⟩
  have hcont : ContinuousOn (integrandJ r U) (Set.Icc 0 R) :=
    (rate_cont r).mul (show ContinuousOn (fun t => 1-alpha U*t-eta U*√(1-t^2))
      (Set.Icc 0 R) by fun_prop)
  rw [debit,setIntegral_congr_fun measurableSet_Icc (g :=
    (Set.Ici (cutoff U)).indicator (fun y => 2*π*integrandJ r U y))
    (fun _ ht => erode_ite r hu ht),setIntegral_indicator measurableSet_Ici,he,
    integral_const_mul,eval hc hcont (basis_deriv r U),basis_value r U
      (show R ∈ Set.Icc 0 R from ⟨R_pos.le,le_rfl⟩),basis_value r U hc,closedJ]
  ring

theorem correction_closed (r z : ℝ) (hu : U ≤ 5) :
    correction r U z =
      P₀ r*((U/R^3-closedJ U)/(4*π)) +
      unitValue r*(√(2*(U*(4*π-U)))/(4*π)) + (z-A₀)*U/(4*π) := by
  have hi : √2 = R⁻¹ := by
    rw [← sq_eq_sq₀ (by positivity) (inv_nonneg.mpr R_pos.le),sq_sqrt (by norm_num),
      inv_pow,R_sq]
    norm_num
  rw [correction,debit_closed r hu,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),hi]
  ring

end Liu.Link.Layers

/-! ## InteriorBoost — Heavy interior sites in Section 11 -/
namespace Liu.Link.Layers
open Flux Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Set
local instance : IsProbabilityMeasure angular := angular_prob
variable {X V : Finset Space} {p : Space} {r t x : ℝ}

theorem ball_of_projection (hx : UnitSet X) (hp : p ∈ X) {d : ℝ} (hd : 0 < d)
    (h : ∀ u ∈ unit, d ≤ projection (neighbours X p) u) :
    closedBall p d ⊆ Tube.hull X := by
  intro x hx'
  by_contra hmiss
  have cv : Convex ℝ (Tube.hull X) := convex_convexHull _ _
  have hne : (Tube.hull X).Nonempty := ⟨p,subset_convexHull ℝ _ hp⟩
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (X.finite_toSet.isCompact_convexHull ℝ).isComplete cv x
  have supp := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp he
  have hn : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr (fun e => hmiss (e.symm ▸ hy))
  let u := direction (x-y)
  have hu : u ∈ unit := unit_mem (norm_pos_iff.mp hn)
  obtain hz|⟨v,hv,ht⟩ := projection_max (h u hu) hd.le
  · exact hd.ne' hz
  have hleft : ⟪u,p+v-y⟫ ≤ 0 := by
    unfold u direction
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (supp (p+v) (true_tip hx hp hv))
  have hright : ⟪u,x-p⟫ ≤ d := by
    have hb := mem_closedBall.mp hx'
    rw [dist_eq_norm] at hb
    exact (real_inner_le_norm _ _).trans (by rw [unit_norm hu,one_mul]; exact hb)
  have hmid : 0 < ⟪u,x-y⟫ := by
    unfold u direction
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  rw [show p+v-y = v+(x-y)-(x-p) by abel,inner_sub_right,inner_add_right] at hleft
  linarith

theorem full_gain (hx : UnitSet X) (hp : p ∈ X)
    (h : ∀ u ∈ unit, 0.065 ≤ projection (neighbours X p) u) :
    2*boost X p = 0.13 := by
  rw [boost,ite_eq_left (ball_of_projection hx hp (by norm_num) h)]
  norm_num

/-- When the gain of 0.13 is unavailable, obtain the small-projection direction needed in (9.2). -/
theorem gain_alternative (hx : UnitSet X) (hp : p ∈ X) :
    2*boost X p = 0.13 ∨
      (2*boost X p = 2*Depth.depth (12-kappa X p) ∧
        ∃ u ∈ unit, projection (neighbours X p) u < 0.065) := by
  by_cases he : 2*boost X p = 0.13
  · exact .inl he
  right
  constructor
  · unfold boost at *
    split at he
    · norm_num at he
    next h => rw [ite_eq_right h]
  by_contra! h
  exact he (full_gain hx hp h)

theorem boosted_heavy (hw : WeightedKissing) (hx : UnitSet X) {i : Fin X.card}
    (hr : B.Threshold X.card r) (hm : 7 ≤ 12-kappa X (site X i))
    (hm' : 12-kappa X (site X i) ≤ 11)
    (h : ∀ u ∈ unit, 0.065 ≤ projection (neighbours X (site X i)) u) :
    augmented X (site X i) (neighbours X (site X i)) r 0.13 ≤ Sector.localScore hx r i := by
  rw [← full_gain hx (site_mem i) h,gain_eq hx (site_mem i)]
  exact Sector.heavy_bound hw hx hr hm hm' (Loss.charge_le hx (site_mem i) hr.1.le)

end Liu.Link.Layers
