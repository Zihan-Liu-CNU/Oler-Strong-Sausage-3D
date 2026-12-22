module

public import Packing.WallPatch
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## SphereLaw — Angular probability and orthogonal invariance on the unit sphere -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob

abbrev S := ↥unit
def surface : Measure S := angular.comap Subtype.val
theorem on_surface (A : Set S) : surface.real A = angular.real (Subtype.val '' A) := by
  rw [measureReal_def,surface,(MeasurableEmbedding.subtypeVal unit_meas).comap_apply];rfl

theorem surface_prob : IsProbabilityMeasure surface := by
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  change surface.real Set.univ = 1
  rw [on_surface,Set.image_univ,Subtype.range_coe,unit_mass]

local instance : IsProbabilityMeasure surface := surface_prob

theorem on_sub (A : Set Space) :
    surface.real (Subtype.val ⁻¹' A) = angular.real A := by
  rw [on_surface,Set.image_preimage_eq_inter_range,Subtype.range_coe,restrict_unit]

def lift (T : Space ≃ₗᵢ[ℝ] Space) (x : S) : S :=
  ⟨T x,by simpa [unit,mem_sphere] using unit_norm x.2⟩

theorem lift_iso (T : Space ≃ₗᵢ[ℝ] Space) : Isometry (lift T) :=
  Isometry.of_dist_eq fun _ _ => T.dist_map _ _

theorem invariant (T : Space ≃ₗᵢ[ℝ] Space) : MeasurePreserving (lift T) surface surface := by
  have h := (lift_iso T).continuous.measurable
  refine ⟨h,?_⟩
  ext A ha
  rw [Measure.map_apply h ha]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change surface.real (lift T ⁻¹' A) = surface.real A
  let B : Set Space := Subtype.val '' A
  have hm : MeasurableSet B := (MeasurableEmbedding.subtypeVal unit_meas).measurableSet_image' ha
  have he : lift T ⁻¹' A = Subtype.val ⁻¹' (T ⁻¹' B) := by
    ext x
    change lift T x ∈ A ↔ (lift T x).val ∈ Subtype.val '' A
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨z,hz,h⟩ => Subtype.val_injective h ▸ hz⟩
  rw [he,on_sub,on_surface,angular_real (T.continuous.measurable hm),angular_real hm]
  have he' : direction ⁻¹' (T ⁻¹' B) ∩ ball (0:Space) 1 =
      T ⁻¹' ((direction ⁻¹' B) ∩ ball (0:Space) 1) := by
    ext x; simp [direction_map,mem_ball]
  rw [he',T.measurePreserving.measureReal_preimage
    ((direction_meas hm).inter measurableSet_ball).nullMeasurableSet]

end Liu.Link.Symmetrize

/-! ## SphereCompact — Arzelà–Ascoli compactness and extremizers among bounded contractions on the sphere -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
variable {x y z n : S} {v w : Space} {r s t : ℝ}


theorem compact : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance : CompactSpace S := compact

def admissible (f : S → ℝ) : Prop :=
  (∀ x, f x ∈ Set.Icc (0:ℝ) 2) ∧ ∀ x y, dist (f x) (f y) ≤ dist x y

def family : Set C(S,ℝ) := {f | admissible f}
abbrev Test := ↥family

theorem one_lip {f : S → ℝ} (h : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    LipschitzWith 1 f := .of_dist_le_mul (by simpa using h)

theorem family_compact : IsCompact family := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · let D := {f : S → ℝ | ∀ x, f x ∈ Set.Icc (0:ℝ) 2}
    let K := ⋂ (x : S) (y : S), {f : S → ℝ | dist (f x) (f y) ≤ dist x y}
    have hD : IsCompact D := isCompact_pi_infinite (fun _ => isCompact_Icc)
    have hK : IsClosed K := isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
    have he : ContinuousMap.toFun '' family = D ∩ K := by
      ext f
      simp only [K,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
      constructor
      · rintro ⟨g,hg,rfl⟩; exact hg
      rintro ⟨hf,hl⟩
      exact ⟨⟨f,(one_lip hl).continuous⟩,⟨hf,hl⟩,rfl⟩
    rw [he];exact hD.inter_right hK
  intro x
  refine Metric.equicontinuousAt_iff.mpr fun ε hε => ⟨ε,hε,fun y hy f => ?_⟩
  exact (f.2.2 x y).trans_lt ((dist_comm x y).trans_lt hy)

theorem test_compact : CompactSpace Test := isCompact_iff_compactSpace.mp family_compact
local instance : CompactSpace Test := test_compact

theorem average_cont {g : S → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun f : Test => ∫ x, g x (f.val x) ∂surface) := by
  have hk : IsCompact ((Set.univ : Set S) ×ˢ (Set.Icc (0:ℝ) 2)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  apply continuous_of_dominated (bound := fun _ => b)
  · intro f
    exact (hg.comp (continuous_id.prodMk f.val.continuous)).aestronglyMeasurable
  · exact fun f => Eventually.of_forall fun x => hb (x,f.val x) ⟨Set.mem_univ _,f.2.1 x⟩
  · exact integrable_const _
  exact Eventually.of_forall fun x => hg.comp (continuous_const.prodMk
    ((continuous_eval_const x).comp continuous_subtypeVal))

def Equidist (f g : Test) :=
  ∀ L : C(ℝ,ℝ), (∫ x, L (f.val x) ∂surface) = ∫ x, L (g.val x) ∂surface

def score (n : S) (f : Test) := ∫ x : S, ⟪(x:Space),(n:Space)⟫ * f.val x ∂surface

theorem extreme (n : S) (f : Test) :
    ∃ g : Test, Equidist g f ∧ ∀ h : Test, Equidist h f → score n h ≤ score n g := by
  have hc : IsClosed {g : Test | Equidist g f} := by
    unfold Equidist
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun L => isClosed_eq
      (average_cont (g := fun _ a => L a) (L.continuous.comp continuous_snd)) continuous_const
  have hh : Continuous (score n) := by
    apply average_cont (g := fun x a => ⟪(x:Space),(n:Space)⟫*a)
    unfold Function.uncurry;fun_prop
  exact hc.isCompact.exists_isMaxOn ⟨f, fun _ => rfl⟩ hh.continuousOn

end Liu.Link.Symmetrize

/-! ## SphereMirror — Two-point spherical rearrangement preserves the chordal Lipschitz bound -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


def mirror (v : Space) := lift (ℝ ∙ v)ᗮ.reflection
def ht (v : Space) (x : S) := ⟪v,(x:Space)⟫
theorem mirror_iso (v : Space) : Isometry (mirror v) := lift_iso _
@[simp] theorem twice (v : Space) (x : S) : mirror v (mirror v x) = x :=
  Subtype.ext (Submodule.reflection_reflection _ _)

theorem flip (v : Space) (x : S) : ht v (mirror v x) = -ht v x := by
  let T := (ℝ ∙ v)ᗮ.reflection
  have he : T v = -v := Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (Submodule.mem_span_singleton_self _)
  have h := T.inner_map_map v (x:Space)
  rw [he,inner_neg_left] at h
  change ⟪v,T x⟫ = -⟪v,(x:Space)⟫
  linarith

theorem step (v w : Space) (x : S) :
    ht w (mirror v x) = ht w x - 2*(ht v x / ‖v‖^2)*⟪v,w⟫ := by
  unfold ht mirror lift
  simp only [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    inner_neg_right,inner_sub_right,two_smul ℕ,inner_add_right,real_inner_smul_right,RCLike.ofReal_real_eq_id,id_eq,real_inner_comm w v]
  ring

theorem reflected (hx : 0 ≤ ht v x) (hy : ht v y ≤ 0) :
    dist (mirror v x) y ≤ dist x y := by
  have h := step v (y:Space) x
  rw [ht,ht,real_inner_comm ((mirror v x).val) y.val,real_inner_comm x.val y.val] at h
  have ha : 2 * (ht v x / ‖v‖ ^ 2) * ⟪v,(y:Space)⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
  change dist ((mirror v x).val) y.val ≤ dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real,norm_sub_sq_real,unit_norm (mirror v x).2,unit_norm x.2]
  linarith

def sortAt (v : Space) (f : Test) (x : S) : ℝ :=
  if 0 ≤ ht v x then max (f.val x) (f.val (mirror v x)) else min (f.val x) (f.val (mirror v x))

theorem sorted_lip (v : Space) (f : Test) (x y : S) :
    dist (sortAt v f x) (sortAt v f y) ≤ dist x y := by
  have h := f.2.2 x y
  have h' := f.2.2 (mirror v x) (mirror v y)
  rw [(mirror_iso v).dist_eq] at h'
  have cross (a b : S) (ha : 0 ≤ ht v a) (hb : ht v b ≤ 0) :
      dist (f.val (mirror v a)) (f.val b) ≤ dist a b ∧
      dist (f.val a) (f.val (mirror v b)) ≤ dist a b := by
    have he := reflected ha hb
    refine ⟨(f.2.2 ..).trans he,(f.2.2 ..).trans ?_⟩
    rwa [← (mirror_iso v).dist_eq a (mirror v b),twice]
  unfold sortAt
  split_ifs with hx hy hy
  · rw [Real.dist_eq] at *
    exact (abs_max_sub_max_le_max ..).trans (max_le h h')
  · obtain ⟨h₁,h₂⟩ := cross x y hx (not_le.mp hy).le
    rcases max_choice (f.val x) (f.val (mirror v x)) with ha|ha <;>
      rcases min_choice (f.val y) (f.val (mirror v y)) with hb|hb <;> rw [ha,hb] <;> assumption
  · obtain ⟨h₁,h₂⟩ := cross y x hy (not_le.mp hx).le
    rw [dist_comm,dist_comm y x] at h₁ h₂
    rcases min_choice (f.val x) (f.val (mirror v x)) with ha|ha <;>
      rcases max_choice (f.val y) (f.val (mirror v y)) with hb|hb <;> rw [ha,hb] <;> assumption
  · rw [Real.dist_eq] at h h' ⊢
    exact (abs_min_sub_min_le_max ..).trans (max_le h h')

def polar (v : Space) (f : Test) : Test :=
  ⟨⟨_,(one_lip (sorted_lip v f)).continuous⟩,fun x => by
    change sortAt v f x ∈ Set.Icc (0:ℝ) 2
    unfold sortAt
    split
    · rcases max_choice (f.val x) (f.val (mirror v x)) with h|h <;> rw [h] <;> exact f.2.1 _
    · rcases min_choice (f.val x) (f.val (mirror v x)) with h|h <;> rw [h] <;> exact f.2.1 _,
    sorted_lip v f⟩

end Liu.Link.Symmetrize

/-! ## SphereSort — Reflection sorting preserves distribution and does not decrease the axial weighted integral -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


theorem integrable {f : S → ℝ} (hf : Continuous f) : Integrable f surface :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem pair_sum (v : Space) {f : S → ℝ} (hf : Continuous f) :
    (∫ x, f x + f (mirror v x) ∂surface) = 2*(∫ x, f x ∂surface) := by
  have he : surface.map (mirror v) = surface := (invariant _).map_eq
  have hc := (mirror_iso v).continuous
  rw [integral_add (integrable hf) (integrable (f := fun x => f (mirror v x)) (hf.comp hc)),
    ← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable,he,two_mul]

theorem polar_pair (v : Space) (f : Test) (x : S) :
    ((polar v f).val x = f.val x ∧ (polar v f).val (mirror v x) = f.val (mirror v x)) ∨
    ((polar v f).val x = f.val (mirror v x) ∧ (polar v f).val (mirror v x) = f.val x) := by
  change (sortAt v f x = _ ∧ sortAt v f (mirror v x) = _) ∨ (sortAt v f x = _ ∧ sortAt v f (mirror v x) = _)
  simp only [sortAt,twice,flip]
  rcases lt_trichotomy (ht v x) 0 with h|h|h
  · rw [ite_eq_right h.not_ge,ite_eq_left (neg_nonneg.mpr h.le)]
    rcases le_total (f.val x) (f.val (mirror v x)) with he|he
    · exact .inl ⟨min_eq_left he,max_eq_left he⟩
    exact .inr ⟨min_eq_right he,max_eq_right he⟩
  · have he : mirror v x = x := Subtype.ext (Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h))
    simp [he]
  rw [ite_eq_left h.le,ite_eq_right (not_le.mpr (neg_neg_of_pos h))]
  rcases le_total (f.val x) (f.val (mirror v x)) with he|he
  · exact .inr ⟨max_eq_right he,min_eq_right he⟩
  exact .inl ⟨max_eq_left he,min_eq_left he⟩

theorem polar_equiv (v : Space) (f : Test) : Equidist (polar v f) f := by
  intro L
  have he (x : S) : L ((polar v f).val x) + L ((polar v f).val (mirror v x)) =
      L (f.val x) + L (f.val (mirror v x)) := by
    rcases polar_pair v f x with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> ring
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← pair_sum v (f := fun x => L ((polar v f).val x)) (L.continuous.comp (polar v f).val.continuous),
    ← pair_sum v (f := fun x => L (f.val x)) (L.continuous.comp f.val.continuous)]
  exact integral_congr_ae (Eventually.of_forall he)

def weight (n : S) (f : Test) (x : S) := ht n x * f.val x
def pair (v : Space) (n : S) (f : Test) (x : S) := weight n f x + weight n f (mirror v x)
theorem weight_cont (n : S) (f : Test) : Continuous (weight n f) := by
  unfold weight ht;fun_prop

theorem weight_sum (v : Space) (n : S) (f : Test) :
    (∫ x, pair v n f x ∂surface) = 2*score n f := by
  unfold pair
  rw [pair_sum v (weight_cont ..)]
  simp only [score,weight,ht,real_inner_comm (n:Space)]

theorem gain (hv : 0 ≤ ht v n) (f : Test) (x : S) :
    pair v n f x ≤ pair v n (polar v f) x := by
  unfold pair weight
  rcases polar_pair v f x with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
  rw [h',step]
  have ha : 0 ≤ 2 * (ht v x / ‖v‖ ^ 2) * ⟪v,(n:Space)⟫ * ((polar v f).val x - f.val x) := by
    change 0 ≤ 2*(ht v x / ‖v‖ ^ 2)*ht v n*(sortAt v f x - f.val x)
    unfold sortAt;split
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left ..))
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (by positivity))) hv) (sub_nonpos.mpr (min_le_left ..))
  rw [h] at ha ⊢;linarith

end Liu.Link.Symmetrize

/-! ## SphereOrder — Monotone rearrangement by latitude with the same distribution -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


theorem chord_sq (x y : S) : dist x y ^ 2 = 2 - 2*ht y x := by
  change dist x.val y.val ^ 2 = 2 - 2*⟪y.val,x.val⟫
  rw [dist_eq_norm,norm_sub_sq_real,unit_norm x.2,unit_norm y.2,real_inner_comm y.val x.val]
  ring

theorem surface_positive : surface.IsOpenPosMeasure := by
  constructor
  rintro U hu ⟨x,hx⟩ hz
  obtain ⟨ε,hε,he⟩ := isOpen_iff.mp hu x hx
  let c := max 0 (1-ε^2/4)
  have hc : c < 1 := max_lt (by norm_num) (by nlinarith)
  have hd : {y : S | c ≤ ht x y} ⊆ U := by
    intro y hy
    apply he
    rw [mem_ball,← sq_lt_sq₀ dist_nonneg hε.le,chord_sq]
    have hh := (le_max_right 0 (1-ε^2/4)).trans (show c ≤ ht x y from hy)
    nlinarith
  have h : unit ∩ {y : Space | c ≤ ⟪y,x.val⟫} ⊆ Subtype.val '' U := by
    rintro y ⟨hy,h⟩
    exact ⟨⟨y,hy⟩,hd (by change c ≤ ⟪y,x.val⟫ at h;rw [real_inner_comm] at h;exact h),rfl⟩
  have ha := measureReal_mono (μ := angular) h
  rw [cap_measure (unit_norm x.2) (le_max_left ..) hc.le,← on_surface,measureReal_def,hz,
    ENNReal.toReal_zero] at ha
  linarith

local instance : surface.IsOpenPosMeasure := surface_positive

theorem ordered (n : S) (f : Test) :
    ∃ g : Test, Equidist g f ∧ ∀ x y : S, ht n y < ht n x → g.val y ≤ g.val x := by
  obtain ⟨g,hg,hm⟩ := extreme n f
  refine ⟨g,hg,?_⟩
  intro x y hy
  by_contra! h
  let v := x.val-y.val
  have hv : 0 < ht v n := by
    unfold ht v
    rw [inner_sub_left,real_inner_comm n.val x.val,real_inner_comm n.val y.val]
    exact sub_pos.mpr hy
  have he : mirror v x = y :=
    Subtype.ext (Submodule.reflection_sub ((unit_norm x.2).trans (unit_norm y.2).symm))
  have hx : 0 ≤ ht v x := by
    unfold ht v
    rw [inner_sub_left,real_inner_self_eq_norm_sq,unit_norm x.2]
    have hb := real_inner_le_norm y.val x.val
    rw [unit_norm y.2,unit_norm x.2] at hb;linarith
  have hp : (polar v g).val x = g.val y := by
    change sortAt v g x = _
    rw [sortAt,ite_eq_left hx,he,max_eq_right h.le]
  have hq : (polar v g).val y = g.val x := by
    have ha := polar_pair v g x
    rw [he] at ha
    exact (ha.resolve_left (fun h' => h.ne (h'.1.symm.trans hp))).2
  have hc (k : Test) : Continuous (pair v n k) :=
    (weight_cont ..).add ((weight_cont ..).comp (mirror_iso v).continuous)
  have hs : pair v n (polar v g) x - pair v n g x ≠ 0 := by
    unfold pair weight;rw [he,hp,hq]
    exact ne_of_gt (by linarith only [mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)])
  have hd := integral_pos_of_integrable_nonneg_ne_zero ((hc (polar v g)).sub (hc g))
    (integrable ((hc _).sub (hc _))) (fun z => sub_nonneg.mpr (gain hv.le g z)) hs
  simp only [Pi.sub_apply] at hd
  rw [integral_sub (integrable (hc _)) (integrable (hc _)),weight_sum,weight_sum] at hd
  linarith only [hd,hm (polar v g) (fun L => (polar_equiv v g L).trans (hg L))]

end Liu.Link.Symmetrize

/-! ## SphereCut — Comparing level sets of equidistributed functions by continuous cutoffs -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


theorem transfer {f g : Test} (he : Equidist f g) {A B : Set S} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hs : s < t)
    (hl : ∀ x ∈ A, f.val x ≤ s) (hu : ∀ x ∉ B, t ≤ g.val x) :
    surface.real A ≤ surface.real B := by
  let L : C(ℝ,ℝ) := ⟨fun x => max 0 (min 1 ((t-x)/(t-s))),by fun_prop⟩
  have hp := sub_pos.mpr hs
  rw [← integral_indicator_one ha,← integral_indicator_one hb]
  have hi (k : Test) : Integrable (fun x => L (k.val x)) surface :=
    integrable (L.continuous.comp k.val.continuous)
  apply le_trans (b := ∫ x, L (f.val x) ∂surface)
  · refine integral_mono ((integrable_const 1).indicator ha) (hi f) fun x => ?_
    rw [Set.indicator_apply]
    change (if x ∈ A then (1:ℝ) else 0) ≤ max 0 (min 1 ((t-f.val x)/(t-s)))
    split
    · exact le_max_of_le_right (le_min le_rfl ((le_div_iff₀ hp).mpr (by linarith [hl x ‹_›])))
    exact le_max_left ..
  rw [he L]
  refine integral_mono (hi g) ((integrable_const 1).indicator hb) fun x => ?_
  rw [Set.indicator_apply]
  change max 0 (min 1 ((t-g.val x)/(t-s))) ≤ (if x ∈ B then (1:ℝ) else 0)
  split
  · exact max_le zero_le_one (min_le_left ..)
  exact max_le le_rfl ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hu x ‹_›)) hp.le))

def south (n : S) (c : ℝ) := {x : S | ht n x ≤ c}
def below (n : S) (c : ℝ) := {x : S | ht n x < c}

theorem south_meas (n : S) (c : ℝ) : MeasurableSet (south n c) :=
  (isClosed_le (by unfold ht;fun_prop) continuous_const).measurableSet
theorem below_meas (n : S) (c : ℝ) : MeasurableSet (below n c) :=
  (isOpen_lt (by unfold ht;fun_prop) continuous_const).measurableSet

theorem sector (n : S) (hs : 0 ≤ s) (hu : s ≤ 1) :
    surface.real {x : S | s ≤ ht n x} = (1-s)/2 := by
  have he : Subtype.val '' {x : S | s ≤ ht n x} =
      unit ∩ {x : Space | s ≤ ⟪x,n.val⟫} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y.2,by change s ≤ ⟪y.val,n.val⟫;rw [real_inner_comm];exact hy⟩
    rintro ⟨hx,hy⟩
    exact ⟨⟨x,hx⟩,by change s ≤ ⟪n.val,x⟫;rw [real_inner_comm];exact hy,rfl⟩
  rw [on_surface,he,cap_measure (unit_norm n.2) hs hu]

theorem south_le (n : S) (hs : -1 ≤ s) (hu : s ≤ 1) :
    surface.real (south n s) ≤ (1+s)/2 := by
  rcases le_total s 0 with h|h
  · let m : S := ⟨-n.val,by simp [unit,mem_sphere,unit_norm n.2]⟩
    have he : south n s = {x : S | -s ≤ ht m x} := by
      ext x;simp [south,m,ht]
    rw [he,sector m (neg_nonneg.mpr h) (by linarith)];linarith
  by_contra! hn
  obtain ⟨d,hd,hd'⟩ := exists_between (show s < 2*surface.real (south n s)-1 by linarith)
  have hd₁ : d ≤ 1 := by linarith [measureReal_le_one (μ := surface) (s := south n s)]
  have he : (below n d)ᶜ = {x : S | d ≤ ht n x} := by ext;simp [below]
  have hh := measureReal_compl (μ := surface) (below_meas n d)
  rw [he,sector n (h.trans hd.le) hd₁,show surface.real Set.univ = 1 by rw [measureReal_def,measure_univ,ENNReal.toReal_one]] at hh
  have hm := measureReal_mono (μ := surface) (show south n s ⊆ below n d from
    fun _ hx => lt_of_le_of_lt hx hd)
  linarith

theorem below_ge (n : S) (hs : -1 ≤ s) (hu : s ≤ 1) :
    (1+s)/2 ≤ surface.real (below n s) := by
  let m : S := ⟨-n.val,by simp [unit,mem_sphere,unit_norm n.2]⟩
  have he : (below n s)ᶜ = south m (-s) := by ext;simp [south,below,m,ht]
  have hh := measureReal_compl (μ := surface) (below_meas n s)
  rw [he,show surface.real Set.univ = 1 by rw [measureReal_def,measure_univ,ENNReal.toReal_one]] at hh
  linarith [south_le m (s := -s) (by linarith) (by linarith)]

end Liu.Link.Symmetrize

/-! ## SphereShift — Separating two level sets along a common great circle -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


open Oler.Round

def north : S := ⟨axis 0,by simp [unit,Round.axis_norm]⟩
def orbit (t : ℝ) : S :=
  ⟨(-cos t) • axis 0 + sin t • axis 1,by
    have hh : ⟪axis 0,axis 1⟫ = 0 := by simp [axis,PiLp.inner_apply]
    rw [unit,mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hh,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,Round.axis_norm,Round.axis_norm,mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq t]⟩

theorem latitude (t : ℝ) : ht north (orbit t) = -cos t := by
  have hh : ⟪axis 0,axis 1⟫ = 0 := by simp [axis,PiLp.inner_apply]
  simp only [ht,north,orbit,inner_add_right,real_inner_smul_right,hh,real_inner_self_eq_norm_sq,
    Round.axis_norm];ring

theorem arc_dist (s t : ℝ) : dist (orbit s) (orbit t) ^ 2 = 2-2*cos (t-s) := by
  have hh : ⟪axis 0,axis 1⟫ = 0 := by simp [axis,PiLp.inner_apply]
  have hh' : ⟪axis 1,axis 0⟫ = 0 := by rw [real_inner_comm,hh]
  rw [chord_sq,cos_sub]
  simp only [ht,orbit,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    hh,hh',real_inner_self_eq_norm_sq,Round.axis_norm];ring

theorem squeeze (f : Test) {A B : Set S} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hl : ∀ x ∈ A, f.val x = 0) (hu : ∀ x ∉ B, r ≤ f.val x)
    (hA : (1-cos s)/2 < surface.real A) (hr : dist (orbit s) (orbit t) < r) :
    (1-cos t)/2 ≤ surface.real B := by
  obtain ⟨g,hg,ho⟩ := ordered north f
  have hz : g.val (orbit s) ≤ 0 := by
    by_contra! hp
    apply hA.not_ge
    have hh := transfer (f := f) (g := g) (fun L => (hg L).symm) ha (south_meas north (-cos s))
      hp (fun x hx => (hl x hx).le) (fun x hx => ho x (orbit s)
        (by rw [latitude];exact not_le.mp hx))
    simpa only [sub_eq_add_neg] using hh.trans
      (south_le north (neg_le_neg (cos_le_one _)) (by linarith [neg_one_le_cos s]))
  have ht' : g.val (orbit t) < r := by
    have hh := (g.2.2 (orbit s) (orbit t)).trans_lt hr
    rw [Real.dist_eq,abs_lt] at hh;linarith
  have hh := transfer hg (below_meas north (-cos t)) hb ht' (fun x hx => ho (orbit t) x
    (by rw [latitude];exact hx)) hu
  simpa only [sub_eq_add_neg] using
    (below_ge north (neg_le_neg (cos_le_one _)) (by linarith [neg_one_le_cos t])).trans hh

end Liu.Link.Symmetrize

/-! ## SphereDistance — Distance to a finite cap union and angular expansion -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


open InnerProductGeometry
variable {V : Finset Space}

def ground (V : Finset Space) (s : ℝ) : Set S := Subtype.val ⁻¹' caps V s

theorem ground_meas (V : Finset Space) (s : ℝ) : MeasurableSet (ground V s) :=
  measurable_subtypeVal (caps_closed ..).measurableSet

theorem ground_area (V : Finset Space) (s : ℝ) :
    capArea V s = 4*π*surface.real (ground V s) := by rw [ground,on_sub];rfl

def distance {A : Set S} (ha : A.Nonempty) : Test :=
  ⟨⟨_,(lipschitz_infDist_pt A).continuous⟩,fun x => by
    obtain ⟨y,hy⟩ := ha
    refine ⟨infDist_nonneg,(infDist_le_dist_of_mem hy).trans ?_⟩
    change dist x.val y.val ≤ 2
    apply (dist_le_norm_add_norm ..).trans
    rw [unit_norm x.2,unit_norm y.2];norm_num,
    fun x y => by simpa using (lipschitz_infDist_pt A).dist_le_mul x y⟩

theorem angular_step (x y : S) (ha : 0 ≤ r) (_hb : r ≤ π)
    (hd : dist x y < √(2-2*cos r)) : angle (x:Space) (y:Space) ≤ r := by
  have hh := (lt_sqrt dist_nonneg).mp hd
  rw [chord_sq,ht,real_inner_comm] at hh
  by_contra! h
  have he := cos_lt_cos_of_nonneg_of_le_pi ha (angle_le_pi _ _) h
  rw [cos_angle,unit_norm x.2,unit_norm y.2,one_mul,div_one] at he
  linarith

theorem separated (hv : ∀ v ∈ V, ‖v‖ = 1) (ha : (ground V s).Nonempty)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : s+r ≤ π)
    (x : S) (hx : x ∉ ground V (s+r)) : √(2-2*cos r) ≤ (distance ha).val x := by
  by_contra! h
  obtain ⟨y,hy,hd⟩ := (infDist_lt_iff ha).mp h
  obtain ⟨_,v,hv',he⟩ := (show y.val ∈ caps V s from hy)
  have he' : angle y.val v ≤ s := by
    by_contra! hh'
    have hk := cos_lt_cos_of_nonneg_of_le_pi hs (angle_le_pi _ _) hh'
    rw [cos_angle,unit_norm y.2,hv _ hv',one_mul,div_one] at hk
    exact hk.not_ge he
  have hk := (angle_le_angle_add_angle x.val y.val v).trans
    (add_le_add (angular_step x y hr (by linarith) hd) he')
  rw [add_comm r s] at hk
  have ht' := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg ..) hh hk
  rw [cos_angle,unit_norm x.2,hv _ hv',one_mul,div_one] at ht'
  exact hx ⟨x.2,v,hv',ht'⟩

end Liu.Link.Symmetrize

/-! ## SphereGrowth — Spherical isoperimetric differential inequality for finite unions of equal caps -/
namespace Liu.Link.Symmetrize
open Oler Oler.Rays MeasureTheory Real Metric Finset Filter Module Flux Layers
local instance : IsProbabilityMeasure angular := angular_prob
local instance : IsProbabilityMeasure surface := surface_prob
local instance : CompactSpace S := Symmetrize.compact
variable {x y z n : S} {v w : Space} {r s t : ℝ}


variable {V : Finset Space}

/-- Lower area bound for small positive angular expansions. The two strict comparisons cost r² in total. -/
theorem expansion (hv : ∀ v ∈ V, ‖v‖ = 1) (hs : 0 ≤ s)
    (ha : 0 < capArea V s) (hb : capArea V s < 4*π)
    (hr : 0 < r) (hr' : r < 1) (hh : s+r ≤ π)
    (hl : r^2 < beta (capArea V s)) (hu : beta (capArea V s) + r < π) :
    Layers.grow (r-r^2) (capArea V s) ≤ capArea V (s+r) := by
  let b := beta (capArea V s)
  let c := b-r^2/2
  let d := b+(r-r^2)
  have hn : (ground V s).Nonempty := by
    by_contra! h
    rw [ground_area,h,measureReal_empty,mul_zero] at ha
    exact ha.false
  have hA : (1-cos c)/2 < surface.real (ground V s) := by
    have hl' : 0 ≤ c := by unfold c b;linarith [sq_nonneg r]
    have hm : c < b := by unfold c;nlinarith
    have he := cos_lt_cos_of_nonneg_of_le_pi hl' (show b ≤ π from arccos_le_pi _) hm
    unfold b at he
    rw [beta_cos ha.le hb.le,ground_area,show 4*π*surface.real (ground V s)/(2*π) =
        2*surface.real (ground V s) by field_simp;ring] at he
    linarith
  have hd : dist (orbit c) (orbit d) < √(2-2*cos r) := by
    apply (lt_sqrt dist_nonneg).mpr
    rw [arc_dist]
    have hc : 0 ≤ d-c := by unfold d c;nlinarith
    have ht' : d-c < r := by unfold d c;nlinarith
    linarith only [cos_lt_cos_of_nonneg_of_le_pi hc (show r ≤ π by linarith) ht']
  have hk := squeeze (distance hn) (ground_meas V s) (ground_meas V (s+r))
    (fun _ hx => infDist_zero_of_mem hx) (separated hv hn hs hr.le hh) hA hd
  rw [Layers.grow,min_eq_right (by linarith [sq_nonneg r]),ground_area V (s+r)]
  unfold d b at hk
  linarith only [mul_le_mul_of_nonneg_left hk pi_pos.le]

theorem isoperimetry : Isoperimetry := by
  constructor
  intro V s hv hs hs' hb
  have hd := (Meridian.smooth V hv).2 s ⟨hs,hs'⟩
  refine ⟨_,hd,?_⟩
  rcases (area_nn V s).eq_or_lt with ha|ha
  · rw [← ha,circle,zero_mul,sqrt_zero,← hd.deriv,(Meridian.at_angle hv ⟨hs,hs'⟩).deriv]
    have hh := sin_nonneg_of_nonneg_of_le_pi hs.le (by linarith [pi_pos])
    unfold Meridian.density Meridian.width;positivity
  have hlo : 0 < beta (capArea V s) := arccos_pos.mpr (by
    linarith [div_pos ha (show 0 < 2*π by positivity)])
  have hup : beta (capArea V s) < π := arccos_lt_pi.mpr (by
    have h : capArea V s/(2*π) < 2 := by rw [div_lt_iff₀ (by positivity)];linarith
    linarith)
  have hx : HasDerivAt (fun r => capArea V (s+r)) (perimeter V s) 0 := by
    have hh := (hasDerivAt_id' (0:ℝ)).const_add s
    have h : HasDerivAt (capArea V) (perimeter V s) (s+0) := by simpa using hd
    simpa [Function.comp_def] using h.comp 0 hh
  apply le_of_tendsto_of_tendsto
    (ArcTube.grow_derivative ha hb).tendsto_slope_zero_right hx.tendsto_slope_zero_right
  have hh₁ : ∀ᶠ r : ℝ in 𝓝 0, r^2 < beta (capArea V s) :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simpa using hlo))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh₁,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hup))] with r hr hl hr' hu
  change 0 < r at hr
  change r < π - beta (capArea V s) at hu
  change r < 1 at hr'
  simp only [smul_eq_mul,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero,
    ArcTube.grow_zero ha.le hb.le,add_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (expansion hv hs.le ha hb hr hr' (by linarith [pi_gt_three]) hl (by linarith)) le_rfl)
    (by positivity)

end Liu.Link.Symmetrize
