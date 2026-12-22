module

public import Packing.Bisection
public import Packing.Shares

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace

/-! ## Shell — Shell volume comparison with a circumscribed ball by a distance-nondecreasing map -/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

theorem expand_volume {U V : Set Space} (f : Space → Space) (hs : Set.MapsTo f U V)
    (hf : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ dist (f x) (f y)) : volume U ≤ volume V := by
  let g := Function.invFunOn f U
  have hl : LipschitzOnWith 1 g (f '' U) := by
    apply LipschitzOnWith.mk_one
    intro x hx y hy
    obtain ⟨hx',ex⟩ := Function.invFunOn_pos hx
    obtain ⟨hy',ey⟩ := Function.invFunOn_pos hy
    simpa only [ex,ey] using hf _ hx' _ hy'
  have hsub : U ⊆ g '' (f '' U) := by
    intro x hx
    have hh : f x ∈ f '' U := Set.mem_image_of_mem f hx
    obtain ⟨hx',ex⟩ := Function.invFunOn_pos hh
    exact ⟨f x,hh,dist_le_zero.mp (by simpa only [ex,dist_self] using hf _ hx' _ hx)⟩
  let m : Measure Space := μH[Module.finrank ℝ Space]
  have h := hl.hausdorffMeasure_image_le
    (show (0:ℝ) ≤ Module.finrank ℝ Space by positivity)
  rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at h
  have he : m U ≤ m V := (measure_mono hsub).trans (h.trans (measure_mono hs.image_subset))
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure Space) m]
  exact mul_le_mul_right he _

def shell (K : Set Space) (t : ℝ) := (K + closedBall 0 t) \ K

namespace Shell
variable {K : Set Space} {x y p q c u v : Space} {s t a b : ℝ}

theorem norm_diff (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • u - b • v‖^2 = (a-b)^2 + a*b*‖u-v‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,hu,hv,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  ring

theorem gap (p q : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    dist (p+a • u) (q+b • v)^2 = dist p q^2 + (a-b)^2 + a*b*‖u-v‖^2 +
      2*a*⟪p-q,u⟫ + 2*b*⟪q-p,v⟫ := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,norm_add_sq_real,norm_diff hu hv,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,← neg_sub p q,inner_neg_left]
  ring

structure Lift (K : Set Space) (c : Space) (t : ℝ) (x z : Space) where
  p : Space
  u : Space
  v : Space
  s : ℝ
  a : ℝ
  hp : p ∈ K
  unit : ‖u‖ = 1
  out : ‖v‖ = 1
  support : ∀ y ∈ K, 0 ≤ ⟪p-y,u⟫
  pos : 0 < s
  small : s ≤ t
  far : t ≤ a
  start : x = p+s • u
  mid : p+a • u = c+(R+t) • v
  finish : z = c+(R+t+s) • v

theorem Lift.compare {z w : Space} (l : Lift K c t x z) (m : Lift K c t y w) :
    dist x y ≤ dist z w := by
  have hs := l.pos
  have hr := m.pos
  have ht : 0 < t := hs.trans_le l.small
  have hR : 0 ≤ R := by unfold R; linarith [rho_bounds.1]
  have hl := l.small.trans l.far
  have hm := m.small.trans m.far
  have h₁ := mul_le_mul_of_nonneg_right hl (l.support m.p m.hp)
  have h₂ := mul_le_mul_of_nonneg_right hm (m.support l.p l.hp)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul hl hm hr.le (ht.le.trans l.far)) (sq_nonneg (‖l.u-m.u‖))
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul (show R+t ≤ R+t+l.s from le_add_of_nonneg_right hs.le) (show R+t ≤ R+t+m.s from le_add_of_nonneg_right hr.le)
      (show 0 ≤ R+t by positivity) (by positivity)) (sq_nonneg (‖l.v-m.v‖))
  have h := gap l.p m.p l.unit m.unit l.a m.a
  rw [l.mid,m.mid,gap _ _ l.out m.out,dist_self,sub_self,sub_self,inner_zero_left,inner_zero_left] at h
  apply le_of_sq_le_sq _ dist_nonneg
  conv_lhs => rw [l.start,m.start]
  conv_rhs => rw [l.finish,m.finish]
  rw [gap _ _ l.unit m.unit,gap _ _ l.out m.out,
    sub_self,inner_zero_left,inner_zero_left,dist_self]
  linarith only [h₁,h₂,h₃,h₄,h,sq_nonneg (l.a-m.a)]

theorem rad (c : Space) (hu : ‖u‖ = 1) (ha : 0 ≤ a) : dist (c+a • u) c = a := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg ha]

theorem create (hk : IsCompact K) (hv : Convex ℝ K) (hs : K ⊆ closedBall c R)
    (hx : x ∈ shell K t) : ∃ z, Nonempty (Lift K c t x z) := by
  obtain ⟨q,hq,y,hy,e⟩ := Set.mem_add.mp hx.1
  obtain ⟨p,hp,h⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨q,hq⟩) hk.isComplete hv x
  let s := ‖x-p‖
  have h₀ : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hx.2 (he ▸ hp)))
  have h₁ : s ≤ t := by
    unfold s
    rw [h]
    apply ciInf_le_of_le (show BddBelow (Set.range fun v : K => ‖x-v.val‖) from ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩) (⟨q,hq⟩ : K)
    simpa [← e,mem_closedBall] using hy
  let u := Rays.direction (x-p)
  have hu : ‖u‖ = 1 := by
    simpa [Rays.unit,mem_sphere] using Rays.unit_mem (norm_pos_iff.mp h₀)
  have he : x = p+s • u := by unfold s u; rw [Rays.radial_id]; abel
  have ht := h₀.trans_le h₁
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  have hh := mem_closedBall.mp (hs hp)
  let f := fun a : ℝ => dist (p+a • u) c
  have he₁ : f t ≤ R+t := by
    unfold f
    linarith [rad p hu ht.le,dist_triangle (p+t • u) p c]
  have he₂ : R+t ≤ f (2*R+t) := by
    unfold f
    linarith [rad p hu (show 0 ≤ 2*R+t by positivity),
      dist_triangle (p+(2*R+t) • u) c p,dist_comm p c]
  obtain ⟨a,ha,hf⟩ := intermediate_value_Icc (f := f) (show t ≤ 2*R+t by linarith)
    (by unfold f; fun_prop) (show R+t ∈ Set.Icc _ _ from ⟨he₁,he₂⟩)
  let v := Rays.direction (p+a • u-c)
  change dist (p+a • u) c = R+t at hf
  rw [dist_eq_norm] at hf
  have hv' : ‖v‖ = 1 := by
    simpa [Rays.unit,mem_sphere] using Rays.unit_mem (norm_pos_iff.mp (hf.symm ▸ add_pos hr ht :
      0 < ‖p+a • u-c‖))
  refine ⟨_,⟨⟨p,u,v,s,a,hp,hu,hv',?_,h₀,h₁,ha.1,he,?_,rfl⟩⟩⟩
  · intro w hw
    have hn := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp h w hw
    unfold u Rays.direction
    rw [real_inner_smul_right,← neg_sub w p,inner_neg_left,real_inner_comm]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hn)
  · unfold v
    rw [← hf,Rays.radial_id]; abel

theorem bound (hk : IsCompact K) (hv : Convex ℝ K) (hs : K ⊆ closedBall c R)
    (ht : 0 < t) :
    volume.real (shell K t) ≤ 4*π/3*((R+2*t)^3-(R+t)^3) := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  choose! f hf using (fun x (hx : x ∈ shell K t) => create hk hv hs hx)
  have h : Set.MapsTo f (shell K t) (closedBall c (R+2*t) \ closedBall c (R+t)) := by
    intro x hx
    obtain ⟨l⟩ := hf x hx
    rw [Set.mem_sdiff,mem_closedBall,mem_closedBall,l.finish,
      rad c l.out (by linarith [l.pos])]
    constructor <;> linarith [l.pos,l.small]
  have he := ENNReal.toReal_mono
    (measure_ne_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne)
    (expand_volume f h (fun x hx y hy => (hf x hx).some.compare (hf y hy).some))
  rw [← measureReal_def,← measureReal_def,measureReal_sdiff (closedBall_subset_closedBall
    (by linarith)) measurableSet_closedBall measure_closedBall_lt_top.ne,
    ball_volume _ (by positivity),ball_volume _ (by positivity),← mul_sub] at he
  exact he

end Shell
end Liu.Link.Cells

/-! ## Annulus — Thin shells near deep sites and their first-order limits -/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

open Rays Power
local instance : IsProbabilityMeasure angular := angular_prob
variable {p x : Space} {X : Finset Space} {t : ℝ}

def allowed (X : Finset Space) (p : Space) (t : ℝ) :=
  unit ∩ {v | ∀ q ∈ X, R-3*t ≤ dist (onSphere p R v) q}

theorem measurable_allowed (X : Finset Space) (p : Space) (t : ℝ) :
    MeasurableSet (allowed X p t) := by
  apply unit_meas.inter
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by unfold onSphere; fun_prop)).measurableSet

theorem allowed_limit (X : Finset Space) (p : Space) :
    Tendsto (fun t => angular.real (allowed X p t)) (𝓝[>] 0) (𝓝 (angular.real (sky X p))) := by
  have hh : (⋂ t > (0:ℝ), allowed X p t) = sky X p := by
    ext v
    rw [Set.mem_iInter₂]
    constructor
    · intro h
      have hu := (h 1 one_pos).1
      refine ⟨hu,?_,?_⟩
      · rw [mem_sphere,onSphere,dist_eq_norm,add_sub_cancel_right,norm_smul,
          Real.norm_eq_abs,abs_of_pos Rpos,show ‖v‖ = 1 by simpa [unit,mem_sphere] using hu,mul_one]
      intro q hq
      by_contra! hn
      have he := (h ((R-dist (onSphere p R v) q)/4) (by linarith)).2 q hq
      linarith
    · intro h t ht
      exact ⟨h.1,fun q hq => le_trans (by linarith) (h.2.2 q hq)⟩
  have ht := tendsto_measure_biInter_gt (μ := angular) (s := allowed X p) (a := 0)
    (fun r _ => (measurable_allowed _ _ r).nullMeasurableSet)
    (fun i j _ hij _ h => ⟨h.1,fun q hq => le_trans (by linarith) (h.2 q hq)⟩)
    ⟨1,one_pos,measure_ne_top _ _⟩
  rw [hh] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

def sectorBall (p : Space) (S : Set Space) (r : ℝ) :=
  {z : Space | direction (z-p) ∈ S} ∩ ball p r

theorem sector_volume {r : ℝ} (hr : 0 < r) {S : Set Space} (hs : MeasurableSet S) :
    volume.real (sectorBall p S r) = 4*π/3*r^3*angular.real S := by
  have he : (fun x => x+p) ⁻¹' sectorBall p S r =
      r • (direction ⁻¹' S ∩ ball (0:Space) 1) := by
    ext x
    change x+p ∈ sectorBall p S r ↔ _
    simp only [sectorBall,Set.mem_inter_iff,Set.mem_ofPred_eq,mem_ball,dist_eq_norm,
      add_sub_cancel_right]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨r⁻¹ • x,⟨?_,?_⟩,smul_inv_smul₀ hr.ne' x⟩
      · change direction _ ∈ S
        rwa [direction_smul _ (inv_pos.mpr hr)]
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
        inv_mul_lt_iff₀ hr,mul_one]
      exact h'
    rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    rw [direction_smul _ hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact ⟨hy,(mul_lt_mul_of_pos_left (show ‖y‖ < 1 by simpa [mem_ball] using hy') hr).trans_eq
        (mul_one r)⟩
  rw [measureReal_def,← measure_preimage_add_right volume p,he,Measure.addHaar_smul_of_nonneg _
    hr.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    angular_real hs,measureReal_def]
  field_simp

def band (X : Finset Space) (p : Space) (t : ℝ) :=
  (sectorBall p (allowed X p t) (R+t) \ sectorBall p (allowed X p t) (R-t)) ∪ sphere p (R+t)

theorem in_band (_ht : 0 < t) (hu : t < R) (hl : R-t ≤ dist x p)
    (hh : dist x p ≤ R+t) (h : ∀ q ∈ X, R-2*t ≤ dist x q) : x ∈ band X p t := by
  rcases hh.eq_or_lt with he|he
  · exact Or.inr (mem_sphere.mpr he)
  have hp : x-p ≠ 0 := norm_pos_iff.mp (by rw [← dist_eq_norm]; linarith)
  have he' : dist (onSphere p R (direction (x-p))) x ≤ t := by
    have hr : ‖direction (x-p)‖ = 1 := by simpa [unit,mem_sphere] using unit_mem hp
    have h₀ : R • direction (x-p) + p - x = (R-‖x-p‖) • direction (x-p) := by
      rw [sub_smul,radial_id]; abel
    rw [onSphere,dist_eq_norm,h₀,norm_smul,hr,mul_one,Real.norm_eq_abs,← dist_eq_norm,abs_le]
    constructor <;> linarith
  refine Or.inl ⟨⟨⟨unit_mem hp,fun q hq => ?_⟩,mem_ball.mpr he⟩,fun h => hl.not_gt (mem_ball.mp h.2)⟩
  linarith [h q hq,dist_triangle x (onSphere p R (direction (x-p))) q,
    dist_comm x (onSphere p R (direction (x-p)))]

theorem band_finite (X : Finset Space) (p : Space) (t : ℝ) : volume (band X p t) ≠ ⊤ :=
  measure_union_ne_top (measure_ne_top_of_subset
    (Set.sdiff_subset.trans Set.inter_subset_right) measure_ball_lt_top.ne)
    (by rw [volume.addHaar_sphere]; exact ENNReal.zero_ne_top)

theorem band_volume (ht : 0 < t) (hu : t < R) :
    volume.real (band X p t) = 4*π/3*((R+t)^3-(R-t)^3)*angular.real (allowed X p t) := by
  have hs : MeasurableSet (sectorBall p (allowed X p t) (R-t)) :=
    ((direction_meas.comp (measurable_id.sub measurable_const)) (measurable_allowed _ _ _)).inter
      measurableSet_ball
  have hsub : sectorBall p (allowed X p t) (R-t) ⊆ sectorBall p (allowed X p t) (R+t) :=
    Set.inter_subset_inter (Set.Subset.refl _) (ball_subset_ball (by linarith))
  have he (U : Set Space) : volume (U ∪ sphere p (R+t)) = volume U := by
    refine le_antisymm ?_ (measure_mono Set.subset_union_left)
    exact (measure_union_le _ _).trans (by rw [volume.addHaar_sphere,add_zero])
  rw [band,measureReal_def,he,
    ← measureReal_def,measureReal_sdiff hsub hs (measure_ne_top_of_subset Set.inter_subset_right
      measure_ball_lt_top.ne),sector_volume (by linarith) (measurable_allowed ..),
    sector_volume (by linarith) (measurable_allowed ..)]
  ring

theorem band_limit (i : Fin X.card) :
    Tendsto (fun t => volume.real (band X (site X i) t)/t) (𝓝[>] 0) (𝓝 (2*exposedArea X i)) := by
  have he : Tendsto (fun t : ℝ => 4*π/3*(6*R^2+2*t^2)) (𝓝[>] 0) (𝓝 (2*(4*π*R^2))) := by
    have hc : Continuous (fun t : ℝ => 4*π/3*(6*R^2+2*t^2)) := by fun_prop
    convert (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto using 2
    ring
  rw [Sector.patch_eq,Power.surface_area (site_mem i),← mul_assoc]
  apply (he.mul (allowed_limit _ _)).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Rpos)] with t ht hu
  change 0 < t at ht
  rw [band_volume ht hu]
  field_simp
  ring

end Liu.Link.Cells

/-! ## TwoLayers — Comparison of two layers at finite thickness -/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {X : Finset Space} {t : ℝ} {K : Set Space}

def inner (K : Set Space) (t : ℝ) := {x ∈ K | ∀ z ∈ closedBall (0:Space) t, x+z ∈ K}
def strip (K : Set Space) (t : ℝ) := K \ inner K t
def both (X : Finset Space) (t : ℝ) :=
  strip (group (deep X)) t ∪ shell (group (deep X ∪ near X)) t

theorem inner_compact (hk : IsCompact K) (t : ℝ) : IsCompact (inner K t) := by
  change IsCompact (K ∩ {x | ∀ z ∈ closedBall (0:Space) t, x+z ∈ K})
  apply hk.inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ => hk.isClosed.preimage (by fun_prop)

theorem inner_add (K : Set Space) (t : ℝ) : inner K t + closedBall 0 t ⊆ K := by
  rintro _ ⟨p,hp,z,hz,rfl⟩
  exact hp.2 z hz

theorem shell_finite (hk : IsCompact K) (t : ℝ) : volume (shell K t) ≠ ⊤ :=
  measure_ne_top_of_subset Set.sdiff_subset (hk.add (isCompact_closedBall _ _)).measure_lt_top.ne

theorem separate (X : Finset Space) (t : ℝ) :
    volume.real (both X t) = volume.real (strip (group (deep X)) t) +
      volume.real (shell (group (deep X ∪ near X)) t) := by
  let Y := group (deep X ∪ near X)
  have hc : IsCompact Y := group_compact _
  refine measureReal_union ?_ ((hc.add (isCompact_closedBall _ _)).measurableSet.diff
    hc.measurableSet) (measure_ne_top_of_subset Set.sdiff_subset (group_compact _).measure_lt_top.ne)
    (shell_finite hc t)
  rw [group_union]
  exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (Or.inl hx.1)

theorem interface_null (X : Finset Space) : volume (group (deep X) ∩ group (near X)) = 0 := by
  rw [group,Set.iUnion_inter]
  refine measure_iUnion_null fun i => ?_
  rw [Set.iUnion_inter]
  refine measure_iUnion_null fun hi => ?_
  rw [group,Set.inter_iUnion]
  refine measure_iUnion_null fun j => ?_
  rw [Set.inter_iUnion]
  exact measure_iUnion_null fun hj => disjoint_volume (fun he => (mem_filter.mp hj).2.1 (he ▸ hi))

theorem by_near {x y : Space} (hn : x ∉ group (near X)) (hy : y ∈ group (near X))
    (hd : dist x y ≤ t) : x ∈ ⋃ i ∈ near X, shell (cell X (site X i)) t := by
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hy
  exact Set.mem_iUnion₂.mpr ⟨i,hi,⟨y,h,x-y,by simpa [mem_closedBall,dist_eq_norm] using hd,
    by abel⟩,fun hx => hn (singleton_sub hi hx)⟩

theorem layer_cover (ht : 0 < t) (hu : t < R) :
    both X t ⊆ ((⋃ i ∈ deep X, band X (site X i) t) ∪
      (⋃ i ∈ near X, shell (cell X (site X i)) t)) ∪ (group (deep X) ∩ group (near X)) := by
  intro x hx
  rcases hx with h|h
  · by_cases hn : x ∈ group (near X)
    · exact Or.inr ⟨h.1,hn⟩
    left
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp h.1
    by_cases hl : R-t ≤ dist x (site X i)
    · have hd := mem_closedBall.mp hp.1
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,in_band ht hu hl (by linarith)
        (fun q hq => by linarith [hp.2 q hq])⟩)
    have he : ¬ ∀ z ∈ closedBall (0:Space) t, x+z ∈ group (deep X) := fun hh => h.2 ⟨h.1,hh⟩
    push Not at he
    obtain ⟨z,hz,hout⟩ := he
    have hz' : dist (x+z) x ≤ t := by simpa [dist_eq_norm,mem_closedBall] using hz
    have hh := interior_subset (near_interior (x := x+z) hi
      (by linarith [dist_triangle (x+z) x (site X i)]))
    rw [group_union] at hh
    exact Or.inr (by_near hn (hh.resolve_left hout) (by rwa [dist_comm]))
  · rw [group_union] at h
    obtain ⟨y,hy,z,hz,he⟩ := Set.mem_add.mp h.1
    have hd : dist x y ≤ t := by simpa [← he,mem_closedBall,dist_eq_norm] using hz
    left
    rcases hy with hy|hy
    · obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hy
      have hl : R ≤ dist x (site X i) := by
        apply le_of_not_gt
        intro hl
        have hh := interior_subset (near_interior hi hl)
        rw [group_union] at hh
        exact h.2 hh
      have hh := mem_closedBall.mp hp.1
      refine Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,in_band ht hu (by linarith)
        (by linarith [dist_triangle x y (site X i)]) ?_⟩)
      intro q hq
      linarith [hp.2 q hq,dist_triangle x y (site X i),dist_triangle y x q,dist_comm x y]
    exact Or.inr (by_near (fun hx => h.2 (Or.inr hx)) hy hd)

def rate (t : ℝ) := 4*π/3*(3*R^2+9*R*t+7*t^2)

theorem two_upper (ht : 0 < t) (hu : t < R) :
    volume.real (both X t)/t ≤ (∑ i ∈ deep X, volume.real (band X (site X i) t)/t) +
      (near X).card * rate t := by
  let S := ⋃ i ∈ deep X, band X (site X i) t
  let U := ⋃ i ∈ near X, shell (cell X (site X i)) t
  let E := group (deep X) ∩ group (near X)
  have hz : volume E = 0 := interface_null X
  have hs : volume S ≠ ⊤ := (measure_biUnion_lt_top (deep X).finite_toSet
    (fun _ _ => lt_top_iff_ne_top.mpr (band_finite _ _ _))).ne
  have hu' : volume U ≠ ⊤ := (measure_biUnion_lt_top (near X).finite_toSet
    (fun _ _ => lt_top_iff_ne_top.mpr (shell_finite (cell_compact _ _) _))).ne
  have he := (measureReal_mono (μ := volume) (layer_cover (X := X) ht hu)
    (measure_union_ne_top (measure_union_ne_top hs hu') (by rw [hz]; exact ENNReal.zero_ne_top))).trans
    (measureReal_union_le _ _)
  have hz' : volume.real E = 0 := by rw [measureReal_def,hz,ENNReal.toReal_zero]
  have h₁ : volume.real (both X t) ≤ volume.real S + volume.real U := by
    apply he.trans
    rw [hz',add_zero]
    exact measureReal_union_le S U
  have h₂ : volume.real U ≤ (near X).card * (rate t * t) := by
    apply le_trans (measureReal_biUnion_finset_le _ _)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    exact (Shell.bound (cell_compact _ _) (cell_convex _ _) Set.inter_subset_left ht).trans_eq
      (by unfold rate; ring)
  rw [← sum_div,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne',mul_assoc]
  exact h₁.trans (add_le_add (measureReal_biUnion_finset_le _ _) h₂)

end Liu.Link.Cells

/-! ## Isoperimetry — Section 12.2 without a general isoperimetric theorem -/
namespace Liu.Link.Cells
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {X : Finset Space} {K : Set Space} {x k t : ℝ}

theorem inflate (hk : IsCompact K) (hn : K.Nonempty)
    (hx : 0 ≤ x) (he : x^3 = volume.real K) (hp : 0 ≤ k) (hc : k^3 = 4*π/3) (ht : 0 < t) :
    (x+k*t)^3 ≤ volume.real (K + closedBall 0 t) := by
  simpa only [one_mul] using BM.compact_sum hk (isCompact_closedBall (0:Space) t) hn
    ⟨_,mem_closedBall_self ht.le⟩ hx (mul_nonneg hp ht.le) zero_le_one
    (by rw [one_mul,he]) (by rw [one_mul,mul_pow,hc,ball_volume _ ht.le])

theorem inner_bound (hk : IsCompact K)
    (hx : 0 ≤ x) (he : x^3 = volume.real K) (hp : 0 ≤ k) (hc : k^3 = 4*π/3)
    (ht : 0 < t) (hu : k*t ≤ x) :
    x^3 - (x-k*t)^3 ≤ volume.real (strip K t) := by
  have hi := inner_compact hk t
  rw [strip,measureReal_sdiff (show inner K t ⊆ K from fun _ h => h.1)
    hi.measurableSet hk.measure_lt_top.ne,← he]
  apply sub_le_sub_left
  rcases (inner K t).eq_empty_or_nonempty with hz|hn
  · rw [hz,measureReal_empty]
    exact pow_nonneg (sub_nonneg.mpr hu) _
  obtain ⟨hy,hy'⟩ := B.cubeRoot_spec (measureReal_nonneg (μ := volume) (s := inner K t))
  have hh := (inflate hi hn hy hy' hp hc ht).trans
    (measureReal_mono (inner_add K t) hk.measure_lt_top.ne)
  rw [← he] at hh
  have hl := (pow_le_pow_iff_left₀ (add_nonneg hy (mul_nonneg hp ht.le)) hx
    (by decide : 3 ≠ 0)).mp hh
  exact hy'.symm.le.trans (pow_le_pow_left₀ hy (le_sub_iff_add_le.mpr hl) 3)

theorem outer_bound (hk : IsCompact K) (hn : K.Nonempty)
    (hx : 0 ≤ x) (he : x^3 = volume.real K) (hp : 0 ≤ k) (hc : k^3 = 4*π/3) (ht : 0 < t) :
    (x+k*t)^3 - x^3 ≤ volume.real (shell K t) := by
  have hs : K ⊆ K + closedBall (0:Space) t :=
    fun p h => ⟨p,h,0,mem_closedBall_self ht.le,add_zero p⟩
  rw [shell,measureReal_sdiff hs hk.measurableSet (hk.add
    (isCompact_closedBall _ _)).measure_lt_top.ne,← he]
  exact sub_le_sub (inflate hk hn hx he hp hc ht) le_rfl

theorem constant (_hx : 0 ≤ x) (hp : 0 ≤ k) (hc : k^3 = 4*π/3)
    {n : ℕ} (hv : (n:ℝ)*(0.22*π) ≤ x^3) : 1.2*π*(B.s n)^2 ≤ 3*k*x^2 := by
  have hs : (B.s n)^3 = (n:ℝ) := (B.cubeRoot_spec (by positivity)).2
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  have hh : 0 ≤ π*(x^3)^2 := by positivity
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2) pi_pos.le
  rw [mul_pow (3*k) (x^2),mul_pow (3:ℝ) k,hc]
  rw [← hs] at h
  linarith only [h,hh]

theorem area_comparison {y : ℝ} (hne : (group (deep X ∪ near X)).Nonempty)
    (hx : 0 < x) (he : x^3 = volume.real (group (deep X)))
    (hy : 0 ≤ y) (hf : y^3 = volume.real (group (deep X ∪ near X)))
    (hp : 0 ≤ k) (hc : k^3 = 4*π/3) :
    3*k*x^2 + 3*k*y^2 ≤ 2*(∑ i ∈ deep X, exposedArea X i) + (near X).card*(2*π) := by
  let f := fun t : ℝ => 3*k*x^2 - 3*x*k^2*t + k^3*t^2 +
    (3*k*y^2 + 3*y*k^2*t + k^3*t^2)
  have h₁ : Tendsto f (𝓝[>] 0) (𝓝 (3*k*x^2 + 3*k*y^2)) := by
    have hh : Continuous f := by unfold f; fun_prop
    simpa [f] using (hh.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  have h₂ : Tendsto rate (𝓝[>] 0) (𝓝 (2*π)) := by
    have hh : Continuous rate := by unfold rate; fun_prop
    have h₀ : rate 0 = 2*π := by unfold rate; rw [R_sq]; ring
    rw [← h₀]
    exact hh.continuousWithinAt.tendsto
  have h₃ := tendsto_finsetSum (deep X) (fun i _ => band_limit (X := X) i)
  rw [← mul_sum] at h₃
  have hl : Tendsto (fun t : ℝ => k*t) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => k*t) := by fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto
  apply le_of_tendsto_of_tendsto h₁ (h₃.add (h₂.const_mul _))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Power.Rpos),
    hl.eventually_lt_const hx] with t ht hu hv
  refine le_trans ?_ (two_upper (X := X) ht hu)
  change 0 < t at ht
  rw [le_div_iff₀ ht,separate]
  refine le_trans ?_ (add_le_add (inner_bound (group_compact _) hx.le he hp hc ht hv.le)
    (outer_bound (group_compact _) hne hy hf hp hc ht))
  unfold f
  exact le_of_eq (by ring)

/-- Site counts and exposed areas of Section 12.2 independently of Cells.Iso. -/
theorem two_layers (hx : UnitSet X) (hw : WeightedKissing) (hd : (deep X).Nonempty) :
    1.2*(B.s (deep X).card)^2 ≤ ((near X).card:ℝ) + (∑ i ∈ deep X, exposedArea X i)/π := by
  have hv := group_volume hx hw (deep X)
  have ht : 0 < volume.real (group (deep X)) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hd)) (by positivity)) hv
  have hs : group (deep X) ⊆ group (deep X ∪ near X) := by rw [group_union]; exact Set.subset_union_left
  have hv' := measureReal_mono (μ := volume) hs (group_compact _).measure_lt_top.ne
  have hn : (group (deep X ∪ near X)).Nonempty := by
    by_contra! he
    rw [he,measureReal_empty] at hv'
    exact ht.not_ge hv'
  obtain ⟨ha,he⟩ := B.cubeRoot_spec ht.le
  obtain ⟨hb,hf⟩ := B.cubeRoot_spec (ht.le.trans hv')
  obtain ⟨hp,hc⟩ := B.cubeRoot_spec (show (0:ℝ) ≤ 4*π/3 by positivity)
  have ha' := ha.lt_of_ne (by intro h; rw [← h,zero_pow (by decide : 3 ≠ 0)] at he; exact ht.ne he)
  have h := area_comparison hn ha' he hb hf hp hc
  have h₁ := constant ha hp hc (hv.trans_eq he.symm)
  have h₂ := constant hb hp hc ((hv.trans hv').trans_eq hf.symm)
  rw [← sub_le_iff_le_add',le_div_iff₀ pi_pos]
  linarith only [h,h₁,h₂]

end Liu.Link.Cells
