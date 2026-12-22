module

public import Packing.LensBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace

/-! ## CapNet — Compactness gives a finite net for each strictly smaller closed disk in Section 11 -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

def disk (a : Space) (s : ℝ) := unit ∩ {u : Space | cos s ≤ ⟪u,a⟫}

theorem unit_norm {a : Space} (ha : a ∈ unit) : ‖a‖ = 1 := by
  simpa [unit,mem_sphere] using ha

theorem disk_center (ha : ‖a‖ = 1) (s : ℝ) : a ∈ disk a s :=
  ⟨by simpa [unit,mem_sphere] using ha,by
    change cos s ≤ ⟪a,a⟫
    simpa [real_inner_self_eq_norm_sq,ha] using cos_le_one s⟩

theorem disk_closed (a : Space) (s : ℝ) : IsClosed (disk a s) :=
  isClosed_sphere.inter (isClosed_le continuous_const (by fun_prop))

theorem disk_compact (a : Space) (s : ℝ) : IsCompact (disk a s) :=
  (isCompact_sphere (0:Space) 1).of_isClosed_subset (disk_closed a s) Set.inter_subset_left

/-- A tangent unit vector gives a spherical distance below the open-cover radius. -/
theorem disk_open_cover (ha : ‖a‖ = 1) (hr : 0 < r) (hu : r ≤ π/3)
    (hα : α ≤ π/6) (hs : 0 < s) (hs' : s < α) (hx : u ∈ disk a (r+s)) :
    ∃ v ∈ disk a α, cos r < ⟪u,v⟫ := by
  have hn := unit_norm hx.1
  have he := abs_le.mp (show |⟪u,a⟫| ≤ 1 by simpa [ha,hn] using abs_real_inner_le_norm u a)
  let d := arccos ⟪u,a⟫
  have hd : cos d = ⟪u,a⟫ := cos_arccos he.1 he.2
  have hd' : d ≤ r+s := by
    have h := arccos_le_arccos (show cos (r+s) ≤ ⟪u,a⟫ from hx.2)
    rwa [arccos_cos (by linarith) (by linarith [pi_pos])] at h
  let t := (s+α)/2
  have ht : s < t := by unfold t; linarith
  have ht' : t < α := by unfold t; linarith
  by_cases hc : d ≤ t
  · refine ⟨u,⟨hx.1,?_⟩,?_⟩
    · change cos α ≤ ⟪u,a⟫
      rw [← hd]
      exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) (by linarith)
    rw [real_inner_self_eq_norm_sq,hn,one_pow]
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos]) hr
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < d by linarith) (by linarith [pi_pos])
  let e := (sin d)⁻¹ • (u - cos d • a)
  have hn' : ‖u - cos d • a‖ = sin d := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [norm_sub_sq_real,hn,norm_smul,Real.norm_eq_abs,ha,mul_one,sq_abs,
      real_inner_smul_right,← hd]
    linarith [sin_sq_add_cos_sq d]
  have hen : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hn',
      inv_mul_cancel₀ hp.ne']
  have hea : ⟪e,a⟫ = 0 := by
    simp [e,inner_sub_left,real_inner_smul_left,ha,← hd]
  have heu : ⟪u,e⟫ = sin d := by
    unfold e
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,← hd,show 1^2 - cos d * cos d = sin d * sin d by linarith [sin_sq_add_cos_sq d],
      inv_mul_cancel_left₀ hp.ne']
  refine ⟨cos t • a + sin t • e,⟨?_,?_⟩,?_⟩
  · simp only [unit,mem_sphere,dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,ha,hen,
      mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm,hea]
    linarith [sin_sq_add_cos_sq t]
  · change cos α ≤ ⟪_,a⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      ha,hea]
    linarith [cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ t by linarith)
      (show α ≤ π by linarith [pi_pos]) ht'.le]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← hd,heu,
    mul_comm (cos t),mul_comm (sin t),← cos_sub]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)

theorem finite_net (ha : ‖a‖ = 1) (hr : 0 < r) (hu : r ≤ π/3)
    (hα : α ≤ π/6) (hs : 0 < s) (hs' : s < α) :
    ∃ W : Finset Space, ↑W ⊆ disk a α ∧ disk a (r+s) ⊆ caps W r := by
  let U := fun v : disk a α => {u : Space | cos r < ⟪u,v.val⟫}
  have ho : ∀ v, IsOpen (U v) := fun _ => isOpen_lt continuous_const (by fun_prop)
  have hc : disk a (r+s) ⊆ ⋃ v, U v := by
    intro u hu'
    obtain ⟨v,hv,h⟩ := disk_open_cover ha hr hu hα hs hs' hu'
    exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩,h⟩
  obtain ⟨T,ht⟩ := (disk_compact ..).elim_finite_subcover U ho hc
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro v hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact w.property
  intro u hu'
  obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (ht hu')
  exact ⟨hu'.1,v.val,mem_image_of_mem _ hv,le_of_lt h⟩

end Liu.Link.Flux

/-! ## DeepNet — Rays in the deep-site disk satisfy the hull condition for retained volume -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem radius_pos (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 < radiusₑ r := by
  have hb : 0 < B₀ r := by linarith [B₀_bound hr hu]
  have hl : lambda r 0.521 ≤ 1 := by
    unfold lambda
    rw [div_le_one (by positivity)]
    have hh : 0.8 < √(1-(0.521:ℝ)^2) := by rw [lt_sqrt (by norm_num)]; norm_num
    linarith [div_nonneg (show 0 ≤ 2*b by linarith [bRange.1]) hb.le]
  have hc : 0.521 < cos (π/4) := by
    rw [cos_pi_div_four,lt_div_iff₀ (by norm_num),lt_sqrt (by norm_num)]
    norm_num
  have ht := arccos_lt_arccos (by norm_num) hc (cos_le_one _)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at ht
  have hh := arctan_strictMono.monotone hl
  rw [arctan_one] at hh
  exact sub_pos.mpr (hh.trans_lt ht)

def spread (d : ℝ) := arcsin (1/(2*d))

theorem spread_bound {d : ℝ} (hd : 1 ≤ d) : spread d ≤ π/6 := by
  have hp : 0 < d := by linarith
  have hh := arcsin_le_arcsin (show 1/(2*d) ≤ 1/2 by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  rwa [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hh

theorem ray_shorten {t k : ℝ} (hp : p ∈ X) (ht : p+t • v ∈ Tube.hull X)
    (hk : 0 ≤ k) (hk' : k ≤ t) (ht' : 0 < t) : p+k • v ∈ Tube.hull X := by
  have hh := (convex_convexHull ℝ (X:Set Space)).add_smul_mem
    (subset_convexHull ℝ _ hp) ht (show k/t ∈ Set.Icc (0:ℝ) 1 from
    ⟨div_nonneg hk ht'.le,(div_le_one ht').mpr hk'⟩)
  rwa [smul_smul,div_mul_cancel₀ _ ht'.ne'] at hh

theorem separation_one (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ X) (hne : q ≠ p) :
    1 ≤ ‖q-p‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
  exact hx hq hp hne

/-- The radial distance of the foot is at least √(L²−1/4). -/
theorem closest_approach (hd : 1 ≤ ‖q-p‖)
    (hv : v ∈ disk (direction (q-p)) (spread ‖q-p‖)) :
    R < ⟪q-p,v⟫ ∧ p + ⟪q-p,v⟫ • v ∈ closedBall q (1/2) := by
  have hn := unit_norm hv.1
  have hp : 0 < ‖q-p‖ := by linarith
  have h : cos (spread ‖q-p‖) ≤ ⟪v,direction (q-p)⟫ := hv.2
  rw [direction,real_inner_smul_right,real_inner_comm,le_inv_mul_iff₀ hp,
    spread,cos_arcsin] at h
  have ht : 0 ≤ ⟪q-p,v⟫ := le_trans (by positivity) h
  have hh := sq_le_sq₀ (by positivity) ht |>.mpr h
  rw [mul_pow,sq_sqrt (show 0 ≤ 1-(1/(2*‖q-p‖))^2 by
    field_simp; nlinarith)] at hh
  have he : ‖q-p‖^2*(1-(1/(2*‖q-p‖))^2) = ‖q-p‖^2-1/4 := by field_simp; ring
  rw [he] at hh
  refine ⟨(sq_lt_sq₀ (by linarith [rRange.1] : 0 ≤ R) ht).mp (by nlinarith [R_sq]),?_⟩
  rw [mem_closedBall,dist_eq_norm,show p + ⟪q-p,v⟫ • v - q =
    ⟪q-p,v⟫ • v - (q-p) by abel]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hn,
    real_inner_smul_left,real_inner_comm (q-p)]
  linarith

theorem deep_net (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ X) (hne : q ≠ p)
    (hd : closedBall q (1/2) ⊆ Tube.hull X)
    (hV : Directions X p V) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : 0 < s) (hs' : s < spread ‖q-p‖) :
    ∃ W : Finset Space, Directions X p (V ∪ W) ∧
      ↑W ⊆ disk (direction (q-p)) (spread ‖q-p‖) ∧
      disk (direction (q-p)) (radiusₑ r+s) ⊆ caps (V ∪ W) (radiusₑ r) := by
  have hl := separation_one hx hp hq hne
  obtain ⟨W,hW,hc⟩ := finite_net (unit_norm (unit_mem (sub_ne_zero.mpr hne)))
    (radius_pos hr hu) (rad_range hr hu).2 (spread_bound hl) hs hs'
  refine ⟨W,⟨hV.1.trans (subset_union_left),?_⟩,hW,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hh|hh
    · exact hV.2 v hh
    obtain ⟨ht,hb⟩ := closest_approach hl (hW hh)
    exact ⟨unit_norm (hW hh).1,ray_shorten hp (hd hb) (by norm_num)
      (by linarith [rRange.1]) (by linarith [rRange.1])⟩
  intro u hu'
  obtain ⟨hu'',v,hv,h⟩ := hc hu'
  exact ⟨hu'',v,mem_union_right _ hv,h⟩

end Liu.Link.Flux

/-! ## DiskComponents — Connected components of a cap union -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem disk_preconnected (hs : 0 < cos s) : IsPreconnected (disk a s) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hnorm : ∀ z ∈ segment ℝ x y, ‖z‖ ≤ 1 := by
    intro z hz
    have h := (convex_closedBall (0:Space) 1).segment_subset
      (show x ∈ closedBall 0 1 by simpa [mem_closedBall] using (unit_norm hx.1).le)
      (show y ∈ closedBall 0 1 by simpa [mem_closedBall] using (unit_norm hy.1).le) hz
    simpa [mem_closedBall] using h
  have hdot : ∀ z ∈ segment ℝ x y, cos s ≤ ⟪z,a⟫ := by
    rintro _ ⟨u,v,hu,hv,he,rfl⟩
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (show cos s ≤ ⟪x,a⟫ from hx.2) hu,
      mul_le_mul_of_nonneg_left (show cos s ≤ ⟪y,a⟫ from hy.2) hv,congrArg (· * cos s) he]
  have hn : ∀ z ∈ segment ℝ x y, z ≠ 0 := by
    rintro z hz rfl
    simpa using hs.trans_le (hdot 0 hz)
  refine ⟨direction '' segment ℝ x y,?_,⟨x,left_mem_segment ..,?_⟩,⟨y,right_mem_segment ..,?_⟩,
    (convex_segment ..).isPreconnected.image direction ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨unit_mem (hn z hz),?_⟩
    change cos s ≤ ⟪direction z,a⟫
    rw [direction,real_inner_smul_left,le_inv_mul_iff₀ (norm_pos_iff.mpr (hn z hz))]
    exact (mul_le_of_le_one_left hs.le (hnorm z hz)).trans (hdot z hz)
  · simp [direction,unit_norm hx.1]
  · simp [direction,unit_norm hy.1]
  exact (continuous_norm.continuousOn.inv₀
    (fun z hz => (norm_pos_iff.mpr (hn z hz)).ne')).smul continuousOn_id

theorem disk_in_caps (ha : a ∈ V) (s : ℝ) : disk a s ⊆ caps V s :=
  fun _ hu => ⟨hu.1,a,ha,hu.2⟩

theorem caps_closed (V : Finset Space) (s : ℝ) : IsClosed (caps V s) := by
  have he : caps V s = ⋃ v : V, disk v s := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,h⟩
      exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩,hu,h⟩
    intro h
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
    exact disk_in_caps v.property s hv
  rw [he]
  exact isClosed_iUnion_of_finite fun _ => disk_closed ..

def part (V : Finset Space) (s : ℝ) (a : Space) := connectedComponentIn (caps V s) a
def pieces (V : Finset Space) (s : ℝ) := V.image (part V s)

theorem part_disk (ha : a ∈ V) (hn : ‖a‖ = 1) (hs : 0 < cos s) :
    disk a s ⊆ part V s a :=
  (disk_preconnected hs).subset_connectedComponentIn (disk_center hn _) (disk_in_caps ha _)

theorem part_eq_of_mem (ha : u ∈ part V s a) (hb : u ∈ part V s b) :
    part V s a = part V s b :=
  (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm

theorem part_closed (ha : a ∈ V) (hn : ‖a‖ = 1) (s : ℝ) :
    IsClosed (part V s a) := by
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn (disk_in_caps ha s (disk_center hn _))))
    (closure_minimal (connectedComponentIn_subset _ _) (caps_closed ..))

theorem pieces_disjoint {S T : Set Space} (hS : S ∈ pieces V s) (hT : T ∈ pieces V s)
    (hne : S ≠ T) : Disjoint S T := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hS
  obtain ⟨b,_,rfl⟩ := mem_image.mp hT
  exact Set.disjoint_left.mpr fun _ ha hb => hne (part_eq_of_mem ha hb)

theorem pieces_cover (hn : ∀ v ∈ V, ‖v‖ = 1) (hs : 0 < cos s) :
    caps V s = ⋃ S : pieces V s, S.val := by
  ext u
  constructor
  · rintro ⟨hu,a,ha,h⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,mem_image_of_mem (part V s) ha⟩,part_disk ha (hn a ha) hs ⟨hu,h⟩⟩
  intro h
  obtain ⟨S,hS⟩ := Set.mem_iUnion.mp h
  obtain ⟨v,_,hv⟩ := mem_image.mp S.property
  rw [← hv] at hS
  exact connectedComponentIn_subset _ _ hS

theorem pieces_base (hn : ∀ v ∈ V, ‖v‖ = 1) (hs : 0 < cos s)
    {S : Set Space} (hS : S ∈ pieces V s) : IsClosed S ∧ ContainsCap S s := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
  exact ⟨part_closed ha (hn a ha) _,a,hn a ha,part_disk ha (hn a ha) hs⟩

end Liu.Link.Flux

/-! ## DirectPieces — Decomposition, counting and analytic inputs for single-weight components -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem radius_lt_quarter (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : radiusₑ r < π/4 := by
  have hb := B₀_bound hr hu
  have hl : 0.3 ≤ lambda r 0.521 := by
    unfold lambda
    rw [le_div_iff₀ (by positivity)]
    have he : 2*b/B₀ r ≤ 0.22 := by
      rw [div_le_iff₀ (by linarith : 0 < B₀ r)]
      linarith [bRange.2]
    have hs : √(1-(0.521:ℝ)^2) ≤ 0.854 := by rw [sqrt_le_iff]; norm_num
    linarith
  have hs : 0.853 < √(1-(0.521:ℝ)^2) := by rw [lt_sqrt (by norm_num)]; norm_num
  have ht : √(1-(0.521:ℝ)^2) ≤ 0.854 := by rw [sqrt_le_iff]; norm_num
  have hc : sin (radiusₑ r) < cos (radiusₑ r) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ scaleₑ r from sqrt_nonneg _)
    rw [(trig r).1,(trig r).2]
    nlinarith
  by_contra! hh
  have h := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ π/4 by linarith [pi_pos])
    (show radiusₑ r ≤ π/2 by linarith [(rad_range hr hu).2,pi_pos]) hh
  have h' := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/4 by positivity)
    (show radiusₑ r ≤ π by linarith [(rad_range hr hu).2,pi_pos]) hh
  rw [cos_pi_div_four] at h'
  rw [sin_pi_div_four] at h
  linarith

theorem radius_strict (hr : B.rStar ≤ r) (hu : r ≤ 0.496) : 0 < cos (radiusₑ r) :=
  cos_pos_of_mem_Ioo ⟨by linarith [radius_pos hr hu,pi_pos],
    by linarith [radius_lt_quarter hr hu,pi_pos]⟩

theorem caps_mono_radius (V : Finset Space) (hs : 0 ≤ s) (h : s ≤ r) (hr : r ≤ π) :
    caps V s ⊆ caps V r := by
  rintro _ ⟨hu,a,ha,he⟩
  exact ⟨hu,a,ha,(cos_le_cos_of_nonneg_of_le_pi hs hr h).trans he⟩

def Singletons (X : Finset Space) (p : Space) (V : Finset Space) : Prop :=
  Set.InjOn (fun q => part V (π/4) (Graph.ray p q)) (Graph.weighted X p)

theorem weighted_true (hq : q ∈ Graph.weighted X p) : Graph.ray p q ∈ neighbours X p :=
  mem_image_of_mem (fun z => direction (z-p)) (mem_filter.mp hq).1

theorem Singletons.count (h : Singletons X p V) (hx : UnitSet X) (hp : p ∈ X)
    (hv : Directions X p V) (hs : 0 ≤ s) (hs' : s ≤ π/4) :
    12-kappa X p ≤ ((pieces V s).card:ℝ) := by
  let f := fun q => part V s (Graph.ray p q)
  have hi : Set.InjOn f (Graph.weighted X p) := by
    intro q hq z hz he
    apply h hq hz
    have hm := caps_mono_radius V hs hs' (by linarith [pi_pos])
    have hn : Graph.ray p q ∈ f q := mem_connectedComponentIn
      (disk_in_caps (hv.1 (weighted_true hq)) s (disk_center (Graph.ray_unit hq) _))
    have hn' : Graph.ray p q ∈ f z := he ▸ hn
    exact part_eq_of_mem (connectedComponentIn_mono _ hm hn) (connectedComponentIn_mono _ hm hn')
  have hc := card_le_card_of_injOn (s := Graph.weighted X p) (t := pieces V s) f
    (fun _ hq => mem_image_of_mem _ (hv.1 (weighted_true hq))) hi
  rw [← Graph.total_weight,Graph.weight]
  have hw := sum_le_card_nsmul (Graph.weighted X p) (fun q => kiss ‖q-p‖) 1
    (fun _ hq => kiss_le_one (Graph.lengths hx hp hq).1)
  rw [nsmul_eq_mul,mul_one] at hw
  exact hw.trans (by exact_mod_cast hc)

/-- Only flux and perimeter variation remain as geometric inputs. -/
structure DirectAnalysis (X : Finset Space) (p : Space) (V : Finset Space) (r : ℝ) where
  perim : ℝ → ℝ
  bad : Finset ℝ
  flux : BoundaryFlux X p V r 0.521 (perim angle₀)
  variation : Caps.Variation (capArea V) perim (radiusₑ r) angle₀
    (pieces V (radiusₑ r)).card bad

def DirectAnalysis.components (D : DirectAnalysis X p V r) (hx : UnitSet X)
    (hp : p ∈ X) (hv : Directions X p V) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (hs : Singletons X p V) : Components X p V r :=
  let P := pieces V (radiusₑ r)
  let hn := fun v (h : v ∈ V) => (hv.2 v h).1
  let ht := radius_strict hr hu
  { n := P.card
    S := fun i => (P.equivFin.symm i).val
    cover := by
      rw [pieces_cover hn ht]
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨S,he⟩
        exact ⟨P.equivFin S,by simpa using he⟩
      rintro ⟨i,he⟩
      exact ⟨P.equivFin.symm i,he⟩
    disjoint := fun i j he => pieces_disjoint (P.equivFin.symm i).property
      (P.equivFin.symm j).property (fun h => he (P.equivFin.symm.injective (Subtype.ext h)))
    measurable := fun i => (pieces_base hn ht (P.equivFin.symm i).property).1.measurableSet
    base := fun i => (pieces_base hn ht (P.equivFin.symm i).property).2
    weights := hs.count hx hp hv (radius_pos hr hu).le (radius_lt_quarter hr hu).le
    perim := D.perim
    bad := D.bad
    flux := D.flux
    variation := D.variation }

end Liu.Link.Flux

/-!
## BridgeChord — Chord construction in Section 11

Points at parameters 0.285 and 0.715 give a three-step connection using rational bounds.
-/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem true_tip (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ neighbours X p) :
    p+a ∈ Tube.hull X := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  have hd := separation_one hx hp hq hne
  exact (convex_convexHull ℝ (X:Set Space)).add_smul_mem
    (subset_convexHull ℝ _ hp) (y := q-p) (by simpa using subset_convexHull ℝ (X:Set Space) hq)
    ⟨by positivity,inv_le_one_of_one_le₀ hd⟩

theorem chord_admissible (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ neighbours X p)
    (hb : b ∈ neighbours X p) (hu : u ∈ segment ℝ a b) (hl : 0.55 ≤ ‖u‖) :
    ‖direction u‖ = 1 ∧ p+(0.55:ℝ) • direction u ∈ Tube.hull X := by
  have hh : p+u ∈ Tube.hull X := by
    obtain ⟨c,d,hc,hd,he,rfl⟩ := hu
    have hh := (convex_convexHull ℝ (X:Set Space))
      (true_tip hx hp ha) (true_tip hx hp hb) hc hd he
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul] at hh
    exact hh
  have hn : 0 < ‖u‖ := by linarith
  refine ⟨unit_norm (unit_mem (norm_pos_iff.mp hn)),ray_shorten hp (t := ‖u‖) ?_
    (by norm_num) hl hn⟩
  rwa [direction,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]

theorem short_arc (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ neighbours X p)
    (hb : b ∈ neighbours X p) (hh : 0 ≤ ⟪a,b⟫) (hv : v ∈ Graph.arc a b) :
    ‖v‖ = 1 ∧ p+(0.55:ℝ) • v ∈ Tube.hull X ∧ 0 ≤ ⟪a,v⟫ := by
  obtain ⟨x,hx',rfl⟩ := hv
  have han := (neighbour_segments hx hp a ha).1
  have hbn := (neighbour_segments hx hp b hb).1
  have hl : R ≤ ‖x‖ := by
    obtain ⟨c,d,hc,hd,he,rfl⟩ := hx'
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [R_sq,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      han,hbn,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
    linarith only [congrArg (· ^ 2) he,sq_nonneg (c-d),mul_nonneg hc (mul_nonneg hd hh)]
  obtain ⟨hn,ht⟩ := chord_admissible hx hp ha hb hx' (by linarith [rRange.1])
  refine ⟨hn,ht,?_⟩
  rw [direction,real_inner_smul_right]
  apply mul_nonneg (by positivity)
  obtain ⟨c,d,hc,hd,_,rfl⟩ := hx'
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact add_nonneg (by positivity) (mul_nonneg hd hh)

set_option maxHeartbeats 800000 in
theorem cos132 : -(0.68:ℝ) < cos (132*π/180) := by
  have hc : 0.4 < cos (66*π/180) := by
    have hh : 66*π/180 ≤ 1.152 := by linarith [pi_lt_d6]
    apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [pi_gt_three]) hh)
    refine lt_trans ?_ (sum_lt_cos (by norm_num) (n := 6) ⟨3,rfl⟩ (by decide))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show 132*π/180 = 2*(66*π/180) by ring,cos_two_mul]
  nlinarith

def foot (a b : Space) := (0.715:ℝ) • a + (0.285:ℝ) • b
def bridge (a b : Space) := direction (foot a b)

theorem bridge_data (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ neighbours X p)
    (hb : b ∈ neighbours X p) (hh : -0.68 ≤ ⟪a,b⟫) :
    ‖bridge a b‖ = 1 ∧ p+(0.55:ℝ) • bridge a b ∈ Tube.hull X ∧
    0 ≤ ⟪a,bridge a b⟫ ∧ 0 ≤ ⟪bridge a b,bridge b a⟫ := by
  have han := (neighbour_segments hx hp a ha).1
  have hbn := (neighbour_segments hx hp b hb).1
  have hl : 0.55 ≤ ‖foot a b‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [foot,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 0.715),abs_of_pos (by norm_num : (0:ℝ) < 0.285),
      han,hbn,real_inner_smul_left,real_inner_smul_right]
    linarith
  obtain ⟨hn,ht⟩ := chord_admissible hx hp ha hb
    (show foot a b ∈ segment ℝ a b from ⟨0.715,0.285,by norm_num,by norm_num,by norm_num,rfl⟩) hl
  refine ⟨hn,ht,?_,?_⟩
  · rw [bridge,direction,real_inner_smul_right]
    apply mul_nonneg (by positivity)
    rw [foot,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,han]
    linarith
  simp only [bridge,direction,real_inner_smul_left,real_inner_smul_right]
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  simp only [foot,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,han,hbn,real_inner_comm a b]
  linarith

end Liu.Link.Flux

/-! ## TwoPieces — Adding chord directions leaves at most two components in the union of 45-degree caps -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem meet_quarter (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : 0 ≤ ⟪a,b⟫) :
    direction (a+b) ∈ disk a (π/4) := by
  have he : ‖a+b‖^2 = 2+2*⟪a,b⟫ := by rw [norm_add_sq_real,ha,hb]; ring
  have hn : 0 < ‖a+b‖ := by nlinarith [norm_nonneg (a+b)]
  refine ⟨unit_mem (norm_pos_iff.mp hn),?_⟩
  change cos (π/4) ≤ ⟪direction (a+b),a⟫
  rw [cos_pi_div_four,direction,real_inner_smul_left,le_inv_mul_iff₀ hn,inner_add_left,
    real_inner_self_eq_norm_sq,ha,real_inner_comm a b]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,sq_sqrt (by norm_num),he]
  nlinarith

theorem same_quarter (ha : a ∈ V) (hb : b ∈ V)
    (han : ‖a‖ = 1) (hbn : ‖b‖ = 1) (hh : 0 ≤ ⟪a,b⟫) :
    part V (π/4) a = part V (π/4) b := by
  have hc : 0 < cos (π/4) := by rw [cos_pi_div_four]; positivity
  apply part_eq_of_mem (part_disk ha han hc (meet_quarter han hbn hh))
  rw [add_comm a b]
  exact part_disk hb hbn hc (meet_quarter hbn han (by rwa [real_inner_comm]))

structure Bridged (X : Finset Space) (p : Space) (V : Finset Space) : Prop where
  dirs : Directions X p V
  attached : ∀ v ∈ V, ∃ a ∈ neighbours X p, 0 ≤ ⟪a,v⟫
  joins : ∀ a ∈ neighbours X p, ∀ b ∈ neighbours X p, -0.68 ≤ ⟪a,b⟫ → bridge a b ∈ V

def joined (X : Finset Space) (p : Space) :=
  let N := neighbours X p
  N ∪ ((N ×ˢ N).filter (fun t => -0.68 ≤ ⟪t.1,t.2⟫)).image fun t => bridge t.1 t.2

theorem joined_bridged (hx : UnitSet X) (hp : p ∈ X) : Bridged X p (joined X p) := by
  refine ⟨⟨subset_union_left,?_⟩,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact neighbour_segments hx hp _ h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hh⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    obtain ⟨hn,hc,_⟩ := bridge_data hx hp ha hb hh
    exact ⟨hn,hc⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact ⟨v,h,real_inner_self_nonneg⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hh⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact ⟨a,ha,(bridge_data hx hp ha hb hh).2.2.1⟩
  intro a ha b hb hh
  exact mem_union_right _ (mem_image.mpr
    ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hh⟩,rfl⟩)

namespace Bridged
variable (D : Bridged X p V)

theorem unite (hx : UnitSet X) (hp : p ∈ X) (ha : a ∈ neighbours X p)
    (hb : b ∈ neighbours X p) (h : arccos ⟪a,b⟫ ≤ 132*π/180)
    (D : Bridged X p V) : part V (π/4) a = part V (π/4) b := by
  have han := (D.dirs.2 a (D.dirs.1 ha)).1
  have hbn := (D.dirs.2 b (D.dirs.1 hb)).1
  have he := abs_real_inner_le_norm a b
  rw [han,hbn,mul_one] at he
  have hh := cos132.trans_le (cos_le_cos_of_nonneg_of_le_pi
    (arccos_nonneg _) (by linarith [pi_pos]) h)
  rw [cos_arccos (abs_le.mp he).1 (abs_le.mp he).2] at hh
  have hh' : -0.68 ≤ ⟪b,a⟫ := by rw [real_inner_comm]; exact hh.le
  obtain ⟨hu,_,hu',he'⟩ := bridge_data hx hp ha hb hh.le
  obtain ⟨hv,_,hv',_⟩ := bridge_data hx hp hb ha hh'
  have huu := D.joins a ha b hb hh.le
  have hvv := D.joins b hb a ha hh'
  exact (same_quarter (D.dirs.1 ha) huu han hu hu').trans
    ((same_quarter huu hvv hu hv he').trans (same_quarter (D.dirs.1 hb) hvv hbn hv hv').symm)

include D in
theorem true_rep {S : Set Space} (h : S ∈ pieces V (π/4)) :
    ∃ a ∈ neighbours X p, part V (π/4) a = S := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨a,ha,hh⟩ := D.attached v hv
  exact ⟨a,ha,same_quarter (D.dirs.1 ha) hv (D.dirs.2 _ (D.dirs.1 ha)).1 (D.dirs.2 _ hv).1 hh⟩

include D in
theorem at_most_two (hx : UnitSet X) (hp : p ∈ X) : (pieces V (π/4)).card ≤ 2 := by
  by_contra! h
  obtain ⟨S,hS,T,hT,U,hU,hst,hsu,htu⟩ := two_lt_card.mp h
  obtain ⟨a,ha,rfl⟩ := D.true_rep hS
  obtain ⟨b,hb,rfl⟩ := D.true_rep hT
  obtain ⟨c,hc,rfl⟩ := D.true_rep hU
  exact Graph.no_three_far (neighbour_segments hx hp _ ha).1
    (neighbour_segments hx hp _ hb).1 (neighbour_segments hx hp _ hc).1
    (le_of_not_ge (fun h => hst (D.unite hx hp ha hb h)))
    (le_of_not_ge (fun h => htu (D.unite hx hp hb hc h)))
    (le_of_not_ge (fun h => hsu (D.unite hx hp hc ha h).symm))

end Bridged
end Liu.Link.Flux

/-! ## DirectNet — From deep sites to compensation via closed balls, nets, connectivity and limits -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

theorem Bridged.add_disk {W : Finset Space} (D : Bridged X p V)
    (ha : a ∈ neighbours X p) (hW : ↑W ⊆ disk a α)
    (hα : 0 ≤ α) (hα' : α ≤ π/6) (hv : Directions X p (V ∪ W)) :
    Bridged X p (V ∪ W) := by
  refine ⟨hv,?_,fun u hu v hv h => mem_union_left _ (D.joins u hu v hv h)⟩
  intro v hv
  rcases mem_union.mp hv with h|h
  · exact D.attached v h
  refine ⟨a,ha,?_⟩
  rw [real_inner_comm]
  exact (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).trans
    (show cos α ≤ ⟪v,a⟫ from (hW h).2)

theorem augmented_net (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ X) (hne : q ≠ p)
    (hd : closedBall q (1/2) ⊆ Tube.hull X)
    (hr : B.rStar ≤ r) (hu : r ≤ 0.496) (hs : 0 < s) (hs' : s < spread ‖q-p‖) :
    ∃ V, Bridged X p V ∧
      disk (direction (q-p)) (radiusₑ r+s) ⊆ part V (radiusₑ r) (direction (q-p)) := by
  have ht := spread_bound (separation_one hx hp hq hne)
  have D := joined_bridged hx hp
  have ha : direction (q-p) ∈ neighbours X p :=
    mem_image_of_mem (fun z => direction (z-p)) (mem_erase.mpr ⟨hne,hq⟩)
  obtain ⟨W,hv,hW,hc⟩ := deep_net hx hp hq hne hd D.dirs hr hu hs hs'
  refine ⟨_,D.add_disk ha hW (by linarith) ht hv,?_⟩
  have hl : 0 < cos (radiusₑ r+s) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos,radius_pos hr hu],by linarith [pi_pos,radius_lt_quarter hr hu]⟩
  exact (disk_preconnected hl).subset_connectedComponentIn
    (disk_center (neighbour_segments hx hp _ ha).1 _) hc

theorem DirectAnalysis.large_piece (D : DirectAnalysis X p V r) (hx : UnitSet X) (hp : p ∈ X)
    (hv : Directions X p V) (hr : B.rStar ≤ r) (hu : r ≤ 0.496)
    (ht : Singletons X p V) (ha : a ∈ V)
    (h : disk a (radiusₑ r+s) ⊆ part V (radiusₑ r) a) :
    ∃ i, ContainsCap ((D.components hx hp hv hr hu ht).S i) (radiusₑ r+s) := by
  let P := pieces V (radiusₑ r)
  let S : P := ⟨_,mem_image_of_mem (part V (radiusₑ r)) ha⟩
  refine ⟨P.equivFin S, a, (hv.2 a ha).1,?_⟩
  change disk a (radiusₑ r+s) ⊆ (P.equivFin.symm (P.equivFin S)).val
  rw [Equiv.symm_apply_apply]
  exact h

/-- For full coverage only the upper and lower flux bounds remain. -/
def DirectInputs (X : Finset Space) (p : Space) (r : ℝ) :=
  ∀ V, Bridged X p V → Singletons X p V →
    (caps V angle₀ = unit ∧ BoundaryFlux X p V r 0.521 0) ∨ Nonempty (DirectAnalysis X p V r)

theorem direct_or_paid {z : ℝ} (hx : UnitSet X) (hp : p ∈ X) (hr : B.rStar ≤ r)
    (hu : r ≤ 0.496) (hz : z ≤ 0.008) (D : DirectInputs X p r)
    (hm : ∀ V, Bridged X p V → ¬ Singletons X p V → AngularPayment X r p z)
    (hn : ¬ AngularPayment X r p z) (hv : Bridged X p V) :
    Singletons X p V ∧ Nonempty (DirectAnalysis X p V r) := by
  have hs : Singletons X p V := by by_contra h; exact hn (hm V hv h)
  refine ⟨hs,?_⟩
  rcases D V hv hs with ⟨hh,hf⟩|ha
  · have hw := hs.count hx hp hv.dirs (show 0 ≤ π/4 by positivity) le_rfl
    have hc : ((pieces V (π/4)).card:ℝ) ≤ 2 := by exact_mod_cast hv.at_most_two hx hp
    exact (hn (full_payment hx hp hv.dirs hr hu hh hf (hw.trans hc) hz)).elim
  exact ha

theorem direct_zero (hx : UnitSet X) (hp : p ∈ X) (hr : B.rStar ≤ r)
    (hu : r ≤ 0.496) (D : DirectInputs X p r)
    (hm : ∀ V, Bridged X p V → ¬ Singletons X p V → AngularPayment X r p 0) :
    AngularPayment X r p 0 := by
  by_contra hn
  have hv := joined_bridged hx hp
  obtain ⟨ht,⟨A⟩⟩ := direct_or_paid hx hp hr hu (by norm_num) D hm hn hv
  exact hn (simple_payment hx hp hv.dirs hr hu (A.components hx hp hv.dirs hr hu ht))

theorem direct_deep (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ X) (hne : q ≠ p)
    (hd : closedBall q (1/2) ⊆ Tube.hull X) (hn : 4 ≤ X.card) (hr : B.Threshold X.card r)
    (D : DirectInputs X p r)
    (hm : ∀ V, Bridged X p V → ¬ Singletons X p V →
      AngularPayment X r p (min (B.p X.card) (0.062/dist p q))) :
    AngularPayment X r p (min (B.p X.card) (0.062/dist p q)) := by
  rw [dist_comm,dist_eq_norm] at hm ⊢
  have hl := (B.threshold_above_star (by omega) hr).le
  have hu := (B.radius_four hn hr).le
  have hz := (min_le_left (B.p X.card) (0.062/‖q-p‖)).trans (B.target_bounds _).2
  by_contra h
  apply h
  apply enlarged_payment hx hp hn hr (separation_one hx hp hq hne)
  intro s hs
  obtain ⟨V,hv,hc⟩ := augmented_net hx hp hq hne hd hl hu hs.1 hs.2
  obtain ⟨ht,⟨A⟩⟩ := direct_or_paid hx hp hl hu hz D hm h hv
  have ha : direction (q-p) ∈ neighbours X p :=
    mem_image_of_mem (fun z => direction (z-p)) (mem_erase.mpr ⟨hne,hq⟩)
  exact ⟨V,hv.dirs,A.components hx hp hv.dirs hl hu ht,
    A.large_piece hx hp hv.dirs hl hu ht (hv.dirs.1 ha) hc⟩

end Liu.Link.Flux

/-! ## TwoAngle — Two-point distance and polar area in (11.4) -/
namespace Liu.Link.Flux
open Oler Oler.Local Oler.Rays MeasureTheory Real Metric Finset Sector
variable {X V : Finset Space} {a b p q u v : Space} {r s α : ℝ}

open Graph

/-- A linear lower bound for cosine avoids endpoint derivatives of arccosine. -/
theorem pair_cosine {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    0.5+0.187*d ≤ cos (π/3-0.24*d) := by
  have ht : 0.86 ≤ √3/2 := by
    rw [le_div_iff₀ (by norm_num),le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h₂ : d^2 ≤ d := by nlinarith
  have h₃ : d^3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_right h₂ hd]
  have hs : 0.237*d ≤ sin (0.24*d) := by linarith [sin_ge_sub_cube (show 0 ≤ 0.24*d by positivity)]
  rw [cos_sub,cos_pi_div_three,sin_pi_div_three]
  linarith only [mul_le_mul ht hs (by positivity) (by positivity),
    one_sub_sq_div_two_le_cos (x := 0.24*d),h₂,hd]

theorem pair_angle {z : Space} (hx : UnitSet X) (hp : p ∈ X)
    (hq : q ∈ weighted X p) (hz : z ∈ weighted X p) (hne : q ≠ z) :
    π/3-0.24*(2-(kiss ‖q-p‖ + kiss ‖z-p‖)) ≤ arccos ⟪ray p q,ray p z⟫ := by
  obtain ⟨hl,hh⟩ := lengths hx hp hq
  obtain ⟨hl',hh'⟩ := lengths hx hp hz
  let d := 2-(kiss ‖q-p‖ + kiss ‖z-p‖)
  have hd : 0 ≤ d := by unfold d; linarith [kiss_le_one hl,kiss_le_one hl']
  have hb : ⟪ray p q,ray p z⟫ ≤ 0.5+0.187*min d 1 := by
    rcases le_total d 1 with h|h
    · rw [min_eq_left h]
      have he : ‖q-p‖+‖z-p‖-2 = 0.26*d := by
        unfold d kiss
        rw [max_eq_right (by linarith : (0:ℝ) ≤ (63/50-‖q-p‖)/(13/50)),
          max_eq_right (by linarith : (0:ℝ) ≤ (63/50-‖z-p‖)/(13/50))]
        ring
      linarith only [length_sum hx hp hq hz hne,he,hd]
    rw [min_eq_right h]
    linarith only [Graph.scalar hx hp hq hz hne]
  have ht := min_le_right d 1
  have hm : 0 ≤ min d 1 := le_min hd zero_le_one
  have h := arccos_le_arccos (hb.trans (pair_cosine hm ht))
  rw [arccos_cos (by linarith [pi_gt_three]) (by linarith [pi_pos])] at h
  change π/3-0.24*d ≤ _
  linarith only [h,min_le_left d 1]

theorem not_singletons (h : ¬ Singletons X p V) :
    ∃ q ∈ weighted X p, ∃ z ∈ weighted X p, q ≠ z ∧
      part V (π/4) (ray p q) = part V (π/4) (ray p z) := by
  by_contra! hn
  exact h (fun q hq z hz he => by by_contra h; exact hn q hq z hz h he)

theorem Bridged.polar_bound (D : Bridged X p V) (hx : UnitSet X) (hp : p ∈ X)
    (h : ¬ Singletons X p V) (hc : 1 < (pieces V (π/4)).card) :
    4*π*angular.real (zeros V) ≤ 50*π/180 := by
  obtain ⟨q,hq,z,hz,hn,he⟩ := not_singletons h
  obtain ⟨S,hS,hs⟩ := exists_mem_ne hc (part V (π/4) (ray p q))
  obtain ⟨a,ha,rfl⟩ := D.true_rep hS
  apply two_bound hx hp hq hz hn D.dirs (D.dirs.1 ha)
  · exact le_of_not_ge fun hh => hs ((D.unite hx hp (weighted_true hz) ha hh).symm.trans he.symm)
  exact le_of_not_ge fun hh => hs (D.unite hx hp ha (weighted_true hq) hh)

end Liu.Link.Flux
