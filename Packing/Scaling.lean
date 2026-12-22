module

public import Packing.Geometric
public import Mathlib.Analysis.Convex.Measure
public import Oler.AngleBudget

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Pointwise Classical RealInnerProductSpace

/-!
## Faces — Finite decomposition of the parallel body

Label a face by all maximizers of the supporting functional, allowing the zero normal to cover the
interior.
-/
namespace Liu.Link.Tube
open Oler MeasureTheory Real Metric Finset

abbrev hull (X : Finset Space) := convexHull ℝ (X : Set Space)
def labels (X : Finset Space) := X.powerset.filter Finset.Nonempty
def Level (X A : Finset Space) (u : Space) (c : ℝ) : Prop :=
  ∀ p ∈ X, ⟪u,p⟫ ≤ c ∧ (⟪u,p⟫ = c ↔ p ∈ A)
def fibre (X A : Finset Space) (r : ℝ) : Set Space :=
  {u | ‖u‖ ≤ r ∧ ∃ c, Level X A u c}
def piece (X : Finset Space) (r : ℝ) (A : Finset Space) : Set Space :=
  hull A + fibre X A r

variable {X A D : Finset Space} {r : ℝ} {u v p q : Space} {c : ℝ}

theorem info (ha : A ∈ labels X) : A ⊆ X ∧ A.Nonempty := by
  simpa [labels] using ha

theorem combo_eq {a b x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hs : a+b=1)
    (hx : x ≤ z) (hy : y ≤ w) (h : a*x+b*y=a*z+b*w) :
    (a = 0 ∨ x = z) ∧ (b = 0 ∨ y = w) := by
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  exact ⟨mul_eq_zero.mp (show a*(x-z) = 0 by linarith) |>.imp_right sub_eq_zero.mp,
    mul_eq_zero.mp (show b*(y-w) = 0 by linarith) |>.imp_right sub_eq_zero.mp⟩

theorem fibre_convex (X A : Finset Space) (r : ℝ) : Convex ℝ (fibre X A r) := by
  rintro u ⟨hu,c,hc⟩ v ⟨hv,d,hd⟩ a b ha hb hs
  refine ⟨?_,a*c+b*d,?_⟩
  · have h := (convex_closedBall (0:Space) r)
      (show u ∈ closedBall 0 r by simpa [mem_closedBall] using hu)
      (show v ∈ closedBall 0 r by simpa [mem_closedBall] using hv) ha hb hs
    simpa [mem_closedBall] using h
  intro p hp
  obtain ⟨h₁,h₂⟩ := hc p hp
  obtain ⟨h₃,h₄⟩ := hd p hp
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₃ hb),?_,?_⟩
  · intro he
    obtain ⟨h₅,h₆⟩ := combo_eq ha hb hs h₁ h₃ he
    by_cases hz : a=0
    · exact h₄.mp (h₆.resolve_left (by linarith))
    exact h₂.mp (h₅.resolve_left hz)
  · intro h
    rw [h₂.mpr h,h₄.mpr h]

theorem hull_le (h : Level X A u c) (hp : p ∈ hull X) : ⟪u,p⟫ ≤ c := by
  refine convexHull_min (t := {x : Space | ⟪u,x⟫ ≤ c}) (fun x hx => (h x hx).1) ?_ hp
  intro x hx y hy a b ha hb hs
  change ⟪u,x⟫ ≤ c at hx
  change ⟪u,y⟫ ≤ c at hy
  change ⟪u,_⟫ ≤ c
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t => t*c) hs]

theorem hull_eq (hs : A ⊆ X) (h : Level X A u c) (hp : p ∈ hull A) : ⟪u,p⟫ = c := by
  refine convexHull_min (t := {x : Space | ⟪u,x⟫ = c})
    (fun x hx => (h x (hs hx)).2.mpr hx) ?_ hp
  intro x hx y hy a b ha hb hab
  change ⟪u,x⟫ = c at hx
  change ⟪u,y⟫ = c at hy
  change ⟪u,_⟫ = c
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy,← add_mul,hab,one_mul]

/-- The intersection with a supporting plane is the convex hull of the original sites on that plane. -/
theorem exposed (hp : p ∈ hull X) (h : Level X A u c) (he : ⟪u,p⟫ = c) :
    p ∈ hull A := by
  let S : Set Space := {x | ⟪u,x⟫ ≤ c ∧ (⟪u,x⟫ = c → x ∈ hull A)}
  have sub : (X : Set Space) ⊆ S := fun x hx =>
    ⟨(h x hx).1,fun e => subset_convexHull ℝ (A : Set Space) ((h x hx).2.mp e)⟩
  have cv : Convex ℝ S := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hs
    change ⟪u,_⟫ ≤ c ∧ (⟪u,_⟫ = c → _)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hcc : a*c+b*c = c := by rw [← add_mul,hs,one_mul]
    refine ⟨by linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb],?_⟩
    intro hh
    obtain ⟨h₁,h₂⟩ := combo_eq ha hb hs hx hy (hh.trans hcc.symm)
    rcases h₁ with h₁ | h₁
    · have hb' : b=1 := by linarith
      simpa [h₁,hb'] using hy' (h₂.resolve_left (by linarith))
    rcases h₂ with h₂ | h₂
    · have ha' : a=1 := by linarith
      simpa [h₂,ha'] using hx' h₁
    exact convex_convexHull ℝ _ (hx' h₁) (hy' h₂) ha hb hs
  exact (convexHull_min sub cv hp).2 he

theorem hull_sub (h : A ⊆ X) : hull A ⊆ hull X :=
  convexHull_mono (show (A:Set Space) ⊆ X from h)

theorem piece_sub (ha : A ∈ labels X) : piece X r A ⊆ parallel X r := by
  intro x hx
  obtain ⟨p,hp,u,hu,rfl⟩ := Set.mem_add.mp hx
  exact Set.mem_add.mpr ⟨p,hull_sub (info ha).1 hp,u,
    by simpa [mem_closedBall] using hu.1,rfl⟩

theorem distinct (X : Finset Space) (r : ℝ) :
    (labels X : Set (Finset Space)).PairwiseDisjoint (piece X r) := by
  intro A ha D hd hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,u,⟨_,c,hc⟩,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨q,hq,v,⟨_,d,hd'⟩,he⟩ := Set.mem_add.mp hy
  have ax := (info ha).1
  have dx := (info hd).1
  have h₁ := hull_le hc (hull_sub dx hq)
  have h₂ := hull_eq ax hc hp
  have h₃ := hull_le hd' (hull_sub ax hp)
  have h₄ := hull_eq dx hd' hq
  have hv : u-v = q-p := by rw [sub_eq_sub_iff_add_eq_add]; exact (by rw [add_comm u,← he,add_comm q])
  have hn : ‖q-p‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq,← hv,inner_sub_left,hv,inner_sub_right,inner_sub_right]
    linarith
  have hqp : q=p := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q-p)]))
  subst q
  have hvu := add_left_cancel he
  subst v
  have hcd := h₂.symm.trans h₄
  rw [← hcd] at hd'
  apply hne
  ext w
  by_cases h : w ∈ X
  · exact (hc w h).2.symm.trans (hd' w h).2
  exact iff_of_false (fun e => h (ax e)) (fun e => h (dx e))

theorem partition (_hne : X.Nonempty) (r : ℝ) :
    parallel X r = ⋃ A ∈ labels X, piece X r A := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ ha => piece_sub ha)
  intro x hx
  obtain ⟨w,hw,z,hz,he⟩ := Set.mem_add.mp hx
  have cv : Convex ℝ (hull X) := convex_convexHull _ _
  obtain ⟨p,hp,heq⟩ := exists_norm_eq_iInf_of_complete_convex
    (show (hull X).Nonempty from ⟨w,hw⟩) (X.finite_toSet.isCompact_convexHull ℝ).isComplete cv x
  let u := x-p
  have hs := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp heq
  have hu : ‖u‖ ≤ r := by
    have hw' : ‖x-w‖ ≤ r := by rw [← he,add_sub_cancel_left]; simpa [mem_closedBall] using hz
    exact heq.le.trans ((ciInf_le (f := fun y : ↥(hull X) => ‖x-y.val‖)
      ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ ⟨w,hw⟩).trans hw')
  let A := X.filter fun y => ⟪u,y⟫ = ⟪u,p⟫
  have hc : Level X A u ⟪u,p⟫ := by
    intro q hq
    have hq' := hs q (subset_convexHull ℝ (X:Set Space) hq)
    rw [inner_sub_right] at hq'
    exact ⟨sub_nonpos.mp hq',by simp [A,hq]⟩
  have hpa := exposed hp hc rfl
  have ha : A ∈ labels X := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨p,hpa⟩)
  exact Set.mem_iUnion₂.mpr ⟨A,ha,Set.mem_add.mpr ⟨p,hpa,u,⟨hu,_,hc⟩,by unfold u; abel⟩⟩

theorem volume_sum (hne : X.Nonempty) (r : ℝ) :
    volume.real (parallel X r) = ∑ A ∈ labels X, volume.real (piece X r A) := by
  rw [partition hne r]
  refine measureReal_biUnion_finset₀ (distinct X r).aedisjoint ?_ ?_
  · exact fun _ _ => ((convex_convexHull _ _).add (fibre_convex ..)).nullMeasurableSet volume
  · exact fun _ h => ne_top_of_le_ne_top (parallel_compact X r).measure_lt_top.ne
      (measure_mono (piece_sub h))

end Liu.Link.Tube

/-!
## Scaling — Scaling in the normal space

Fix a point of the face. Scaling the normal directions by r and fixing tangent directions gives
determinant r to the codimension.
-/
namespace Liu.Link.Tube
open Oler MeasureTheory Real Metric Finset

def plane (A : Finset Space) : Submodule ℝ Space :=
  Submodule.span ℝ {w | ∃ p ∈ hull A, ∃ q ∈ hull A, p-q=w}

def degree (A : Finset Space) := Module.finrank ℝ (plane A)ᗮ

theorem degree_bound (A : Finset Space) : degree A ≤ 3 := by
  have h := (plane A)ᗮ.finrank_le
  simpa [degree,Space] using h

variable {X A : Finset Space} {r : ℝ} {u : Space}

theorem normal (ha : A ∈ labels X) (hu : u ∈ fibre X A r) : u ∈ (plane A)ᗮ := by
  obtain ⟨_,c,hc⟩ := hu
  apply ((plane A).mem_orthogonal' _).mpr
  intro w hw
  refine Submodule.span_induction (p := fun x _ => ⟪u,x⟫ = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [inner_sub_right,hull_eq (info ha).1 hc hp,hull_eq (info ha).1 hc hq,sub_self]
  · simp
  · intro x y _ _ hx hy
    rw [inner_add_right,hx,hy,add_zero]
  · intro a x _ hx
    rw [real_inner_smul_right,hx,mul_zero]

theorem fibre_scale {s : ℝ} (hr : 0 < r) (hu : u ∈ fibre X A s) :
    r • u ∈ fibre X A (r*s) := by
  obtain ⟨hn,c,hc⟩ := hu
  refine ⟨by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
             exact mul_le_mul_of_nonneg_left hn hr.le,r*c,?_⟩
  intro p hp
  rw [real_inner_smul_left,mul_le_mul_iff_right₀ hr,mul_right_inj' hr.ne']
  exact hc p hp

def stretch (D : Submodule ℝ Space) (r : ℝ) : Space →ₗ[ℝ] Space :=
  let e := D.prodEquivOfIsCompl Dᗮ D.isCompl_orthogonal
  e.toLinearMap ∘ₗ ((LinearMap.id : D →ₗ[ℝ] D).prodMap
    (r • (LinearMap.id : Dᗮ →ₗ[ℝ] Dᗮ))) ∘ₗ e.symm.toLinearMap

theorem stretch_det (A : Finset Space) (r : ℝ) :
    LinearMap.det (stretch (plane A) r) = r^(degree A) := by
  unfold stretch
  dsimp only
  rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul,
    LinearMap.det_id,LinearMap.det_id,mul_one,one_mul]
  rfl

theorem stretch_apply {D : Submodule ℝ Space} (r : ℝ) {w u : Space} (hw : w ∈ D)
    (hu : u ∈ Dᗮ) : stretch D r (w+u) = w+r • u := by
  let e := D.prodEquivOfIsCompl Dᗮ D.isCompl_orthogonal
  let z : D × Dᗮ := (⟨w,hw⟩,⟨u,hu⟩)
  change e (((LinearMap.id : D →ₗ[ℝ] D).prodMap
    (r • (LinearMap.id : Dᗮ →ₗ[ℝ] Dᗮ))) (e.symm (e z))) = _
  rw [e.symm_apply_apply]
  rfl

def shift (s : Set Space) (p : Space) := (fun x => x+p) ⁻¹' s

theorem shifted (ha : A ∈ labels X) (hr : 0 < r) {p : Space} (hp : p ∈ hull A) :
    shift (piece X r A) p = stretch (plane A) r '' shift (piece X 1 A) p := by
  have hsub : ∀ q ∈ hull A, q-p ∈ plane A :=
    fun q hq => Submodule.subset_span ⟨q,hq,p,hp,rfl⟩
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,u,hu,he⟩ := Set.mem_add.mp (show x+p ∈ piece X r A from hx)
    have hv : r⁻¹ • u ∈ fibre X A 1 := by
      simpa [inv_mul_cancel₀ hr.ne'] using fibre_scale (inv_pos.mpr hr) hu
    refine ⟨q-p+r⁻¹ • u,Set.mem_add.mpr ⟨q,hq,_,hv,by abel⟩,?_⟩
    rw [stretch_apply r (hsub q hq) (normal ha hv),smul_inv_smul₀ hr.ne']
    exact add_right_cancel (show q-p+u+p = x+p by rw [← he]; abel)
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨q,hq,u,hu,he⟩ := Set.mem_add.mp (show w+p ∈ piece X 1 A from hw)
    have hw' : w = q-p+u := add_right_cancel (show w+p=q-p+u+p by rw [← he]; abel)
    have hv : r • u ∈ fibre X A r := by simpa using fibre_scale hr hu
    change stretch (plane A) r w + p ∈ piece X r A
    rw [hw',stretch_apply r (hsub q hq) (normal ha hu)]
    exact Set.mem_add.mpr ⟨q,hq,_,hv,by abel⟩

theorem scale_volume (ha : A ∈ labels X) (hr : 0 < r) :
    volume.real (piece X r A) = r^(degree A) * volume.real (piece X 1 A) := by
  obtain ⟨p,hp⟩ := (info ha).2
  have hv (s : Set Space) : volume (shift s p) = volume s :=
    measure_preimage_add_right volume p s
  rw [measureReal_def,← hv (piece X r A),shifted ha hr (subset_convexHull ℝ _ hp),
    volume.addHaar_image_linearMap,stretch_det,hv,ENNReal.toReal_mul,
    abs_of_pos (pow_pos hr _),ENNReal.toReal_ofReal (by positivity),measureReal_def]

def coeff (X : Finset Space) (d : ℕ) : ℝ :=
  ∑ A ∈ labels X, if degree A = d then volume.real (piece X 1 A) else 0

theorem coeff_nn (X : Finset Space) (d : ℕ) : 0 ≤ coeff X d := by
  refine sum_nonneg fun A _ => ?_
  split <;> simp [measureReal_nonneg]

theorem polynomial (hne : X.Nonempty) (hr : 0 < r) :
    volume.real (parallel X r) =
      coeff X 0 + r*coeff X 1 + r^2*coeff X 2 + r^3*coeff X 3 := by
  rw [volume_sum hne r]
  simp only [coeff,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  rw [scale_volume ha hr]
  have h := degree_bound A
  interval_cases e : degree A <;> norm_num

end Liu.Link.Tube
