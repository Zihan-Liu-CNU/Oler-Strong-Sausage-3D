module

public import Packing.Three
public import Packing.Rays

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise Topology RealInnerProductSpace

/-! ## Tilt — Directional estimates for triangular insertion in Section 11.1 -/
namespace Liu.Link.Depth
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

def height (l : ℝ) := √(l^2-1/3)
def angle (l : ℝ) := height l/2 - √((1-l^2/4)/(3*l^2))
def edge (m : ℝ) := 1 + 0.26*(m-9)/3
def depth (m : ℝ) := if m ≤ 9 then 0 else min 0.065 (max 0 (angle (edge m)))

variable {l : ℝ} {u v w : Space}
theorem height_sq (hl : 1 ≤ l) : height l ^ 2 = l^2-1/3 :=
  sq_sqrt (by nlinarith)

/-- Remove the components along w from u and v. For v, subtracting w/2 suffices. -/
theorem angle_bound (hl : 1 ≤ l) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖^2 = l^2) (he : ⟪u,w⟫ = height l) (ht : l^2/2 ≤ ⟪w,v⟫) :
    angle l ≤ ⟪u,v⟫ := by
  have hl' : 0 < l := by linarith
  let a := height l/l^2
  let P := u - a • w
  let Q := v - (1/2:ℝ) • w
  have h₁ : ‖P‖^2 = 1/(3*l^2) := by
    unfold P a
    rw [norm_sub_sq_real,hu,real_inner_smul_right,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hw]
    field_simp
    linarith [height_sq hl]
  have h₂ : ‖Q‖^2 ≤ 1-l^2/4 := by
    unfold Q
    rw [norm_sub_sq_real,hv,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hw,
      real_inner_comm w v]
    linarith
  have h₃ := real_inner_mul_inner_self_le P Q
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h₁] at h₃
  have h₄ : |⟪P,Q⟫| ≤ √((1-l^2/4)/(3*l^2)) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs,pow_two]
    exact h₃.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/(3*l^2))).trans_eq (by ring))
  have h₅ := (abs_le.mp h₄).1
  have ha : 0 ≤ a := by unfold a height; positivity
  unfold P Q at h₅
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,he] at h₅
  unfold angle
  linarith only [h₅,mul_le_mul_of_nonneg_left ht ha]

theorem separated (hl : 1 ≤ l) (hh : l ≤ 1.26) (hu : ‖u‖ = 1) (hv : 1 ≤ ‖v‖^2)
    (hw : ‖w‖^2 = l^2) (he : ⟪u,w⟫ = height l) (ha : 0 < angle l)
    (h : ⟪u,v⟫ < angle l) : 1 ≤ ‖w-v‖^2 := by
  have hs : 1 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have hv' : 0 < ‖v‖ := by linarith
  by_contra! hbad
  rw [norm_sub_sq_real,hw] at hbad
  have h₁ : l^2/2 ≤ ⟪w,‖v‖⁻¹ • v⟫ := by
    rw [real_inner_smul_right,le_inv_mul_iff₀ hv']
    linarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ ‖v‖+1-l^2 by nlinarith)]
  have h₂ := angle_bound hl hu
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hv'.ne']) hw he h₁
  rw [real_inner_smul_right,le_inv_mul_iff₀ hv'] at h₂
  nlinarith

structure Tip (u : Space) (l : ℝ) (w : Space) : Prop where
  radius : ‖w‖^2 = l^2
  tilt : ⟪u,w⟫ = height l

theorem make (hl : 1 ≤ l) (hu : ‖u‖ = 1) :
    ∃ a b c, Tip u l a ∧ Tip u l b ∧ Tip u l c ∧
      ‖a-b‖^2 = 1 ∧ ‖a-c‖^2 = 1 ∧ ‖b-c‖^2 = 1 := by
  let d : ℝ := √(1/3)
  let e : Space := !₂[0,0,1]
  let a : Space := !₂[d,0,height l]
  let b : Space := !₂[-d/2,1/2,height l]
  let c : Space := !₂[-d/2,-1/2,height l]
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.real_norm_sq_eq,e,Fin.sum_univ_three]
  let f := (ℝ ∙ (e-u))ᗮ.reflection
  have hf : f e = u := Submodule.reflection_sub (he.trans hu.symm)
  have hd : d^2 = 1/3 := sq_sqrt (by norm_num)
  refine ⟨f a,f b,f c,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try constructor
  all_goals
    simp only [← hf,← map_sub,f.norm_map,f.inner_map_map,Triangle.dot,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num [a,b,c,e]
  all_goals linarith [height_sq hl]
end Liu.Link.Depth

/-! ## Insertion — Interior depth from the weighted kissing bound in Section 11.1 -/
namespace Liu.Link.Depth
open Oler Oler.Local MeasureTheory Real Metric Finset Filter

variable {X : Finset Space} {p u w : Space} {l m : ℝ}

theorem insert_once (hl : 1 ≤ l) (hx : UnitSet X) (hp : p ∈ X)
    (hr : ‖w‖^2 = l^2) (h : ∀ q ∈ X, 1 ≤ ‖w-(q-p)‖^2) :
    UnitSet (insert (p+w) X) ∧ kappa (insert (p+w) X) p = kappa X p - kiss l := by
  have hs (q) (hq : q ∈ X) : 1 ≤ ‖p+w-q‖^2 := by
    rw [show p+w-q = w-(q-p) by abel]; exact h q hq
  have ho : p+w ∉ X := fun he => by have hh := hs _ he; norm_num at hh
  have hn : p+w ≠ p := fun he => ho (he.symm ▸ hp)
  constructor
  · intro x hx' y hy he
    rcases mem_insert.mp hx' with rfl|h₁ <;> rcases mem_insert.mp hy with rfl|h₂
    · exact (he rfl).elim
    · exact hs _ h₂
    · rw [norm_sub_rev]; exact hs _ h₁
    exact hx h₁ h₂ he
  have hh : value p (p+w) = kiss l := by
    rw [value,norm_sub_rev,add_sub_cancel_left,(sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ l)).mp hr]
  rw [kappa,erase_insert_of_ne hn,sum_insert (fun h => ho (mem_of_mem_erase h)),hh,kappa]
  ring

theorem test (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (hl : 1 ≤ l) (hh : l ≤ 1.26) (hu : ‖u‖ = 1) (ha : 0 < angle l)
    (h : ∀ q ∈ X, ⟪u,q-p⟫ < angle l) : 3*kiss l ≤ kappa X p := by
  have hs (v) (hv : Tip u l v) (q) (hq : q ∈ X) : 1 ≤ ‖v-(q-p)‖^2 := by
    by_cases he : q=p
    · rw [he,sub_self,sub_zero,hv.radius]; nlinarith
    exact separated hl hh hu (hx hq hp he) hv.radius hv.tilt ha (h q hq)
  obtain ⟨a,b,c,ha',hb,hc,hab,hac,hbc⟩ := make hl hu
  obtain ⟨hx₁,e₁⟩ := insert_once hl hx hp hc.radius (hs c hc)
  obtain ⟨hx₂,e₂⟩ := insert_once hl hx₁ (mem_insert_of_mem hp) hb.radius (by
    intro q hq
    rcases mem_insert.mp hq with rfl|h'
    · rw [add_sub_cancel_left,hbc]
    exact hs b hb _ h')
  obtain ⟨hx₃,e₃⟩ := insert_once hl hx₂ (mem_insert_of_mem (mem_insert_of_mem hp)) ha'.radius (by
    intro q hq
    rcases mem_insert.mp hq with rfl|h'
    · rw [add_sub_cancel_left,hab]
    rcases mem_insert.mp h' with rfl|h'
    · rw [add_sub_cancel_left,hac]
    exact hs a ha' _ h')
  have hv := hw _ hx₃ _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hp)))
  linarith

theorem below (hm : 9 < m) (hu : m ≤ 11) (h : 0 < angle (edge m))
    (hs : ∀ q ∈ X, ⟪u,q-p⟫ < angle (edge m)) :
    ∃ l, 1 ≤ l ∧ l ≤ 1.26 ∧ 12-m < 3*kiss l ∧ 0 < angle l ∧
      ∀ q ∈ X, ⟪u,q-p⟫ < angle l := by
  have he : 1 < edge m := by unfold edge; linarith
  have hc : ContinuousAt angle (edge m) := by
    have hn : 3*edge m^2 ≠ 0 := ne_of_gt (by nlinarith)
    unfold angle height
    fun_prop (disch := assumption)
  have he' : Tendsto angle (𝓝[<] edge m) (𝓝 (angle (edge m))) := hc.continuousWithinAt.tendsto
  have hh : ∀ᶠ l in 𝓝[<] edge m, ∀ q ∈ X, ⟪u,q-p⟫ < angle l :=
    (eventually_all_finset X).mpr (fun q hq => he'.eventually_const_lt (hs q hq))
  have ha : ∀ᶠ l in 𝓝[<] edge m, 1 < l := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)
  have hb : ∀ᶠ l in 𝓝[<] edge m, l < edge m := self_mem_nhdsWithin
  obtain ⟨l,hl,hup,h₁,h₂⟩ := (ha.and (hb.and ((he'.eventually_const_lt h).and hh))).exists
  have hl' : l ≤ 1.26 := by unfold edge at hup; linarith
  refine ⟨l,hl.le,hl',?_,h₁,h₂⟩
  rw [kiss,max_eq_right (by linarith)]
  unfold edge at hup
  linarith

theorem depth_bounds (m : ℝ) : 0 ≤ depth m ∧ depth m ≤ 0.065 := by
  unfold depth
  split
  · norm_num
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem obstructed (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (hm : m = 12-kappa X p) (hh : m ≤ 11) (hu : ‖u‖ = 1)
    (hs : ∀ q ∈ X, ⟪u,q-p⟫ < depth m) : False := by
  have ht : 0 < depth m := by simpa using hs p hp
  have hlo : 9 < m := by
    by_contra! h
    simp [depth,h] at ht
  have h : 0 < angle (edge m) := by
    by_contra! h
    rw [depth,ite_eq_right hlo.not_ge,max_eq_left h] at ht
    exact (not_lt_of_ge (min_le_right _ _)) ht
  have hb : depth m ≤ angle (edge m) := by
    rw [depth,ite_eq_right hlo.not_ge,max_eq_right h.le]
    exact min_le_right _ _
  obtain ⟨l,hl,hl',he,h₁,h₂⟩ := below hlo hh h (fun q hq => (hs q hq).trans_le hb)
  linarith [test hw hx hp hl hl' hu h₁ h₂]

theorem depth_ball (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (hm : m = 12-kappa X p) (hh : m ≤ 11) : closedBall p (depth m) ⊆ Tube.hull X := by
  have sub : (X : Set Space) ⊆ Tube.hull X := subset_convexHull ℝ _
  intro x hball
  by_contra hmiss
  have cv : Convex ℝ (Tube.hull X) := convex_convexHull _ _
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (show (Tube.hull X).Nonempty from ⟨p,sub hp⟩) (X.finite_toSet.isCompact_convexHull ℝ).isComplete cv x
  have supp := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp he
  have hn : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr (fun e => hmiss (e.symm ▸ hy))
  let u := ‖x-y‖⁻¹ • (x-y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  apply obstructed hw hx hp hm hh hu
  intro q hq
  have hleft : ⟪u,q-y⟫ ≤ 0 := by
    unfold u
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (supp q (sub hq))
  have hright : ⟪u,x-p⟫ ≤ depth m := by
    have hb := mem_closedBall.mp hball
    rw [dist_eq_norm] at hb
    exact (real_inner_le_norm _ _).trans (by rw [hu,one_mul]; exact hb)
  have hmid : 0 < ⟪u,x-y⟫ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  rw [show q-p = (q-y)-(x-y)+(x-p) by abel,inner_add_right,inner_sub_right]
  linarith

end Liu.Link.Depth
