module

public import Packing.Family
public import Oler.PatchDisk
public import Oler.Deviation
public import Packing.Endpoint

/-!
## FlatGrid — Boundary error at a fixed scale in (4.1)

Center patches of radius 2A at grid points and use the integrated support-plane error estimate.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset

def point (j : Grid) : Space := WithLp.toLp 2 (fun i => (j i : ℝ))
def offsets (a : ℝ) := Finset.Icc (-⌈a⌉) (⌈a⌉+1 : ℤ)
def multiplicity (a : ℝ) := Fintype.card (Fin 3 → ↥(offsets a))

theorem count (J : Finset Grid) (x : Space) (a : ℝ) :
    (J.filter fun j => dist (point j) x ≤ a).card ≤ multiplicity a := by
  let S := J.filter fun j => dist (point j) x ≤ a
  have ho (j : ↥S) (i : Fin 3) : j.val i - ⌊x i⌋ ∈ offsets a := by
    have hh := (mem_filter.mp j.property).2
    rw [dist_eq_norm] at hh
    have he := (PiLp.norm_apply_le (point j.val-x) i).trans hh
    change ‖(j.val i : ℝ)-x i‖ ≤ a at he
    rw [Real.norm_eq_abs] at he
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    rw [offsets,mem_Icc]
    constructor
    · exact_mod_cast (show -(⌈a⌉:ℝ) ≤ (j.val i:ℝ)-⌊x i⌋ by
        linarith [Int.floor_le (x i),Int.le_ceil a])
    · exact_mod_cast (show (j.val i:ℝ)-⌊x i⌋ ≤ (⌈a⌉:ℝ)+1 by
        linarith [Int.lt_floor_add_one (x i),Int.le_ceil a])
  let f : ↥S → Fin 3 → ↥(offsets a) := fun j i => ⟨_,ho j i⟩
  have hf : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    funext i
    have h : j.val i - ⌊x i⌋ = k.val i - ⌊x i⌋ := congrArg Subtype.val (congrFun he i)
    omega
  change S.card ≤ multiplicity a
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f hf

variable {r s t A : ℝ} {K : Set Space} {J : Finset Grid}

def disk (K : Set Space) (t A : ℝ) (j : Grid) :=
  patch t (2*A) (point j) ∩ frontier K

theorem disk_meas (K : Set Space) (t A : ℝ) (j : Grid) : MeasurableSet (disk K t A j) :=
  (patch_measurable ..).inter isClosed_frontier.measurableSet

def Near (K : Set Space) (t A : ℝ) (j : Grid) :=
  ∃ x ∈ frontier K, dist (point j) (t • x) ≤ A

theorem disk_area (hk : Body K) (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (hA : 1 ≤ A) (ht : 20*A ≤ t) {j} (hj : Near K t A j) :
    π * (2*A)^2 / t^2 ≤ patchCoeff r s * (surfaceMeasure K).real (disk K t A j) := by
  obtain ⟨x,hx,hd⟩ := hj
  have he : disk K t A j =ᵐ[surfaceMeasure K] patch t (2*A) (point j) := by
    filter_upwards [on_frontier K] with y hy
    exact and_iff_left hy
  rw [measureReal_congr he]
  exact patch_lower hk hr hrs h (by linarith) (by linarith) (by linarith) hx (by linarith)

theorem disk_sum {μ : Measure Space} {e : Space → ℝ} (he : ∀ x, 0 ≤ e x)
    (hi : Integrable e μ) (J : Finset Grid) (K : Set Space) (t A : ℝ) :
    (∑ j ∈ J, ∫ x in disk K t A j, e x ∂μ) ≤
      (multiplicity (2*A):ℝ) * ∫ x, e x ∂μ := by
  let f := fun j => (disk K t A j).indicator e
  have hf (j) (_ : j ∈ J) : Integrable (f j) μ := hi.indicator (disk_meas ..)
  have hh (j) : (∫ x in disk K t A j, e x ∂μ) = ∫ x, f j x ∂μ :=
    (integral_indicator (disk_meas ..)).symm
  rw [sum_congr rfl (fun j _ => hh j),← integral_finsetSum J hf,← integral_const_mul]
  apply integral_mono (integrable_finsetSum J hf) (hi.const_mul _)
  intro x
  change (∑ j ∈ J, f j x) ≤ _ * e x
  simp only [f,Set.indicator,← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (he x)
  have hsub : (J.filter fun j => x ∈ disk K t A j) ⊆
      J.filter fun j => dist (point j) (t • x) ≤ 2*A := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  exact Nat.cast_le.mpr ((card_le_card hsub).trans (count ..))

/-- A supporting plane and inner half-space controlling the entire large ball. -/
def Sandwich (D : Set Space) (j : Grid) (A e : ℝ) (y n : Space) : Prop :=
  dist (point j) y ≤ 2*A ∧ ‖n‖ = 1 ∧ y ∈ D ∧
    (∀ x ∈ D, 0 ≤ ⟪x-y,n⟫) ∧
    ∀ w : Space, ‖w‖ ≤ 120*A → e ≤ ⟪w,n⟫ → y+w ∈ D

def coeff (r s A : ℝ) :=
  patchCoeff r s * multiplicity (2*A) * devCoeff r s * (20*A)^2 / (π*(2*A)^2)

structure Control (K : Set Space) (t A : ℝ) (J : Finset Grid) (C : ℝ) where
  e : Grid → ℝ
  y : Grid → Space
  n : Grid → Space
  nn : ∀ j ∈ J, 0 ≤ e j
  total : ∑ j ∈ J, e j ≤ C*t
  wall : ∀ j ∈ J, Sandwich (dilate K t) j A (e j) (y j) (n j)

theorem uniform (hk : Body K) (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (hA : 1 ≤ A) (ht : 20*A ≤ t) (hj : ∀ j ∈ J, Near K t A j) :
    Nonempty (Control K t A J (coeff r s A)) := by
  let μ := surfaceMeasure K
  obtain ⟨c,hc,hd⟩ := h
  have k : Round K r s := ⟨hk,c,hr,hrs,hc,hd⟩
  let _ : IsFiniteMeasure μ := k.finite
  have hh : Roundness r s K := ⟨c,hc,hd⟩
  have ha : 0 < A := by linarith
  have ht' : 0 < t := by linarith
  have hb : 0 ≤ patchCoeff r s := sq_nonneg _
  have hp : 0 < π*(2*A)^2/t^2 := by positivity
  obtain ⟨E,hE,hI,hM,hP⟩ := lemma61 hk hr hrs hh (by linarith : 1 ≤ 20*A) ht
  have choice (j : Grid) : ∃ e : ℝ, ∃ y n : Space, j ∈ J →
      0 ≤ e ∧ Sandwich (dilate K t) j A e y n ∧
      π*(2*A)^2/t^2 * e ≤ patchCoeff r s * ∫ x in disk K t A j, E x ∂μ := by
    by_cases h' : j ∈ J
    swap
    · exact ⟨0,0,0,fun h => (h' h).elim⟩
    have hm := disk_area hk hr hrs hh hA ht (hj j h')
    have hm' : 0 < μ.real (disk K t A j) :=
      pos_of_mul_pos_right (hp.trans_le hm) hb
    have hn : μ (disk K t A j) ≠ 0 := by
      intro he
      rw [measureReal_def,he,ENNReal.toReal_zero] at hm'
      exact (lt_irrefl _ hm')
    obtain ⟨x,hx,hx'⟩ := exists_le_setAverage hn (measure_ne_top _ _) hI.integrableOn
    obtain ⟨n,hn',hs,hc'⟩ := hP x hx.2
    obtain ⟨v,hv,he⟩ := normal_vector (-n) (by rw [norm_neg,hn'])
    refine ⟨E x,t • x,v,fun _ => ⟨hE x,⟨hx.1,hv,
      ⟨x,hk.1.isClosed.frontier_subset hx.2,rfl⟩,?_,?_⟩,?_⟩⟩
    · intro p hp'
      rw [he]
      exact hs _ (by rwa [add_sub_cancel])
    · intro w hw hw'
      rw [he] at hw'
      exact hc' w (by linarith) hw'
    · rw [setAverage_eq,smul_eq_mul,inv_mul_eq_div] at hx'
      refine (mul_le_mul_of_nonneg_right hm (hE x)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hm').mp hx') hb
  choose e y n h using choice
  refine ⟨⟨e,y,n,fun j h' => (h j h').1,?_,fun j h' => (h j h').2.1⟩⟩
  have hs := sum_le_sum fun j h' => (h j h').2.2
  rw [← mul_sum,← mul_sum] at hs
  have hu := (disk_sum hE hI J K t A).trans
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (hs.trans (mul_le_mul_of_nonneg_left hu hb)).trans_eq ?_
  unfold coeff
  field_simp

end Liu.Fold.Flat
end
end

/-!
## FlatNormals — Directions, heights and folding for arbitrary supporting planes in Lemma 4.1

Translate test points by the difference of the unit normals.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset

def height (x n p : Space) := ⟪p-x,n⟫
def mirror (x n p : Space) := p - (2*height x n p) • n
def fold (x n p : Space) := p + (2*max (-height x n p) 0) • n

structure Inward (D : Set Space) (x m : Space) : Prop where
  mem : x ∈ D
  unit : ‖m‖ = 1
  lower : ∀ p ∈ D, 0 ≤ height x m p

variable {D : Set Space} {j : Grid} {A e : ℝ} {x y m n p : Space}

theorem Inward.maximal {w : Space} (s : Inward D x m) (h : y+w ∈ D) :
    ⟪x-y,m⟫ ≤ ⟪w,m⟫ := by
  have h' := s.lower _ h
  rw [height,show y+w-x = w-(x-y) by abel,inner_sub_left] at h'
  linarith

theorem normal_bound (h : Sandwich D j A e y n) (s : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A)
    (hx : ‖x-y‖ ≤ 10*A) : 20*A * ‖n-m‖ ≤ e := by
  have hn := h.2.1
  have hm := s.unit
  have hd := norm_nonneg (n-m)
  rcases hd.eq_or_lt with hd|hd
  · rw [← hd,mul_zero]; exact he
  let d := 60*A/‖n-m‖
  have ha' : 0 < A := by linarith
  have hd' : 0 ≤ d := by unfold d; positivity
  have heq : d*‖n-m‖ = 60*A := div_mul_cancel₀ _ hd.ne'
  have hc : ⟪n,m⟫ ≤ 1 := by simpa [hn,hm] using real_inner_le_norm n m
  have hcan : y+(d • (n-m)+e • n) ∈ D := by
    apply h.2.2.2.2
    · apply (norm_add_le ..).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,
        abs_of_nonneg hd',hn,heq]
      linarith
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_left,
      real_inner_self_eq_norm_sq,hn,real_inner_comm n m]
    linarith [mul_nonneg hd' (sub_nonneg.mpr hc)]
  have hb := s.maximal hcan
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_left n m m,
    real_inner_self_eq_norm_sq,hm] at hb
  have h₁ := (real_inner_le_norm (x-y) (n-m)).trans (mul_le_mul_of_nonneg_right hx hd.le)
  rw [inner_sub_right] at h₁
  have h₂ : ‖n-m‖^2 = 2-2*⟪n,m⟫ := by rw [norm_sub_sq_real,hn,hm]; ring
  have h₃ : d*(2-2*⟪n,m⟫) = 60*A*‖n-m‖ := by rw [← h₂,sq,← mul_assoc,heq]
  linarith only [h₁,h₃,hb,h.2.2.2.1 x s.mem,mul_le_mul_of_nonneg_left hc he]

theorem height_bound (h : Sandwich D j A e y n) (s : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A)
    (hx : ‖x-y‖ ≤ 10*A) (hp : ‖p-y‖ ≤ 10*A) :
    |height y n p - height x m p| ≤ 2*e := by
  have hn := h.2.1
  have hs := normal_bound h s ha he hu hx
  have hz : y + e • n ∈ D := by
    apply h.2.2.2.2
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he,hn]; linarith
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn]; simp
  have hh := s.maximal hz
  rw [real_inner_smul_left] at hh
  have h₀ := (real_inner_le_norm (x-y) (n-m)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [inner_sub_right] at h₀
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (p-y) (n-m)).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  rw [Real.norm_eq_abs,inner_sub_right,abs_le] at h₁
  have hc : ⟪n,m⟫ ≤ 1 := by simpa [hn,s.unit] using real_inner_le_norm n m
  rw [height,height,show p-x = (p-y)-(x-y) by abel,inner_sub_left (p-y) (x-y) m,abs_le]
  constructor <;> linarith only [h₀,h₁.1,h₁.2,hh,hs,he,h.2.2.2.1 x s.mem,
    mul_le_mul_of_nonneg_left hc he]

theorem normal_shift (h : Sandwich D j A e y n) (s : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A)
    (hx : ‖x-y‖ ≤ 10*A) {a b : ℝ} (hb : |a-b| ≤ 2*e) (hc : |a| ≤ 10*A) :
    ‖(2*a) • n - (2*b) • m‖ ≤ 5*e := by
  have hs := normal_bound h s ha he hu hx
  rw [show (2*a) • n - (2*b) • m = (2*a) • (n-m) + (2*(a-b)) • m by module]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num),s.unit]
  linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg (n-m))]

theorem maps_bound (h : Sandwich D j A e y n) (s : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A)
    (hx : ‖x-y‖ ≤ 10*A) (hp : ‖p-y‖ ≤ 10*A) :
    dist (mirror y n p) (mirror x m p) ≤ 5*e ∧ dist (fold y n p) (fold x m p) ≤ 5*e := by
  have hb := height_bound h s ha he hu hx hp
  have hc : |height y n p| ≤ 10*A := by
    have h' := norm_inner_le_norm (𝕜 := ℝ) (p-y) n
    rw [Real.norm_eq_abs,h.2.1,mul_one] at h'
    exact h'.trans hp
  constructor
  · rw [mirror,mirror,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
    exact normal_shift h s ha he hu hx hb hc
  rw [fold,fold,dist_eq_norm,add_sub_add_left_eq_sub]
  apply normal_shift h s ha he hu hx
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [neg_sub_neg,abs_sub_comm]
    exact hb
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (by linarith [(abs_le.mp hc).1]) (by linarith)

end Liu.Fold.Flat
end
end

/-! ## FlatGraph — Boundary graphs over nearby supporting planes without smoothness or uniqueness -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset

variable {K D : Set Space} {j : Grid} {r s t A e : ℝ} {x y m n p q : Space}

theorem support_scaled (k : Round K r s) (ht : 0 < t) {z : Space}
    (hz : z ∈ frontier (dilate K t)) : ∃ u, Inward (dilate K t) z u := by
  let f : Space ≃ₜ Space := Homeomorph.smulOfNeZero t ht.ne'
  change z ∈ frontier (f '' K) at hz
  rw [← f.image_frontier] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨b⟩ := k.support_exists hw
  obtain ⟨u,hu,he⟩ := normal_vector (-b.n) (by rw [norm_neg,b.unit])
  refine ⟨u,⟨w,k.body.1.isClosed.frontier_subset hw,rfl⟩,hu,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  change 0 ≤ ⟪t • p-t • w,u⟫
  rw [← smul_sub,real_inner_smul_left,he]
  exact mul_nonneg ht.le (neg_nonneg.mpr (b.outside _ hp))

theorem touch_outside (b : Inward D x m) (h : height x m p = 0) :
    p ∉ interior D := by
  intro hi
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hh : p-(δ/2) • m ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity),b.unit]
    linarith
  have hv := b.lower _ (hd hh)
  rw [height,sub_right_comm,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,b.unit] at hv
  unfold height at h
  linarith

/-- Moving at most 3e along the inward normal from the half-space suffices to enter the body. -/
theorem push (h : Sandwich D j A e y n) (b : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A)
    (hx : ‖x-y‖ ≤ 3*A) (hp : ‖p-y‖ ≤ 7*A)
    (ht : 0 ≤ height x m p) : p+(3*e) • m ∈ D := by
  let q := p+(3*e) • m
  have hq : ‖q-y‖ ≤ 10*A := by
    unfold q
    rw [add_sub_right_comm]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),b.unit]
    linarith
  have hh := height_bound h b ha he hu (by linarith) hq
  have hc : height x m q = height x m p + 3*e := by
    rw [height,show q-x = (p-x)+(3*e) • m by unfold q; abel,inner_add_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,b.unit,height]; ring
  have hd : e ≤ height y n q := by linarith [(abs_le.mp hh).1]
  have hq' := h.2.2.2.2 (q-y) (by linarith) hd
  rwa [add_sub_cancel] at hq'

def tangent (m : Space) (A : ℝ) := {w : Space | ⟪w,m⟫ = 0 ∧ ‖w‖ ≤ A}
def lift (x m w : Space) (a : ℝ) := x+w+a • m

theorem lift_height (b : Inward D x m) {w : Space} (hw : w ∈ tangent m A) (a : ℝ) :
    height x m (lift x m w a) = a := by
  rw [height,lift,add_assoc,add_sub_cancel_left,inner_add_left,hw.1,
    real_inner_smul_left,real_inner_self_eq_norm_sq,b.unit]; ring

theorem lift_near (b : Inward D x m) (hx : ‖x-y‖ ≤ 3*A)
    {w : Space} (hw : w ∈ tangent m A) {a : ℝ} (ha : |a| ≤ 3*A) :
    ‖lift x m w a-y‖ ≤ 7*A := by
  rw [lift,add_sub_right_comm,add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,b.unit]
  linarith [norm_add_le (x-y) w,hw.2]

theorem graph_point (hc : IsClosed D) (h : Sandwich D j A e y n) (b : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A) (hx : ‖x-y‖ ≤ 3*A)
    {w : Space} (hw : w ∈ tangent m A) :
    ∃ a ∈ Set.Icc 0 (3*e), lift x m w a ∈ frontier D := by
  have hz : height x m (x+w) = 0 := by rw [height,add_sub_cancel_left,hw.1]
  have hp : ‖x+w-y‖ ≤ 7*A := by
    rw [add_sub_right_comm]
    linarith [norm_add_le (x-y) w,hw.2]
  have h₀ : 0 ≤ 3*e := by positivity
  have ht : IsPreconnected (lift x m w '' Set.Icc 0 (3*e)) :=
    isPreconnected_Icc.image _ (by unfold lift; fun_prop)
  obtain ⟨_,⟨a,ha',rfl⟩,hz'⟩ := cross_frontier hc ht
    (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h₀))
    (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h₀))
    (push h b ha he hu hx hp hz.ge) (touch_outside b (lift_height b hw 0))
  exact ⟨a,ha',hz'⟩

theorem tangent_bound (h : Sandwich D j A e y n) (b : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A) (hx : ‖x-y‖ ≤ 3*A)
    {u : Space} (d : Inward D p u) (hp : ‖p-y‖ ≤ 10*A) (hq : q ∈ D) :
    10*A * (height x m p - height x m q) ≤ ‖p-q‖ * e := by
  have h₁ := normal_bound h b ha he hu (by linarith)
  have h₂ := normal_bound h d ha he hu hp
  have h₃ : 10*A*‖m-u‖ ≤ e := by
    have hv := norm_sub_le_norm_sub_add_norm_sub m n u
    rw [norm_sub_rev m n] at hv
    linarith [mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ A)]
  have hh := real_inner_le_norm (p-q) (m-u)
  have hd := d.lower q hq
  rw [height,← neg_sub,inner_neg_left] at hd
  rw [inner_sub_right] at hh
  rw [height,height,← inner_sub_left,sub_sub_sub_cancel_right]
  have h₄ : ⟪p-q,m⟫ ≤ ‖p-q‖ * ‖m-u‖ := by linarith
  calc
    _ ≤ 10*A*(‖p-q‖ * ‖m-u‖) := mul_le_mul_of_nonneg_left h₄ (by linarith)
    _ = ‖p-q‖ * (10*A*‖m-u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)

theorem tangent_convex (m : Space) (A : ℝ) : Convex ℝ (tangent m A) := by
  intro u hu v hv a b ha hb hab
  constructor
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hu.1,hv.1]; ring
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

structure Graph (D : Set Space) (x m : Space) (A e : ℝ) where
  f : Space → ℝ
  range : ∀ w ∈ tangent m A, f w ∈ Set.Icc 0 (3*e)
  convex : ConvexOn ℝ (tangent m A) f
  lip : ∀ u ∈ tangent m A, ∀ v ∈ tangent m A, 9*A*|f u - f v| ≤ e*‖u-v‖
  boundary : ∀ w ∈ tangent m A, ∀ a : ℝ, |a| ≤ 3*A →
    (lift x m w a ∈ frontier D ↔ a = f w)

theorem graph (hc : IsClosed D) (cv : Convex ℝ D)
    (sup : ∀ z ∈ frontier D, ∃ u, Inward D z u)
    (h : Sandwich D j A e y n) (b : Inward D x m)
    (ha : 1 ≤ A) (he : 0 ≤ e) (hu : e ≤ A) (hx : ‖x-y‖ ≤ 3*A) :
    Nonempty (Graph D x m A e) := by
  have ch (w : Space) : ∃ a : ℝ, w ∈ tangent m A →
      a ∈ Set.Icc 0 (3*e) ∧ lift x m w a ∈ frontier D := by
    by_cases hw : w ∈ tangent m A
    · obtain ⟨a,ha',hb⟩ := graph_point hc h b ha he hu hx hw
      exact ⟨a,fun _ => ⟨ha',hb⟩⟩
    exact ⟨0,fun h' => (hw h').elim⟩
  choose f hf using ch
  have hn (w) (hw : w ∈ tangent m A) : |f w| ≤ 3*A :=
    abs_le.mpr (by constructor <;> linarith [(hf w hw).1.1,(hf w hw).1.2])
  have below (w) (hw : w ∈ tangent m A) (a : ℝ) (hw' : |a| ≤ 3*A)
      (hd : lift x m w a ∈ frontier D) (v) (hv : v ∈ tangent m A) (c : ℝ)
      (hc' : lift x m v c ∈ D) : 9*A*(a-c) ≤ e*‖w-v‖ := by
    by_cases hle : a ≤ c
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 9*A)
        (sub_nonpos.mpr hle)).trans (by positivity)
    obtain ⟨u,hd'⟩ := sup _ hd
    have hh := tangent_bound h b ha he hu hx hd'
      (by linarith [lift_near b hx hw hw']) hc'
    rw [lift_height b hw,lift_height b hv] at hh
    have hl : ‖lift x m w a - lift x m v c‖ ≤ ‖w-v‖+(a-c) := by
      rw [lift,lift,show x+w+a • m-(x+v+c • m) = (w-v)+(a-c) • m by module]
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),b.unit,mul_one]
    linarith only [hh,mul_le_mul_of_nonneg_right hl he,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ a-c by linarith)]
  have ordered (w) (hw : w ∈ tangent m A) (a c : ℝ) (hw' : |a| ≤ 3*A)
      (hd : lift x m w a ∈ frontier D) (hc' : lift x m w c ∈ D) : a ≤ c := by
    have h' := below w hw a hw' hd w hw c hc'
    rw [sub_self,norm_zero,mul_zero] at h'
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h' (by linarith))
  refine ⟨⟨f,fun w hw => (hf w hw).1,⟨tangent_convex m A,?_⟩,?_,?_⟩⟩
  · intro w hw v hv a c ha' hc' heq
    have hd := (tangent_convex m A) hw hv ha' hc' heq
    apply ordered _ hd _ _ (hn _ hd) (hf _ hd).2
    have h' := cv (hc.frontier_subset (hf w hw).2) (hc.frontier_subset (hf v hv).2)
      ha' hc' heq
    convert h' using 1
    rw [smul_eq_mul,smul_eq_mul]
    unfold lift
    linear_combination (norm := module) -heq • x
  · intro w hw v hv
    rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by linarith : 0 ≤ 9*A),neg_sub]
    refine max_le (below _ hw _ (hn _ hw) (hf _ hw).2 _ hv _ (hc.frontier_subset (hf _ hv).2)) ?_
    rw [norm_sub_rev]
    exact below _ hv _ (hn _ hv) (hf _ hv).2 _ hw _ (hc.frontier_subset (hf _ hw).2)
  intro w hw a hw'
  constructor
  · intro hd
    exact le_antisymm (ordered _ hw _ _ hw' hd (hc.frontier_subset (hf _ hw).2))
      (ordered _ hw _ _ (hn _ hw) (hf _ hw).2 (hc.frontier_subset hd))
  rintro rfl
  exact (hf _ hw).2

end Liu.Fold.Flat
end
end

/-! ## FlatBoundary — Uniform version of Lemma 4.1 for all boundary grid points -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset

variable {K D : Set Space} {t r s A : ℝ}

def band (D : Set Space) (A : ℝ) :=
  {j : Grid | ∃ x ∈ frontier D, dist (point j) x ≤ A}

theorem band_finite (h : IsCompact D) (A : ℝ) : (band D A).Finite := by
  obtain ⟨b,hb⟩ := h.isBounded.subset_closedBall 0
  by_contra hin
  obtain ⟨J,hJ,hc⟩ := Set.Infinite.exists_subset_card_eq hin (multiplicity (A+b)+1)
  have he : (J.filter fun j => dist (point j) 0 ≤ A+b) = J := by
    apply filter_true_of_mem
    intro j hj
    obtain ⟨x,hx,hh⟩ := hJ hj
    exact (dist_triangle _ x _).trans (add_le_add hh
      (mem_closedBall.mp (hb (h.isClosed.frontier_subset hx))))
  have hv := count J 0 (A+b)
  rw [he,hc] at hv
  omega

theorem band_iff (ht : 0 < t) (j : Grid) :
    j ∈ band (dilate K t) A ↔ Near K t A j := by
  let f : Space ≃ₜ Space := Homeomorph.smulOfNeZero t ht.ne'
  change (∃ x ∈ frontier (f '' K), dist (point j) x ≤ A) ↔ _
  rw [← f.image_frontier]
  exact ⟨by rintro ⟨_,⟨x,hx,rfl⟩,hd⟩; exact ⟨x,hx,hd⟩,
    by rintro ⟨x,hx,hd⟩; exact ⟨_,⟨x,hx,rfl⟩,hd⟩⟩

structure Charts (K : Set Space) (t A C : ℝ) where
  J : Finset Grid
  exact_band : (J : Set Grid) = band (dilate K t) A
  ctl : Control K t A J C
  large : 1 ≤ A
  support : ∀ z ∈ frontier (dilate K t), ∃ u, Inward (dilate K t) z u
  convex : Convex ℝ (dilate K t)
  closed : IsClosed (dilate K t)

theorem lemma41 (hk : Body K) (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (ha : 1 ≤ A) (ht : 20*A ≤ t) :
    Nonempty (Charts K t A (coeff r s A)) := by
  have hc : IsCompact (dilate K t) := hk.1.image (by fun_prop)
  obtain ⟨J,hJ⟩ := (band_finite hc A).exists_finset_coe
  have ht' : 0 < t := by linarith
  obtain ⟨ctl⟩ := uniform hk hr hrs h ha ht (J := J) (fun j hj =>
    (band_iff ht' j).mp (hJ ▸ (show j ∈ (J : Set Grid) from hj)))
  obtain ⟨c,hc',h'⟩ := h
  exact ⟨⟨J,hJ,ctl,ha,fun _ => support_scaled ⟨hk,c,hr,hrs,hc',h'⟩ ht',hk.2.1.smul t,hc.isClosed⟩⟩

namespace Charts
variable {C : ℝ} (a : Charts K t A C) {j : Grid}

theorem exceptional {δ : ℝ} (hd : 0 < δ) :
    ((a.J.filter fun j => δ ≤ a.ctl.e j).card:ℝ) ≤ C*t/δ := by
  rw [le_div_iff₀ hd]
  let I := a.J.filter fun j => δ ≤ a.ctl.e j
  have he : (I.card:ℝ)*δ = ∑ _j ∈ I, δ := by rw [sum_const,nsmul_eq_mul]
  refine (he.trans_le (sum_le_sum fun j hj => (mem_filter.mp hj).2)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i hi _ => a.ctl.nn i hi)).trans a.ctl.total

theorem near (hj : j ∈ a.J) {x : Space} (hx : dist (point j) x ≤ A) :
    ‖x-a.ctl.y j‖ ≤ 3*A := by
  rw [← dist_eq_norm]
  linarith [dist_triangle x (point j) (a.ctl.y j),dist_comm x (point j),
    (a.ctl.wall j hj).1]

theorem convex_graph (hj : j ∈ a.J) (hu : a.ctl.e j ≤ A)
    {x m : Space} (hx : dist (point j) x ≤ A) (hm : Inward (dilate K t) x m) :
    Nonempty (Graph (dilate K t) x m A (a.ctl.e j)) :=
  graph a.closed a.convex a.support (a.ctl.wall j hj) hm a.large
    (a.ctl.nn j hj) hu (a.near hj hx)

theorem compare (hj : j ∈ a.J) (hu : a.ctl.e j ≤ A)
    {x m z v p : Space} (hx : dist (point j) x ≤ A) (hm : Inward (dilate K t) x m)
    (hz : dist (point j) z ≤ A) (hv : Inward (dilate K t) z v)
    (hp : dist (point j) p ≤ A) :
    10*A*‖m-v‖ ≤ a.ctl.e j ∧
    |height x m p-height z v p| ≤ 4*a.ctl.e j ∧
    dist (mirror x m p) (mirror z v p) ≤ 10*a.ctl.e j ∧
    dist (fold x m p) (fold z v p) ≤ 10*a.ctl.e j := by
  have h := a.ctl.wall j hj
  have he := a.ctl.nn j hj
  have ha := a.large
  have hx' : ‖x-a.ctl.y j‖ ≤ 10*A := by linarith [a.near hj hx]
  have hz' : ‖z-a.ctl.y j‖ ≤ 10*A := by linarith [a.near hj hz]
  have hp' : ‖p-a.ctl.y j‖ ≤ 10*A := by linarith [a.near hj hp]
  obtain ⟨h₁,h₂⟩ := maps_bound h hm ha he hu hx' hp'
  obtain ⟨h₃,h₄⟩ := maps_bound h hv ha he hu hz' hp'
  have tri (f : Space → Space → Space → Space) :
      dist (f x m p) (f z v p) ≤ dist (f (a.ctl.y j) (a.ctl.n j) p) (f x m p) +
        dist (f (a.ctl.y j) (a.ctl.n j) p) (f z v p) := dist_triangle_left ..
  refine ⟨?_,?_,by linarith [tri mirror],by linarith [tri fold]⟩
  · have hi := norm_sub_le_norm_sub_add_norm_sub m (a.ctl.n j) v
    rw [norm_sub_rev m (a.ctl.n j)] at hi
    linarith only [mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ A),
      normal_bound h hm ha he hu hx',normal_bound h hv ha he hu hz']
  have hl := abs_le.mp (height_bound h hm ha he hu hx' hp')
  have hr := abs_le.mp (height_bound h hv ha he hu hz' hp')
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

end Charts
end Liu.Fold.Flat
end
end

/-! ## WallGap — Support-plane gaps in (6.1) from volume-preserving cylindrical coordinates -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset Oler.Edge Oler.Rays

def slab (x m : Space) (A e : ℝ) :=
  closedBall x (2*A) ∩ {p | height x m p ∈ Set.Icc 0 (3*e)}

theorem slab_meas (x m : Space) (A e : ℝ) : MeasurableSet (slab x m A e) :=
  measurableSet_closedBall.inter ((by unfold height; fun_prop : Measurable (height x m))
    measurableSet_Icc)

theorem slab_volume (x : Space) {m : Space} (hm : ‖m‖ = 1)
    {A e : ℝ} (ha : 0 ≤ A) (he : 0 ≤ e) :
    volume.real (slab x m A e) ≤ (12*π*A^2)*e := by
  let f := (ℝ ∙ (pole-m))ᗮ.reflection
  have hf : f pole = m := Submodule.reflection_sub (pole_norm.trans hm.symm)
  let g := fun v : Point => f (loc v)+x
  have hg : MeasurePreserving g volume volume :=
    (measurePreserving_add_right volume x).comp (f.measurePreserving.comp Slicing.loc_preserving)
  have hs : g ⁻¹' slab x m A e ⊆ (Set.Icc (0:ℝ) (3*e)) ×ˢ closedBall (0:Plane) (2*A) := by
    rintro ⟨a,w⟩ h
    have h₁ : dist (f (loc (a,w))+x) x ≤ 2*A := h.1
    have h₂ : ⟪f (loc (a,w))+x-x,m⟫ ∈ Set.Icc (0:ℝ) (3*e) := h.2
    rw [dist_eq_norm,add_sub_cancel_right,f.norm_map] at h₁
    rw [add_sub_cancel_right,← hf,f.inner_map_map,axis_coord] at h₂
    refine ⟨h₂,?_⟩
    change w ∈ closedBall (0:Plane) (2*A)
    rw [mem_closedBall,dist_zero_right]
    nlinarith [loc_norm a w,norm_nonneg (loc (a,w)),sq_nonneg a]
  rw [← hg.measureReal_preimage (slab_meas ..).nullMeasurableSet]
  have hc := isCompact_Icc (a := (0:ℝ)) (b := 3*e) |>.prod (isCompact_closedBall (0:Plane) (2*A))
  refine (measureReal_mono hs hc.measure_lt_top.ne).trans_eq ?_
  have hd := Slicing.closed_disk (0:Plane) ((2*A)^2)
  rw [sqrt_sq (by positivity),max_eq_left (sq_nonneg _)] at hd
  rw [Measure.volume_eq_prod,measureReal_prod_prod,hd,Real.volume_real_Icc,sub_zero,
    max_eq_left (by positivity)]
  ring

variable {L A t C : ℝ} {K : Set Space} {j i : Grid} {x m p : Space}

theorem hat_range (hl : 0 < L) (h : 0 < hat L p i) :
    dist (L • point i) p ≤ 2*L := by
  have hp (k : Fin 3) : 0 < tent (p k/L) (i k) := by
    by_contra! hh
    exact h.ne' (prod_eq_zero (mem_univ k) (le_antisymm hh (tent_nn _ _)))
  have hh (k : Fin 3) : dist ((L • point i) k) (p k) ^ 2 ≤ L^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    change dist (L*(i k:ℝ)) (p k) ≤ L
    rw [Real.dist_eq,abs_le]
    have hs := (lt_max_iff.mp (hp k)).resolve_left (lt_irrefl _)
    have he := (abs_lt.mp (show |p k/L-i k| < 1 by linarith))
    have h₁ := (lt_div_iff₀ hl).mp (show (i k:ℝ)-1 < p k/L by linarith)
    have h₂ := (div_lt_iff₀ hl).mp (show p k/L < (i k:ℝ)+1 by linarith)
    constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith [hh 0,hh 1,hh 2,sq_nonneg L]

namespace Charts
variable (a : Charts K t A C)

theorem gap_slab (hj : j ∈ a.J) (b : Inward (dilate K t) x m)
    (hx : dist (point j) x ≤ A) (hp : dist (point j) p ≤ A)
    (hh : 0 ≤ height x m p) (ho : p ∉ dilate K t) : p ∈ slab x m A (a.ctl.e j) := by
  have hd : dist p x ≤ 2*A := by linarith [dist_triangle_left p x (point j)]
  refine ⟨mem_closedBall.mpr hd,hh,?_⟩
  by_cases hu : a.ctl.e j ≤ A
  · have h := a.ctl.wall j hj
    have ha := a.large
    have hb := height_bound h b ha (a.ctl.nn j hj) hu
      (by linarith [a.near hj hx]) (by linarith [a.near hj hp] : ‖p-a.ctl.y j‖ ≤ 10*A)
    by_contra! h'
    apply ho
    have hh' := h.2.2.2.2 (p-a.ctl.y j) (by linarith [a.near hj hp])
      (show a.ctl.e j ≤ height (a.ctl.y j) (a.ctl.n j) p by linarith [(abs_le.mp hb).1])
    rwa [add_sub_cancel] at hh'
  have h := real_inner_le_norm (p-x) m
  rw [b.unit,mul_one,← dist_eq_norm] at h
  unfold height
  linarith [a.large]

def half (x m : Space) : Set Space := {p | 0 ≤ height x m p}

def gap (D : Set Space) (L : ℝ) (i : Grid) (x m : Space) :=
  ∫ p in half x m \ D, hat L p i

theorem gap_le (hl : 0 < L) (hu : 2*L ≤ A) (hj : j ∈ a.J)
    (he : point j = L • point i) (b : Inward (dilate K t) x m)
    (hx : dist (point j) x ≤ A) :
    gap (dilate K t) L i x m ≤ 12*π*A^2 * a.ctl.e j := by
  let S := slab x m A (a.ctl.e j)
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_left measure_closedBall_lt_top.ne
  let μ := volume.restrict (half x m \ dilate K t)
  have hμ : μ S ≠ ⊤ := ne_top_of_le_ne_top hf (Measure.restrict_le_self _)
  have hi := (integrableOn_const (μ := μ) (C := (1:ℝ)) hμ).integrable_indicator
    (slab_meas ..)
  have hs (p) : hat L p i ≤ S.indicator (fun _ => (1:ℝ)) p ∨ p ∉ half x m \ dilate K t := by
    by_cases hm : p ∈ half x m \ dilate K t
    swap
    · exact Or.inr hm
    left
    by_cases h : 0 < hat L p i
    · have hd : dist (point j) p ≤ A := he.symm ▸ (hat_range hl h).trans hu
      rw [Set.indicator_of_mem (show p ∈ S from a.gap_slab hj b hx hd hm.1 hm.2)]
      exact hat_le ..
    exact (le_of_not_gt h).trans (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hm : MeasurableSet (half x m \ dilate K t) :=
    (isClosed_le continuous_const (by unfold height; fun_prop : Continuous (height x m))).measurableSet.diff
      a.closed.measurableSet
  have h₁ : (fun p => hat L p i) ≤ᵐ[μ] S.indicator (fun _ => (1:ℝ)) :=
    (ae_restrict_mem hm).mono fun p hp => (hs p).resolve_right (not_not.mpr hp)
  have hi' := hi.mono' (hat_cont L i).aestronglyMeasurable (h₁.mono fun p h => by
    rwa [Real.norm_of_nonneg (hat_nn ..)])
  refine (integral_mono_ae hi' hi h₁).trans ?_
  rw [integral_indicator (slab_meas ..),setIntegral_const,smul_eq_mul,mul_one]
  exact (ENNReal.toReal_mono hf (Measure.restrict_le_self _)).trans
    (slab_volume x b.unit (by linarith [a.large]) (a.ctl.nn j hj))

end Charts
end Liu.Fold.Flat
end
end

/-!
## LocalWindows — From local window data to the global gap and Theorem A

Lemma 4.1 and the lattice embedding bound the total error by a constant times t.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Fold.Flat
open Oler MeasureTheory Real Metric Finset Charts

theorem hat_integrable {L : ℝ} (hl : 0 < L) (i : Grid) :
    Integrable (fun p => hat L p i) volume := by
  let S := closedBall (L • point i) (2*L)
  have hm : MeasurableSet S := measurableSet_closedBall
  have hf : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hi := (integrableOn_const (C := (1:ℝ)) hf).integrable_indicator hm
  refine hi.mono' (hat_cont L i).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro p
  rw [Real.norm_of_nonneg (hat_nn ..)]
  by_cases h : 0 < hat L p i
  · have hp : p ∈ S := mem_closedBall.mpr ((dist_comm _ _).le.trans (hat_range hl h))
    rw [Set.indicator_of_mem hp]
    exact hat_le ..
  exact (le_of_not_gt h).trans (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

def scale (l : ℕ) (i : Grid) : Grid := fun k => l * i k
theorem scale_point (l : ℕ) (i : Grid) : point (scale l i) = (l:ℝ) • point i := by
  apply PiLp.ext
  intro k
  change (((l:ℤ)*i k:ℤ):ℝ) = (l:ℝ)*(i k:ℝ)
  push_cast
  rfl

theorem scale_inj {l : ℕ} (hl : 0 < l) : Function.Injective (scale l) := by
  intro i k h
  funext u
  exact mul_left_cancel₀ (show (l:ℤ) ≠ 0 by omega) (congrFun h u)

def Region (D : Set Space) (L : ℝ) (i : Grid) (U : Set Space) :=
  U = D ∨ ∃ x m, x ∈ frontier D ∧ Inward D x m ∧
    dist (L • point i) x ≤ 10*L ∧ U = half x m

variable {K : Set Space} {t C : ℝ} {l : ℕ}

theorem total_gap (a : Charts K t (100*l) C) (hl : 0 < l)
    (G : Finset Grid) (U : Grid → Set Space)
    (h : ∀ i ∈ G, Region (dilate K t) l i (U i)) :
    (∑ i ∈ G, (inside (U i) l i - inside (dilate K t) l i)) ≤
      12*π*(100*l)^2*(C*t) := by
  let b := fun j => if j ∈ a.J then a.ctl.e j else 0
  have hs : (∑ i ∈ G, b (scale l i)) ≤ C*t := by
    rw [← sum_image (scale_inj hl).injOn]
    unfold b
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
      (fun j hj _ => a.ctl.nn j hj)).trans a.ctl.total
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 12*π*(100*l)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rcases h i hi with he|⟨x,m,hx,hb,hd,he⟩
  · rw [he,sub_self]
    exact mul_nonneg (by positivity) (by unfold b; split; exact a.ctl.nn _ (by assumption); exact le_rfl)
  have hj : scale l i ∈ a.J := by
    change scale l i ∈ (a.J : Set Grid)
    rw [a.exact_band]
    exact ⟨x,hx,by rw [scale_point]; linarith [(Nat.cast_nonneg (α := ℝ) l)]⟩
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  have hw := a.gap_le hp (by linarith) hj (scale_point l i) hb
    (by rw [scale_point]; linarith)
  rw [gap,setIntegral_sdiff a.closed.measurableSet (hat_integrable hp i).integrableOn
    (show dilate K t ⊆ half x m from fun _ hp' => hb.lower _ hp')] at hw
  rw [he,show b (scale l i) = a.ctl.e (scale l i) from ite_eq_left hj]
  exact hw

/-- Each region is D or a supporting half-space restricted to the window. No total error bound is assumed. -/
structure LocalWindows (D : Set Space) (X : Finset Space) (l : ℕ) (s e₁ e₂ : ℝ) where
  w : Boundary X s e₁
  length : w.L = l
  fine : Fine w e₂
  cover : ∀ p ∈ D, cube w.L p ⊆ w.G
  U : Grid → Set Space
  chart : ∀ i ∈ w.G, Region D l i (U i)
  balance : ∀ i ∈ w.G, ∑ j ∈ fine.J, fine.part j i =
    2*(∑ p ∈ X, hat w.L p i) - (∑ p ∈ w.shallow i, hat w.L p i) -
      2*√2*inside (U i) l i + w.loss i

def wallCoeff (l : ℕ) (C : ℝ) := 2*√2*(12*π*(100*l)^2*C)

def assemble {s e₁ e₂ : ℝ} {X : Finset Space}
    (a : Charts K t (100*l) C) (hl : 0 < l)
    (d : LocalWindows (dilate K t) X l s e₁ e₂) :
    Scheme (dilate K t) X s e₁ e₂ (wallCoeff l C * t) where
  w := d.w
  fine := d.fine
  cover := d.cover
  gap i := inside (d.U i) l i - inside (dilate K t) l i
  wall := by
    unfold wallCoeff
    rw [mul_assoc (2*√2),mul_assoc _ C t]
    exact mul_le_mul_of_nonneg_left (total_gap a hl _ _ d.chart) (by positivity)
  expand i hi := by
    rw [d.balance i hi,d.length]
    ring

def Construction (r s : ℝ) : Prop :=
  ∃ (l : ℕ) (t₀ c₁ c₂ : ℝ), 0 < l ∧ ∀ K, Body K → Roundness r s K →
    ∀ t : ℝ, 1 ≤ t → t₀ ≤ t → ∀ X, Fits K t X →
      ∀ _a : Charts K t (100*l) (coeff r s (100*l)),
        Nonempty (LocalWindows (dilate K t) X l (S K*t^2) (c₁*t) (c₂*t))

theorem family {r s : ℝ} (hr : 0 < r) (hrs : r < s) (h : Construction r s) :
    Family r s := by
  obtain ⟨l,u,c,d,hl,h⟩ := h
  refine ⟨max u (20*(100*l)),c,d,wallCoeff l (coeff r s (100*l)),?_⟩
  intro K hk hK t ht hu X hx
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨a⟩ := lemma41 hk hr hrs hK (by linarith : 1 ≤ 100*(l:ℝ)) (max_le_iff.mp hu).2
  obtain ⟨w⟩ := h K hk hK t ht (max_le_iff.mp hu).1 X hx a
  exact ⟨assemble a hl w⟩

theorem linear {r s : ℝ} (hr : 0 < r) (hrs : r < s) (h : Construction r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t :=
  Fold.linear (family hr hrs h)
end Liu.Fold.Flat
end
end
