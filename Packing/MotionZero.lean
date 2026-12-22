module

public import Packing.MotionPlane

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## MotionDual — Bounded continuous tests of signed measures, additivity and oscillation -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {φ ψ w w' : Space → ℝ} {μ ν : SM}

structure Bdd (φ : Space → ℝ) : Prop where
  cont : Continuous φ
  small : ∀ x, ‖φ x‖ ≤ 1

theorem Bdd.int (h : Bdd φ) (P : Measure Space) [IsFiniteMeasure P] : Integrable φ P :=
  Integrable.of_bound h.cont.aestronglyMeasurable 1 (Eventually.of_forall h.small)

def eval (μ : SM) (φ : Space → ℝ) :=
  (∫ x, φ x ∂Raw.positive μ) - ∫ x, φ x ∂Raw.negative μ

def variation (μ : SM) :=
  (Raw.positive μ).real Set.univ + (Raw.negative μ).real Set.univ

theorem eval_eq (h : Bdd φ) (P Q : Measure Space) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : ∀ F, MeasurableSet F → P.real F - Q.real F = μ F) :
    eval μ φ = (∫ x, φ x ∂P) - (∫ x, φ x ∂Q) := by
  have ht : Raw.positive μ + Q = P + Raw.negative μ := by
    apply Measure.ext
    intro F hf
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (Raw.positive μ + Q).real F = (P + Raw.negative μ).real F
    rw [measureReal_add_apply,measureReal_add_apply]
    linarith only [he F hf,Raw.diff μ hf]
  have hh := congrArg (fun M : Measure Space => ∫ x, φ x ∂M) ht
  rw [integral_add_measure (h.int _) (h.int _),integral_add_measure (h.int _) (h.int _)] at hh
  unfold eval
  linarith only [hh]

theorem eval_sub (h : Bdd φ) (μ ν : SM) : eval (μ-ν) φ = eval μ φ - eval ν φ := by
  rw [eval_eq h (Raw.positive μ + Raw.negative ν) (Raw.negative μ + Raw.positive ν) (by
    intro F hf
    rw [measureReal_add_apply,measureReal_add_apply,sub_apply,← Raw.diff μ hf,← Raw.diff ν hf]
    ring),integral_add_measure (h.int _) (h.int _),integral_add_measure (h.int _) (h.int _)]
  unfold eval
  ring

theorem eval_bound (h : Bdd φ) (μ : SM) : |eval μ φ| ≤ variation μ := by
  have hh (P : Measure Space) [IsFiniteMeasure P] : |∫ x, φ x ∂P| ≤ P.real Set.univ := by
    simpa only [Real.norm_eq_abs,one_mul] using
      (norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall h.small))
  exact (abs_sub ..).trans (add_le_add (hh _) (hh _))

theorem vary (h : Bdd φ) (h' : Bdd ψ)
    (hp : ∀ᵐ p ∂Raw.positive μ, |φ p - ψ p| ≤ e)
    (hn : ∀ᵐ p ∂Raw.negative μ, |φ p - ψ p| ≤ e) :
    |eval μ φ - eval μ ψ| ≤ e * variation μ := by
  have hh (P : Measure Space) [IsFiniteMeasure P] (hc : ∀ᵐ p ∂P, |φ p - ψ p| ≤ e) :
      |(∫ x, φ x ∂P) - ∫ x, ψ x ∂P| ≤ e * P.real Set.univ := by
    rw [← integral_sub (h.int _) (h'.int _),← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (hc.mono fun x hx => by rwa [Real.norm_eq_abs])
  rw [eval,eval,sub_sub_sub_comm,variation,mul_add]
  exact (abs_sub ..).trans (add_le_add (hh _ hp) (hh _ hn))

theorem var_bound (h : ∀ F, MeasurableSet F → |μ F| ≤ B) : variation μ ≤ 2*B := by
  obtain ⟨i,hi,_,_,hp,hn⟩ := μ.toJordanDecomposition_spec
  rw [variation,Raw.positive,Raw.negative,hp,hn,
    SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ,Set.inter_univ,Set.inter_univ]
  linarith only [(abs_le.mp (h _ hi)).2,(abs_le.mp (h _ hi.compl)).1]

end Liu.Fold.Align

/-! ## MotionBounds — Bounding the cost of moving labels by variation inside the two balls -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {φ ψ w w' : Space → ℝ} {μ ν : SM}
variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)
include hc

def Pair (w : Space → ℝ) (x y : Space) :=
  ∀ p, w p ≠ 0 → dist p x ≤ 2 ∨ dist p y ≤ 2

theorem double_bound (hd : Pair w x y) (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (hf : MeasurableSet F) : |weighted hy w F| ≤ 2*Split.uniform := by
  let a := fun p => if dist p x ≤ 2 then w p else 0
  let b := fun p => if dist p x ≤ 2 then 0 else w p
  have ha : InBall x a := by
    unfold InBall a
    refine ⟨fun p => ?_,fun p => ?_,fun p h => ?_⟩
    · split <;> simp [(hw p).1]
    · split <;> simp [(hw p).2]
    split at h
    · exact mem_closedBall.mpr (by assumption)
    contradiction
  have hb : InBall y b := by
    unfold InBall b
    refine ⟨fun p => ?_,fun p => ?_,fun p h => ?_⟩
    · split <;> simp [(hw p).1]
    · split <;> simp [(hw p).2]
    split at h
    · contradiction
    exact mem_closedBall.mpr ((hd _ h).resolve_left (by assumption))
  have he : weighted hy w F = weighted hy a F + weighted hy b F := by
    simp only [weighted_eval,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold a b
    split <;> ring
  rw [he,two_mul]
  exact (abs_add_le ..).trans (add_le_add (weighted_bound hy hc ha hf) (weighted_bound hy hc hb hf))

theorem positive_part (hd : Pair w x y) (hw' : ∀ p, 0 ≤ w' p) (he : 0 < e)
    (hh : ∀ p, w p ≠ 0 → w p - w' p ≤ e) (hf : MeasurableSet F) :
    |weighted hy (fun p => max (w p - w' p) 0) F| ≤ e * (2*Split.uniform) := by
  let a := fun p => max (w p - w' p) 0 / e
  have ha (p) (hp : a p ≠ 0) : w p ≠ 0 := by
    intro h
    exact hp (by simp [a,h,max_eq_right (neg_nonpos.mpr (hw' p))])
  have hb : ∀ p, 0 ≤ a p ∧ a p ≤ 1 := by
    intro p
    by_cases h : a p = 0
    · simp [h]
    exact ⟨div_nonneg (le_max_right ..) he.le,(div_le_one he).mpr
      (max_le (hh p (ha p h)) he.le)⟩
  have ht : weighted hy (fun p => max (w p - w' p) 0) F = e * weighted hy a F := by
    rw [weighted_eval,weighted_eval,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_assoc,show e*a p = max (w p-w' p) 0 from mul_div_cancel₀ _ he.ne']
  rw [ht,abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left (double_bound hy hc (fun p h => hd _ (ha p h)) hb hf) he.le

theorem change_weight {a b : Space} (hd : Pair w x y) (hd' : Pair w' a b)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, 0 ≤ w' p) (he : 0 < e)
    (hh : ∀ p, w p ≠ 0 → w p - w' p ≤ e) (hh' : ∀ p, w' p ≠ 0 → w' p - w p ≤ e)
    (hφ : Bdd φ) :
    |eval (weighted hy w) φ - eval (weighted hy w') φ| ≤ 8*Split.uniform*e := by
  rw [← eval_sub hφ]
  refine (eval_bound hφ _).trans ?_
  rw [show 8*Split.uniform*e = 2*(e*(2*Split.uniform)+e*(2*Split.uniform)) by ring]
  apply var_bound
  intro F hf
  have heq : (weighted hy w - weighted hy w') F =
      weighted hy (fun p => max (w p - w' p) 0) F -
      weighted hy (fun p => max (w' p - w p) 0) F := by
    simp only [sub_apply,weighted_eval,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sub_mul,← sub_mul]
    congr 1
    rcases le_total (w p) (w' p) with h|h
    · rw [max_eq_right (by linarith : w p-w' p ≤ 0),max_eq_left (by linarith : 0 ≤ w' p-w p)]
      ring
    rw [max_eq_left (by linarith : 0 ≤ w p-w' p),max_eq_right (by linarith : w' p-w p ≤ 0)]
    ring
  rw [heq]
  exact (abs_sub ..).trans (add_le_add (positive_part hy hc hd hw' he hh hf)
    (positive_part hy hc hd' hw he hh' hf))

end Liu.Fold.Align

/-! ## MotionVary — Comparison of tests within distance eight of nonzero labels -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {φ ψ w w' : Space → ℝ} {μ ν : SM}
variable (hy : UnitSet Y) (hc : (Oler.Power.mesh Y hy).Certificate)
include hc

theorem local_support (hu : MeasurableSet U) (hx : ∀ p, w p ≠ 0 → closedBall p 8 ⊆ U) :
    (∀ᵐ x ∂Raw.positive (weighted hy w), x ∈ U) ∧
    (∀ᵐ x ∂Raw.negative (weighted hy w), x ∈ U) := by
  have ho (F : Set Space) (hf : MeasurableSet F) : weighted hy w (F ∩ Uᶜ) = 0 := by
    rw [weighted_eval]
    apply sum_eq_zero
    intro p _
    by_cases h : w p = 0
    · simp [h]
    rw [← at_point hy hc (hx _ h) (hf.inter hu.compl) hu,
      Set.inter_assoc,Set.compl_inter_self,Set.inter_empty,VectorMeasure.empty,mul_zero]
  obtain ⟨i,hi,_,_,h₁,h₂⟩ := (weighted hy w).toJordanDecomposition_spec
  constructor
  · rw [ae_iff]
    change Raw.positive (weighted hy w) Uᶜ = 0
    rw [Raw.positive,h₁,SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hu.compl]
    simp [ho i hi]
  rw [ae_iff]
  change Raw.negative (weighted hy w) Uᶜ = 0
  rw [Raw.negative,h₂,SignedMeasure.toMeasureOfLEZero_apply _ _ _ hu.compl]
  simp [ho iᶜ hi.compl]

theorem change_test (hd : Pair w x y) (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (hu : MeasurableSet U) (hx : ∀ p, w p ≠ 0 → closedBall p 8 ⊆ U)
    (hφ : Bdd φ) (hψ : Bdd ψ) (he : 0 ≤ e) (hh : ∀ x ∈ U, |φ x - ψ x| ≤ e) :
    |eval (weighted hy w) φ - eval (weighted hy w) ψ| ≤ 4*Split.uniform*e := by
  obtain ⟨hp,hn⟩ := local_support hy hc hu hx
  refine (vary hφ hψ (hp.mono hh) (hn.mono hh)).trans ?_
  rw [show 4*Split.uniform*e = e*(2*(2*Split.uniform)) by ring]
  exact mul_le_mul_of_nonneg_left (var_bound fun _ => double_bound hy hc hd hw) he

omit hc in
theorem local_eval (h : Bdd φ) (M : LocalMark) (G : Space → Space) (hg : Measurable G)
    (hm : ∀ F, MeasurableSet F → testSet M F = μ (G ⁻¹' F)) :
    eval μ (φ ∘ G) = (∫ x, φ x ∂M.plus) - (∫ x, φ x ∂M.minus) := by
  have he : M.plus + (Raw.negative μ).map G = (Raw.positive μ).map G + M.minus := by
    apply Measure.ext
    intro F hf
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (M.plus + (Raw.negative μ).map G).real F = ((Raw.positive μ).map G + M.minus).real F
    rw [measureReal_add_apply,measureReal_add_apply]
    have hh := hm F hf
    rw [testSet,← Raw.diff _ (hf.preimage hg)] at hh
    simp only [measureReal_def,Measure.map_apply hg hf] at hh ⊢
    linarith only [hh]
  have hh := congrArg (fun P : Measure Space => ∫ x, φ x ∂P) he
  rw [integral_add_measure (h.int _) (h.int _),integral_add_measure (h.int _) (h.int _),
    integral_map hg.aemeasurable h.cont.aestronglyMeasurable,
    integral_map hg.aemeasurable h.cont.aestronglyMeasurable] at hh
  simp only [eval,Function.comp_apply]
  linarith only [hh]

end Liu.Fold.Align

/-! ## MotionClose — Uniform localization of active labels in noninterior windows -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


open Rim
theorem slope (v : Atlas D Y L) (i : Grid) (p q : Space) :
    v.depth i p - v.depth i q ≤ dist p q := by
  unfold Atlas.depth height
  rw [← inner_sub_left,sub_sub_sub_cancel_right,dist_eq_norm]
  exact (real_inner_le_norm ..).trans (by rw [(v.chart i).unit,mul_one])

theorem folded_depth (v : Atlas D Y L) (i : Grid) (p : Space) :
    0 ≤ v.depth i (project v i p) ∧
    dist p (project v i p) ≤ 2 * v.depth i (project v i p) := by
  let x := (v.chart i).x
  let n := (v.chart i).n
  have hn : ‖n‖ = 1 := (v.chart i).unit
  change 0 ≤ height x n (Flat.fold x n p) ∧ dist p (Flat.fold x n p) ≤ 2*height x n (Flat.fold x n p)
  rcases le_total 0 (height x n p) with hp|hp
  · rw [Flat.fold,max_eq_right (by linarith : -height x n p ≤ 0),mul_zero,zero_smul,add_zero,dist_self]
    exact ⟨hp,by linarith⟩
  have he : Flat.fold x n p = Flat.mirror x n p := by
    rw [Flat.fold,max_eq_left (by linarith : 0 ≤ -height x n p),mul_neg,neg_smul,
      Flat.mirror,sub_eq_add_neg]
  rw [he,flip hn]
  refine ⟨by linarith,?_⟩
  rw [Flat.mirror,dist_eq_norm,sub_sub_cancel,norm_smul,hn,mul_one,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : 2*height x n p ≤ 0)]
  linarith

theorem pair_labels (v : Atlas D Y L) (hv : Regular v) (i j : Grid) :
    ∃ y, Pair (labels v i j) (point j) y := by
  obtain ⟨w,f,hx,hg,_⟩ := gathered (hv.phys i)
  refine ⟨f (turn (f.symm (point j))),?_⟩
  intro p hp
  obtain ⟨q,rfl⟩ := f.surjective p
  rw [labels,reflected_fold v hg] at hp
  have hh := hit hp
  rw [send] at hh
  rcases le_total 0 (level q) with h|h
  · left; rwa [fold_right h] at hh
  right
  rw [fold_left h,← f.apply_symm_apply (point j),f.dist_eq] at hh
  rw [f.dist_eq]
  have h' : dist (turn (turn q)) (turn (f.symm (point j))) = dist (turn q) (f.symm (point j)) :=
    turnLinear.dist_map ..
  rwa [← h',turn_turn] at hh

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)
variable (hd : ¬ Deep v j)
include hv hj he hd

theorem maps (hi : i ∈ activeGrid v j) (hk : k ∈ activeGrid v j)
    (hp : dist p (point j) ≤ 50) :
    |v.depth i p-v.depth k p| ≤ 4*u.ctl.e j ∧
    dist (project v i p) (project v k p) ≤ 10*u.ctl.e j := by
  obtain ⟨hx,hm⟩ := touch_range v hv.toCoherent (mem_filter.mp hi).2 (all_touch u v hd hi)
  obtain ⟨hz,hn⟩ := touch_range v hv.toCoherent (mem_filter.mp hk).2 (all_touch u v hd hk)
  have ht := u.compare hj (he.trans u.large) hx hm hz hn
    (show dist (point j) p ≤ 100*L by linarith [dist_comm p (point j),v.large])
  exact ⟨ht.2.1,ht.2.2.2⟩

theorem near_label (hi : i ∈ activeGrid v j) (hp : labels v i j p ≠ 0) :
    dist p (point j) ≤ 40 := by
  have h := hd
  unfold Deep at h
  push Not at h
  obtain ⟨k,hk,q,hq,hq'⟩ := h
  have hs := (abs_le.mp (maps u v hv hj he hd hi hk (p := q) (by linarith)).1).2
  have hf := mem_closedBall.mp ((fine_in j).2.2 (project v i p) hp)
  linarith [slope v i (project v i p) q,(folded_depth v i p).2,
    dist_triangle p (project v i p) (point j),dist_triangle_right (project v i p) q (point j)]

end Liu.Fold.Align

/-! ## MotionCost — Linear bounds for both rotation errors at a fixed packing -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


open Rim

def taskFun (v : Atlas D Y L) (i k : Grid) (p : Space) := hat L (project v i p) k

theorem hat_short (hl : 1 ≤ L) (x y : Space) (i : Grid) :
    |hat L x i - hat L y i| ≤ 2 * dist x y := by
  have h (a b : Space) : hat L a i - hat L b i ≤ 2 * dist a b := by
    refine (hat_diff (by linarith : 0 < L) a b i).trans ?_
    apply div_le_of_le_mul₀ (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right (show √3 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num) dist_nonneg).trans
      (le_mul_of_one_le_right (by positivity) hl)
  exact abs_sub_le_iff.mpr ⟨h x y,by simpa [dist_comm y x] using h y x⟩

theorem test_bdd (v : Atlas D Y L) (hv : Regular v) (i k : Grid) : Bdd (taskFun v i k) :=
  ⟨(hat_cont L k).comp (projection v hv i).continuous,fun p =>
    (Real.norm_of_nonneg (hat_nn L (project v i p) k)).trans_le (hat_le ..)⟩

theorem formula (v : Atlas D Y L) (hv : Regular v) (hw : WeightedKissing)
    (hs : SaturatedScores Marchal.hminus) (i j k : Grid) :
    ((v.windows i).gather j).test L k =
      eval (weighted (separated_copies v i) (labels v i j)) (taskFun v i k) := by
  have h : Bdd (fun p => hat L p k) :=
    ⟨hat_cont L k,fun p => (Real.norm_of_nonneg (hat_nn L p k)).trans_le (hat_le ..)⟩
  exact (local_eval h _ _ (projection v hv i).continuous.measurable
    (μ := weighted (separated_copies v i) (labels v i j))
    (fun _ hf => physical_eval v hw hs hv i j hf)).symm

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)
variable (hd : ¬ Deep v j)
include hv hj he hd

theorem label_error (hi : i ∈ activeGrid v j) (hk : k ∈ activeGrid v j)
    (p : Space) (hp : labels v i j p ≠ 0) :
    labels v i j p - labels v k j p ≤ 20*u.ctl.e j := by
  have hh := near_label u v hv hj he hd hi hp
  have hm := (maps u v hv hj he hd hi hk (p := p) (by linarith)).2
  exact (le_abs_self _).trans ((hat_short (le_refl 1) (project v i p) (project v k p) j).trans
    (by linarith))

theorem cost (hy : UnitSet X) (hc : (Oler.Power.mesh X hy).Certificate)
    (hi : i ∈ activeGrid v j) (hk : k ∈ activeGrid v j) (hl : 0 < u.ctl.e j) (m : Grid) :
    |eval (weighted hy (labels v i j)) (taskFun v i m) -
      eval (weighted hy (labels v k j)) (taskFun v k m)| ≤ 240*Split.uniform*u.ctl.e j := by
  obtain ⟨a,ha⟩ := pair_labels v hv i j
  obtain ⟨b,hb⟩ := pair_labels v hv k j
  have h₁ := change_weight hy hc ha hb (fun _ => hat_nn ..) (fun _ => hat_nn ..)
    (show 0 < 20*u.ctl.e j by positivity)
    (label_error u v hv hj he hd hi hk) (label_error u v hv hj he hd hk hi) (test_bdd v hv i m)
  have h₂ : ∀ p, labels v k j p ≠ 0 → closedBall p 8 ⊆ closedBall (point j) 50 := by
    intro p hp x hx
    exact mem_closedBall.mpr (by
      linarith [near_label u v hv hj he hd hk hp,mem_closedBall.mp hx,dist_triangle x p (point j)])
  have h₃ := change_test hy hc hb (fun p => ⟨hat_nn ..,hat_le ..⟩)
    measurableSet_closedBall h₂ (test_bdd v hv i m) (test_bdd v hv k m)
    (show 0 ≤ 20*u.ctl.e j by positivity) (fun x hx =>
      (hat_short (show 1 ≤ L by linarith [v.large]) (project v i x) (project v k x) m).trans
        (by linarith [(maps u v hv hj he hd hi hk (mem_closedBall.mp hx)).2]))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end Liu.Fold.Align

/-! ## MotionZero — Exclusion of flat and interior defects with a uniform window count -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


open Rim

theorem active_count (v : Atlas D Y L) (j : Grid) :
    (activeGrid v j).card ≤ Flat.multiplicity 3 := by
  apply le_trans _ (Flat.count v.G (L⁻¹ • point j) 3)
  apply card_le_card
  intro k hk
  obtain ⟨hG,hr⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hG,?_⟩
  apply le_of_mul_le_mul_left _ v.positive
  rw [← Real.norm_of_nonneg v.positive.le,← dist_smul₀,Real.norm_of_nonneg v.positive.le,
      smul_inv_smul₀ v.positive.ne']
  unfold reach at hr
  linarith [v.positive]

theorem has_active (v : Atlas D Y L) (h : 0 < flux v j) : (activeGrid v j).Nonempty := by
  by_contra hn
  rw [compact_flux] at h
  change 0 < ∑ k ∈ activeGrid v j, _ at h
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
  exact lt_irrefl _ h

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)
variable (hd : ¬ Deep v j)
include hv hj he hd

theorem flat_zero (hz : u.ctl.e j = 0) : flux v j = 0 := by
  refine cancel_common u v hv hj he fun i hi k hk => ?_
  obtain ⟨hx,hm⟩ := touch_range v hv.toCoherent (mem_filter.mp hi).2 (all_touch u v hd hi)
  obtain ⟨ha,hn⟩ := touch_range v hv.toCoherent (mem_filter.mp hk).2 (all_touch u v hd hk)
  obtain ⟨hr,ht,_⟩ := u.compare hj (he.trans u.large) hx hm ha hn
    (show dist (point j) (point j) ≤ 100*L by rw [dist_self];linarith [u.large])
  rw [hz] at hr ht
  have heq : (v.chart i).n = (v.chart k).n := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hr (by linarith [u.large])) (norm_nonneg _)))
  have ht' := sub_eq_zero.mp (abs_nonpos_iff.mp (show
    |height (v.chart i).x (v.chart i).n (point j) - height (v.chart k).x (v.chart k).n (point j)| ≤ 0
    by linarith))
  have h : v.depth i = v.depth k := by
    funext p
    unfold Atlas.depth height
    unfold height at ht'
    rw [inner_sub_left,inner_sub_left,heq] at ht' ⊢
    linarith
  rw [hv.same _ _ h]

omit hd in
theorem boundary_only (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hp : 0 < flux v j) :
    ¬ Deep v j ∧ 0 < u.ctl.e j := by
  have hd : ¬ Deep v j := fun h => hp.ne' (deep_zero u v hv hj he hw hs hy h)
  exact ⟨hd,lt_of_le_of_ne (u.ctl.nn _ hj) fun h => hp.ne' (flat_zero u v hv hj he hd h.symm)⟩

end Liu.Fold.Align
