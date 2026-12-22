module

public import Packing.TightFailure
public import Packing.TurnRank

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## LimitSamples — An unbounded subsequence of counterexamples with a common labeling -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def rate (m : ℕ) : ℝ := 1/((m:ℝ)+1)
theorem rate_pos (m : ℕ) : 0 < rate m := by unfold rate;positivity
theorem rate_limit : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Witness (r : ℝ) (m : ℕ) where
  z : Space
  X : Finset Space
  Y : Finset Space
  hx : Sample X z r (rate m)
  hy : Sample Y z r (rate m)
  e : ℝ
  pos : 0 < e
  tiny : e < rate m
  σ : ↥X ≃ ↥Y
  close : ∀ p, dist p.val (σ p).val ≤ 10*e
  w : Space → ℝ
  φ : Space → ℝ
  tests : Probe z w φ
  gap : m*e < eval (weighted hx.unit w) φ - eval (weighted hy.unit w) φ

theorem witnesses (h : ∀ m : ℕ, Failure r (rate m) m) : Nonempty (∀ m, Witness r m) := by
  have hh (m : ℕ) : Nonempty (Witness r m) := by
    obtain ⟨z,X,Y,hx,hy,e,hp,he,⟨σ,hσ⟩,w,φ,ht,hg⟩ := h m
    exact ⟨⟨z,X,Y,hx,hy,e,hp,he,σ,hσ,w,φ,ht,hg⟩⟩
  exact ⟨fun m => Classical.choice (hh m)⟩

structure Listing (r : ℝ) (N m : ℕ) extends Witness r m where
  idx : Fin N ≃ ↥X

theorem by_size (hr : 0 ≤ r) (H : ∀ m, Witness r m) :
    ∃ N ≤ Mesh.siteCap (r+4), ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Nonempty (∀ m, Listing r N (u m)) := by
  let c := fun m => (⟨(H m).X.card, Nat.lt_succ_of_le ((H m).hx.cap hr)⟩ :
    Fin (Mesh.siteCap (r+4)+1))
  obtain ⟨n,hn⟩ := Finite.exists_infinite_fiber c
  have hh (m : ℕ) : ∃ b, c b = n ∧ m < b := (Set.infinite_coe_iff.mp hn).exists_gt m
  choose u hu h using hh
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun m => (h m).le) tendsto_id
  refine ⟨n.val,Nat.le_of_lt_succ n.isLt,u,ht,⟨fun m => ⟨H (u m),?_⟩⟩⟩
  have he : (H (u m)).X.card = n.val := congrArg Fin.val (hu m)
  exact (Fin.castOrderIso he.symm).toEquiv.trans (H (u m)).X.equivFin.symm

def Listing.coords (a : Listing r N m) (i : Fin N) := (a.idx i).val - a.z

theorem Listing.compact (a : Listing r N m) (i : Fin N) :
    a.coords i ∈ closedBall (0:Space) (r+4) := by
  rw [mem_closedBall,dist_zero_right,Listing.coords,← dist_eq_norm]
  exact a.hx.bounded _ (a.idx i).property

theorem Listing.sep (a : Listing r N m) {i k : Fin N} (h : i ≠ k) :
    1 ≤ ‖a.coords i - a.coords k‖ ^ 2 := by
  rw [coords,coords,sub_sub_sub_cancel_right]
  exact a.hx.unit (a.idx i).property (a.idx k).property
    (fun he => h (a.idx.injective (Subtype.ext he)))

end Liu.Fold.Align

/-! ## LimitZero — Continuity of weighted kissing sums and equality at all interior limit sites -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def slack (x : Fin N → Space) (i : Fin N) :=
  12 + kiss 0 - ∑ k, Oler.Local.value (x i) (x k)

theorem Listing.loss (a : Listing r N m) (i : Fin N) :
    slack a.coords i = kappa a.X (a.idx i).val := by
  have h (k) : Oler.Local.value (a.coords i) (a.coords k) =
      Oler.Local.value (a.idx i).val (a.idx k).val := by
    rw [Oler.Local.value,Oler.Local.value,coords,coords,sub_sub_sub_cancel_right]
  simp only [slack,h]
  rw [a.idx.sum_comp (fun p => Oler.Local.value (a.idx i).val p.val),
    sum_coe_sort a.X (Oler.Local.value (a.idx i).val),← add_sum_erase _ _ (a.idx i).property,kappa]
  simp only [Oler.Local.value,sub_self,norm_zero]
  ring

theorem slack_cont (i : Fin N) : Continuous (fun x : Fin N → Space => slack x i) := by
  unfold slack Oler.Local.value kiss
  fun_prop

structure Exact (r : ℝ) (x : Fin N → Space) : Prop where
  bounded : ∀ i, ‖x i‖ ≤ r+4
  apart : ∀ i k, i ≠ k → 1 ≤ ‖x i-x k‖^2
  zero : ∀ i, ‖x i‖ < r → slack x i = 0

theorem zero_limit (hw : WeightedKissing) {u : ℕ → ℕ} (ht : Tendsto u atTop atTop)
    (a : ∀ m, Listing r N (u m)) {x : Fin N → Space}
    (hx : Tendsto (fun m => (a m).coords) atTop (𝓝 x)) : Exact r x := by
  have hi := tendsto_pi_nhds.mp hx
  refine ⟨fun i => le_of_tendsto' (hi i).norm fun m => ?_,fun i k h => ?_,fun i h => ?_⟩
  · simpa using (mem_closedBall.mp ((a m).compact i))
  · exact ge_of_tendsto' (((hi i).sub (hi k)).norm.pow 2) fun m => (a m).sep h
  have hl := (slack_cont i).continuousAt.tendsto.comp hx
  have hη := rate_limit.comp ht
  refine le_antisymm (le_of_tendsto_of_tendsto hl hη ?_) (ge_of_tendsto' hl fun m => ?_)
  · filter_upwards [(hi i).norm.eventually (gt_mem_nhds h)] with m hm
    change slack (a m).coords i ≤ rate (u m)
    rw [Listing.loss]
    refine ((a m).hx.loss _ ((a m).idx i).property ?_).le
    rw [dist_eq_norm]
    exact hm.le
  change 0 ≤ slack (a m).coords i
  rw [Listing.loss]
  exact hw _ (a m).hx.unit _ ((a m).idx i).property

end Liu.Fold.Align

/-! ## LimitRegular — Pointwise local Lipschitz estimates at equality configurations suffice without a common radius or constant -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def CloseTo (x : Fin N → Space) (z : Space) (a : Fin N ≃ ↥X) (δ : ℝ) :=
  ∀ i, dist ((a i).val - z) (x i) < δ

def LocalLaw (x : Fin N → Space) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧
    ∀ (z : Space) (X Y : Finset Space) (hx : UnitSet X) (hy : UnitSet Y)
      (a : Fin N ≃ ↥X) (b : Fin N ≃ ↥Y),
      CloseTo x z a δ → CloseTo x z b δ →
      ∀ e : ℝ, 0 < e → (∀ i, dist (a i).val (b i).val ≤ 10*e) →
      ∀ w φ, Probe z w φ →
        eval (weighted hx w) φ - eval (weighted hy w) φ ≤ B*e

theorem not_regular {u : ℕ → ℕ} (ht : Tendsto u atTop atTop)
    (a : ∀ m, Listing r N (u m)) {x : Fin N → Space}
    (hx : Tendsto (fun m => (a m).coords) atTop (𝓝 x)) : ¬ LocalLaw x := by
  rintro ⟨δ,B,hδ,hb,H⟩
  have hr := (rate_limit.comp ht).eventually (gt_mem_nhds (show 0 < δ/20 by positivity))
  have hn := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).eventually (eventually_ge_atTop B)
  have he := hx.eventually (Metric.ball_mem_nhds x (show 0 < δ/2 by positivity))
  obtain ⟨m,hm,h₁,h₂⟩ := (he.and (hr.and hn)).exists
  let t := a m
  have h₃ : dist t.coords x < δ/2 := mem_ball.mp hm
  have h₄ := (dist_pi_le_iff (show 0 ≤ δ/2 by positivity)).mp h₃.le
  have h₅ : t.e < δ/20 := t.tiny.trans h₁
  have hx' : CloseTo x t.z t.idx δ := fun i => lt_of_le_of_lt (h₄ i) (by linarith)
  have hy' : CloseTo x t.z (t.idx.trans t.σ) δ := by
    intro i
    have hh := dist_triangle_left ((t.σ (t.idx i)).val - t.z) (x i) (t.coords i)
    change dist ((t.σ (t.idx i)).val - t.z) (x i) < δ
    have hd : dist (t.coords i) ((t.σ (t.idx i)).val - t.z) ≤ 10*t.e := by
      rw [Listing.coords,dist_sub_right]
      exact t.close _
    linarith [h₄ i]
  have h := H _ _ _ t.hx.unit t.hy.unit _ _ hx' hy' t.e t.pos
    (fun i => t.close (t.idx i)) _ _ t.tests
  exact t.gap.not_ge (h.trans (mul_le_mul_of_nonneg_right h₂ t.pos.le))

theorem limit_failure (hw : WeightedKissing) (hr : 52 ≤ r)
    (hf : ∀ m : ℕ, Failure r (rate m) m) :
    ∃ N ≤ Mesh.siteCap (r+4), ∃ x : Fin N → Space, Exact r x ∧ ¬ LocalLaw x := by
  obtain ⟨H⟩ := witnesses hf
  obtain ⟨N,hN,u,hu,⟨a⟩⟩ := by_size (by linarith : 0 ≤ r) H
  have hc : IsCompact {x : Fin N → Space | ∀ i, x i ∈ closedBall 0 (r+4)} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  obtain ⟨x,_,v,hv,hx⟩ := hc.tendsto_subseq (x := fun m => (a m).coords)
    (fun m i => (a m).compact i)
  have ht := hu.comp hv.tendsto_atTop
  exact ⟨N,hN,x,zero_limit hw ht (fun m => a (v m)) hx,not_regular ht (fun m => a (v m)) hx⟩

theorem stable_of_local (hw : WeightedKissing) (hr : 52 ≤ r)
    (hl : ∀ N ≤ Mesh.siteCap (r+4), ∀ x : Fin N → Space, Exact r x → LocalLaw x) :
    Stable := by
  by_contra hn
  have hh (m : ℕ) : Failure r (rate m) m :=
    by_contradiction fun h => hn ⟨r,_,_,hr,rate_pos m,Nat.cast_nonneg m,h⟩
  obtain ⟨N,hN,x,hx,h⟩ := limit_failure hw hr hh
  exact h (hl N hN x hx)

end Liu.Fold.Align

/-! ## LimitSet — Reconstructing a finite equality packing and ruling out an empty test region -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def cloud (x : Fin N → Space) := univ.image x

namespace Exact
variable {x : Fin N → Space} (h : Exact r x)
include h

theorem inj : Function.Injective x := by
  intro i k he
  by_contra hn
  have hh := h.apart i k hn
  rw [he,sub_self,norm_zero] at hh
  norm_num at hh

theorem unit : UnitSet (cloud x) := by
  intro a ha b hb hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  exact h.apart i k (fun e => hn (congrArg x e))

theorem tight (hp : p ∈ cloud x) (hd : ‖p‖ < r) : kappa (cloud x) p = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have hh := h.zero i hd
  have he : (∑ p ∈ cloud x, Oler.Local.value (x i) p) =
      ∑ k, Oler.Local.value (x i) (x k) := sum_image h.inj.injOn
  rw [slack,← he] at hh
  change 12 + kiss 0 - ∑ p ∈ cloud x, Oler.Local.value (x i) p = 0 at hh
  rw [← add_sum_erase _ _ hp] at hh
  simp only [Oler.Local.value,sub_self,norm_zero] at hh
  unfold kappa Oler.Local.value
  linarith only [hh]
end Exact

theorem anchor (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    {x : Fin N → Space} (h : ¬ LocalLaw x) : ∃ p ∈ cloud x, ‖p‖ ≤ 53 := by
  by_contra! hn
  apply h
  refine ⟨1,0,one_pos,le_rfl,?_⟩
  intro z X Y hx hy a b ha hb e _ _ w φ hp
  have aux (T : Finset Space) (g : Fin N ≃ ↥T) (hg : CloseTo x z g 1) (p : Space)
      (hd : dist p z ≤ 52) : p ∉ T := by
    intro ht
    obtain ⟨i,he⟩ := g.surjective ⟨p,ht⟩
    have hi := hg i
    rw [he,dist_comm,dist_eq_norm] at hi
    have hl := norm_le_norm_sub_add (x i) (p-z)
    rw [dist_eq_norm] at hd
    change ‖x i - (p-z)‖ < 1 at hi
    linarith [hn (x i) (mem_image_of_mem _ (mem_univ i))]
  have he := trim hw hs hx hy (le_refl 52)
    (fun p hd => iff_of_false (aux X a ha p hd) (aux Y b hb p hd)) hp
  rw [he,sub_self,zero_mul]

end Liu.Fold.Align

/-! ## LimitCover — No interior holes at zero deficit and persistence of strict coverage -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

variable {x : Fin N → Space}

theorem filled (hw : WeightedKissing) (h : Exact r x) (hr : 55 ≤ r)
    (hn : ∃ p ∈ cloud x, ‖p‖ ≤ 53) (hy : y ∈ closedBall (0:Space) (r-2)) :
    ∃ i, dist y (x i) < 1 := by
  let A := ⋃ i, closedBall (x i) 1
  let B := (⋃ i, ball (x i) 1)ᶜ
  have ha : IsClosed A := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hb : IsClosed B := (isOpen_iUnion fun _ => isOpen_ball).isClosed_compl
  have hu : closedBall (0:Space) (r-2) ⊆ A ∪ B := by
    intro z _
    by_cases hz : z ∈ ⋃ i, ball (x i) 1
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact Or.inl (Set.mem_iUnion.mpr ⟨i,ball_subset_closedBall hi⟩)
    exact Or.inr hz
  obtain ⟨p,hp,h₀⟩ := hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have hi : x i ∈ closedBall (0:Space) (r-2) := by
    rw [mem_closedBall,dist_zero_right];linarith
  by_contra! hm
  have hy' : y ∈ B := fun h => by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact (hm i).not_gt (mem_ball.mp hi)
  obtain ⟨z,hz,hz₁,hz₂⟩ := isPreconnected_closed_iff.mp
    (convex_closedBall (0:Space) (r-2)).isPreconnected A B ha hb hu
      ⟨_,hi,Set.mem_iUnion.mpr ⟨i,mem_closedBall_self zero_le_one⟩⟩ ⟨_,hy,hy'⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz₁
  have hh (k) : 1 ≤ dist z (x k) := not_lt.mp fun hk =>
    hz₂ (Set.mem_iUnion.mpr ⟨k,mem_ball.mpr hk⟩)
  have hd := le_antisymm (mem_closedBall.mp hi) (hh i)
  have hp' : x i ∈ cloud x := mem_image_of_mem _ (mem_univ _)
  have hk : kappa (cloud x) (x i) = 0 := h.tight hp' (by
    rw [← dist_zero_right]
    linarith [mem_closedBall.mp hz,dist_triangle_left (x i) (0:Space) z,dist_comm z (0:Space)])
  obtain ⟨h₁,h₂⟩ := Link.Depth.insert_once (w := z-x i) (le_refl 1) h.unit hp'
    (by rw [← dist_eq_norm,hd]) (by
      intro q hq
      obtain ⟨k,_,rfl⟩ := mem_image.mp hq
      rw [sub_sub_sub_cancel_right,← dist_eq_norm]
      nlinarith [hh k])
  have h₃ := hw _ h₁ _ (mem_insert_of_mem hp')
  rw [h₂,hk] at h₃
  norm_num [kiss] at h₃

end Liu.Fold.Align

/-! ## LimitMargin — Uniform margin and stability of strict coverage -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

variable {x : Fin N → Space}

def Covered (r : ℝ) (x : Fin N → Space) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ closedBall (0:Space) (r-2), ∃ i, dist y (x i) < 1-δ

theorem margin (hw : WeightedKissing) (h : Exact r x) (hr : 55 ≤ r)
    (hn : ∃ p ∈ cloud x, ‖p‖ ≤ 53) : Covered r x := by
  let P := (cloud x : Set Space)
  let U := closedBall (0:Space) (r-2)
  have hP : P.Nonempty := ⟨_,hn.choose_spec.1⟩
  have hU : U.Nonempty := ⟨0,mem_closedBall_self (by linarith)⟩
  have hc : Continuous (fun y => infDist y P) := by fun_prop
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn hU hc.continuousOn
  obtain ⟨i,hi⟩ := filled hw h hr hn hz
  have hh : infDist z P < 1 := (infDist_le_dist_of_mem
    (show x i ∈ P from mem_image_of_mem _ (mem_univ _))).trans_lt hi
  refine ⟨(1-infDist z P)/2,by linarith,?_⟩
  intro y hy
  have he : infDist y P ≤ infDist z P := hm hy
  obtain ⟨p,hp,hd⟩ := (infDist_lt_iff hP).mp
    (show infDist y P < 1-(1-infDist z P)/2 by linarith)
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  exact ⟨k,hd⟩

theorem robust (h : Covered r x) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (z : Space) (X : Finset Space) (a : Fin N ≃ ↥X), CloseTo x z a δ →
      ∀ y ∈ closedBall z (r-2), ∃ p ∈ X, dist y p < 1 := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro z X a ha y hy
  obtain ⟨i,hi⟩ := h (y-z) (by rw [mem_closedBall,dist_zero_right,← dist_eq_norm]; exact hy)
  refine ⟨_,(a i).property,?_⟩
  rw [← dist_sub_right y _ z]
  linarith [ha i,dist_triangle_right (y-z) ((a i).val-z) (x i)]

end Liu.Fold.Align

/-! ## LimitShell — At least twelve sites of positive weight on an equality shell, all in contact when there are twelve -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def shell (X : Finset Space) (p : Space) :=
  (X.erase p).filter fun q => ‖p-q‖ < 63/50

theorem shell_sum (h : kappa X p = 0) : ∑ q ∈ shell X p, Oler.Local.value p q = 12 := by
  unfold kappa at h
  refine (sum_subset (filter_subset _ _) ?_).trans (sub_eq_zero.mp h).symm
  intro q hq hn
  have hd : 63/50 ≤ ‖p-q‖ := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hq,hh⟩)
  rw [Oler.Local.value,kiss,max_eq_left (by linarith : (63/50-‖p-q‖)/(13/50) ≤ 0)]

theorem shell_sep (hx : UnitSet X) (hp : p ∈ X) (hq : q ∈ shell X p) : 1 ≤ ‖p-q‖ := by
  obtain ⟨hn,hq'⟩ := mem_erase.mp (mem_filter.mp hq).1
  nlinarith [hx hp hq' hn.symm,norm_nonneg (p-q)]

theorem shell_size (hx : UnitSet X) (hp : p ∈ X) (h : kappa X p = 0) :
    12 ≤ (shell X p).card := by
  have hl : (12:ℝ) ≤ ((shell X p).card:ℝ) := by
    rw [← shell_sum h]
    simpa [Oler.Local.value] using sum_le_card_nsmul _ _ 1 (fun _ hm => kiss_le_one (shell_sep hx hp hm))
  exact_mod_cast hl

theorem unit_shell (hx : UnitSet X) (hp : p ∈ X) (h : kappa X p = 0)
    (hs : (shell X p).card ≤ 12) (hq : q ∈ shell X p) : ‖p-q‖ = 1 := by
  refine le_antisymm (le_of_not_gt fun ht => ?_) (shell_sep hx hp hq)
  have he : ∑ a ∈ shell X p, Oler.Local.value p a < ∑ _a ∈ shell X p, (1:ℝ) :=
    sum_lt_sum (fun _ ha => kiss_le_one (shell_sep hx hp ha))
      ⟨q,hq,max_lt (by norm_num : (0:ℝ) < 1) (by linarith : (63/50-‖p-q‖)/(13/50) < 1)⟩
  rw [shell_sum h,sum_const,nsmul_eq_mul,mul_one] at he
  exact (not_lt_of_ge hs) (by exact_mod_cast he)

theorem remove_cost (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) (hq : q ∈ shell X p) (y : Space)
    (hy : ∀ a ∈ (insert p (shell X p)).erase q, 1 ≤ ‖y-a‖) :
    ‖p-q‖ ≤ ‖p-y‖ := by
  let T := (insert p (shell X p)).erase q
  have hT : T ⊆ X := by
    intro a ha
    rcases mem_insert.mp (mem_of_mem_erase ha) with rfl|h'
    · exact hp
    exact mem_of_mem_erase (mem_filter.mp h').1
  have ht : UnitSet T := fun _ ha _ hb hn => hx (hT ha) (hT hb) hn
  have hn := (mem_erase.mp (mem_filter.mp hq).1).1
  have hm : p ∈ T := mem_erase.mpr ⟨hn.symm,mem_insert_self ..⟩
  have he : T.erase p = (shell X p).erase q := by
    have hno : p ∉ shell X p := fun hh => (mem_erase.mp (mem_filter.mp hh).1).1 rfl
    unfold T
    rw [erase_right_comm,erase_insert hno]
  have ha : kappa T p = kiss ‖p-q‖ := by
    have hh := shell_sum h
    rw [← add_sum_erase _ _ hq] at hh
    rw [kappa,he]
    change Oler.Local.value p q + _ = _ at hh
    exact sub_eq_iff_eq_add.mpr hh.symm
  have h₀ := hy p hm
  obtain ⟨hi,hc⟩ := Link.Depth.insert_once (w := y-p) h₀ ht hm rfl (by
    intro a ha
    rw [sub_sub_sub_cancel_right]
    nlinarith [hy a ha])
  have hh := hw _ hi _ (mem_insert_of_mem hm)
  rw [hc,ha,norm_sub_rev y p,kiss,kiss,max_eq_right (by linarith [(mem_filter.mp hq).2] :
    0 ≤ (63/50-‖p-q‖)/(13/50))] at hh
  linarith [le_max_right (0:ℝ) ((63/50-‖p-y‖)/(13/50))]

end Liu.Fold.Align

/-! ## LimitBlock — Contact neighbors strictly block every inward motion of a noncontact neighbor -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

theorem blocked (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) (hq : q ∈ shell X p) (hgap : 1 < ‖p-q‖)
    (d : Space) (hd : ⟪q-p,d⟫ < 0) :
    ∃ a ∈ shell X p, ‖q-a‖ = 1 ∧ ⟪q-a,d⟫ < 0 := by
  by_contra! hn
  let T := (insert p (shell X p)).erase q
  have aux : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ T, 1 ≤ ‖q+t • d-a‖ := by
    apply (eventually_all_finset T).mpr
    intro a ha
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    have far (hh : 1 < ‖q-a‖) : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ ‖q+t • d-a‖ := by
      have hc : Continuous (fun t : ℝ => ‖q+t • d-a‖) := by fun_prop
      have h₀ : (1:ℝ) < ‖q+(0:ℝ) • d-a‖ := by simpa using hh
      exact (hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀)).mono fun _ hh => hh.le
    rcases mem_insert.mp ha with rfl|ha
    · exact far (by rwa [norm_sub_rev])
    have hh := hx (mem_of_mem_erase (mem_filter.mp hq).1)
      (mem_of_mem_erase (mem_filter.mp ha).1) ha'.symm
    rcases lt_or_eq_of_le (show 1 ≤ ‖q-a‖ by nlinarith [norm_nonneg (q-a)]) with he|he
    · exact far he
    have hu := hn a ha he.symm
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right]
    nlinarith [mul_nonneg ht'.le hu,sq_nonneg ‖t • d‖]
  have hc : Continuous (fun t : ℝ => 2*⟪q-p,d⟫ + t * ‖d‖^2) := by fun_prop
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), 2*⟪q-p,d⟫ + t * ‖d‖^2 < 0 :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t,ht,h₁,h₂⟩ := (aux.and (hu.and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin))).exists
  have hy := remove_cost hw hx hp h hq (q+t • d) ht
  rw [norm_sub_rev p q,norm_sub_rev p _,add_sub_right_comm] at hy
  have hh := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg h₂.le] at hh
  linarith only [hh,mul_neg_of_pos_of_neg h₂ h₁]

end Liu.Fold.Align

/-! ## LimitSurround — Second-order perturbations rule out tangential escape and force strict enclosure in the tangent plane -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

theorem tangent_block (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) (hq : q ∈ shell X p) (hgap : 1 < ‖p-q‖)
    (d : Space) (hu : ‖d‖ = 1) (hd : ⟪q-p,d⟫ = 0) :
    ∃ a ∈ shell X p, ‖q-a‖ = 1 ∧ ⟪q-a,d⟫ < 0 := by
  by_contra! hn
  let R := ‖q-p‖
  have hr : 1 < R := by unfold R; rwa [norm_sub_rev]
  let c := 1 / (R+R^2)
  have hr' : 0 < R := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hc' : c * (R+R^2) = 1 := one_div_mul_cancel (by positivity)
  have hd' : c*R < c*R^2 := mul_lt_mul_of_pos_left (by nlinarith) hc
  let w := fun t : ℝ => t • d - (c*t^2) • (q-p)
  have hw' (t : ℝ) : ‖w t‖^2 = t^2 + (c*t^2)^2*R^2 := by
    unfold w R
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm (q-p) d,hd,
      norm_smul,norm_smul,hu,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_pow,sq_abs,sq_abs]
    ring
  let T := (insert p (shell X p)).erase q
  have aux : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ T, 1 ≤ ‖q+w t-a‖ := by
    apply (eventually_all_finset T).mpr
    intro a ha
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    have far (hh : 1 < ‖q-a‖) : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ ‖q+w t-a‖ := by
      have hct : Continuous (fun t : ℝ => ‖q+w t-a‖) := by unfold w; fun_prop
      have h₀ : (1:ℝ) < ‖q+w 0-a‖ := by simpa [w] using hh
      exact (hct.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀)).mono fun _ hh => hh.le
    rcases mem_insert.mp ha with rfl|ha
    · exact far (by rwa [norm_sub_rev])
    have hh := hx (mem_of_mem_erase (mem_filter.mp hq).1)
      (mem_of_mem_erase (mem_filter.mp ha).1) ha'.symm
    rcases lt_or_eq_of_le (show 1 ≤ ‖q-a‖ by nlinarith [norm_nonneg (q-a)]) with he|he
    · exact far he
    have hb := hn a ha he.symm
    have hi : ⟪q-a,q-p⟫ ≤ R := (real_inner_le_norm ..).trans (by rw [← he,one_mul])
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [add_sub_right_comm,norm_add_sq_real,hw',← he]
    have hstep : 2*c*R ≤ 1 := by linarith only [hc',hd']
    have hi' : ⟪q-a,w t⟫ = t*⟪q-a,d⟫ - c*t^2*⟪q-a,q-p⟫ := by
      unfold w; rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    rw [hi']
    linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ c*t^2),
      mul_le_mul_of_nonneg_right hstep (sq_nonneg t),mul_nonneg ht'.le hb,
      mul_nonneg (sq_nonneg (c*t^2)) (sq_nonneg R)]
  have hct : Continuous (fun t : ℝ => 1 + c^2*t^2*R^2 - 2*c*R^2) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 + c^2*t^2*R^2 - 2*c*R^2 < 0 :=
    hct.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by linarith only [hc',hd']))
  obtain ⟨t,ht,h₁,h₂⟩ := (aux.and (he.and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin))).exists
  have hy := remove_cost hw hx hp h hq (q+w t) ht
  rw [norm_sub_rev p q,norm_sub_rev p _,add_sub_right_comm] at hy
  have hh := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hi : ⟪q-p,w t⟫ = -c*t^2*R^2 := by
    unfold w R
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hd,real_inner_self_eq_norm_sq]
    ring
  rw [norm_add_sq_real,hw',hi] at hh
  linarith only [hh,mul_neg_of_pos_of_neg (by positivity : 0 < t^2) h₁]

end Liu.Fold.Align

/-! ## LimitThree — At least three distinct shell contacts for every noncontact neighbor -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

theorem transverse (a b : Space) : ∃ d : Space, ‖d‖ = 1 ∧ ⟪a,d⟫ = 0 ∧ ⟪b,d⟫ = 0 := by
  obtain ⟨d,hd,h₁,h₂⟩ := Link.Bend.perp a b
  refine ⟨‖d‖⁻¹ • d,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  · rw [real_inner_smul_right,real_inner_comm d,h₁,mul_zero]
  rw [real_inner_smul_right,real_inner_comm d,h₂,mul_zero]

def touches (X : Finset Space) (p q : Space) := (shell X p).filter fun a => ‖q-a‖ = 1

theorem three (hw : WeightedKissing) (hx : UnitSet X) (hp : p ∈ X)
    (h : kappa X p = 0) (hq : q ∈ shell X p) (hgap : 1 < ‖p-q‖) :
    3 ≤ (touches X p q).card := by
  obtain ⟨v,hv,hv',_⟩ := transverse (q-p) (q-p)
  obtain ⟨a,ha,ha',_⟩ := tangent_block hw hx hp h hq hgap v hv hv'
  obtain ⟨d,hd,hd',he⟩ := transverse (q-p) (q-a)
  obtain ⟨b,hb,hb',hn⟩ := tangent_block hw hx hp h hq hgap d hd hd'
  obtain ⟨c,hc,hc',hm⟩ := tangent_block hw hx hp h hq hgap (-d)
    (by rwa [norm_neg]) (by rw [inner_neg_right,hd',neg_zero])
  rw [inner_neg_right] at hm
  have hab : a ≠ b := by intro h; rw [← h] at hn; linarith
  have hac : a ≠ c := by intro h; rw [← h] at hm; linarith
  have hbc : b ≠ c := by intro h; rw [← h] at hm; linarith
  have hs : ({a,b,c} : Finset Space) ⊆ touches X p q := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ha,ha'⟩
    · exact mem_filter.mpr ⟨hb,hb'⟩
    exact mem_filter.mpr ⟨hc,hc'⟩
  simpa [hab,hac,hbc] using card_le_card hs

end Liu.Fold.Align

/-! ## LimitCriterion — Equality criterion for Theorem A and two disjoint classes of local obstructions -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}
variable {N m : ℕ}

def Twelve (r : ℝ) (x : Fin N → Space) :=
  ∀ p ∈ cloud x, ‖p‖ < r → (shell (cloud x) p).card = 12 ∧
    ∀ q ∈ shell (cloud x) p, ‖p-q‖ = 1

def Crowded (r : ℝ) (x : Fin N → Space) :=
  ∃ p ∈ cloud x, ‖p‖ < r ∧ 13 ≤ (shell (cloud x) p).card ∧
    ∃ q ∈ shell (cloud x) p, 1 < ‖p-q‖ ∧ 3 ≤ (touches (cloud x) p q).card ∧
      ∀ d : Space, ‖d‖ = 1 → ⟪q-p,d⟫ ≤ 0 →
        ∃ a ∈ touches (cloud x) p q, ⟪q-a,d⟫ < 0

theorem Exact.cases (hw : WeightedKissing) {x : Fin N → Space} (h : Exact r x) :
    Twelve r x ∨ Crowded r x := by
  by_cases hs : ∀ p ∈ cloud x, ‖p‖ < r → (shell (cloud x) p).card ≤ 12
  · left
    intro p hp hd
    have ht := h.tight hp hd
    exact ⟨le_antisymm (hs p hp hd) (shell_size h.unit hp ht),
      fun q hq => unit_shell h.unit hp ht (hs p hp hd) hq⟩
  push Not at hs
  obtain ⟨p,hp,hd,hs⟩ := hs
  have ht := h.tight hp hd
  have hf : ∃ q ∈ shell (cloud x) p, 1 < ‖p-q‖ := by
    by_contra! hn
    have he : ∑ q ∈ shell (cloud x) p, Oler.Local.value p q =
        ∑ _q ∈ shell (cloud x) p, (1:ℝ) := by
      refine sum_congr rfl fun q hq => ?_
      rw [Oler.Local.value,le_antisymm (hn q hq) (shell_sep h.unit hp hq)]
      norm_num [kiss]
    rw [shell_sum ht,sum_const,nsmul_eq_mul,mul_one] at he
    exact hs.ne (by exact_mod_cast he)
  obtain ⟨q,hq,hq'⟩ := hf
  refine Or.inr ⟨p,hp,hd,hs,q,hq,hq',three hw h.unit hp ht hq hq',?_⟩
  intro d hu hh
  have he : ∃ a ∈ shell (cloud x) p, ‖q-a‖ = 1 ∧ ⟪q-a,d⟫ < 0 := by
    rcases lt_or_eq_of_le hh with hn|hn
    · exact blocked hw h.unit hp ht hq hq' d hn
    exact tangent_block hw h.unit hp ht hq hq' d hu hn
  obtain ⟨a,ha,ha',hg⟩ := he
  exact ⟨a,mem_filter.mpr ⟨ha,ha'⟩,hg⟩

def Criterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ x : Fin N → Space,
    Exact r x → Covered r x → (Twelve r x ∨ Crowded r x) → LocalLaw x

theorem linear {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : Criterion) : Estimate r₀ s₀ := by
  obtain ⟨r,hr',H⟩ := h
  apply linear_of_stable hw hs hr hrs
  apply stable_of_local hw (by linarith : 52 ≤ r)
  intro N hN x hx
  by_contra hn
  exact hn (H N hN x hx (margin hw hx hr' (anchor hw hs hn)) (hx.cases hw))

end Liu.Fold.Align
