module

public import Packing.MotionZero

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## TightReflect — Reflection exchanges deep sites and fixes shallow ones with displacement controlled by shallow depth -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable (v : Atlas D Y L)

def Reflects (i : Grid) (g : Space ≃ᵢ Space) :=
  ∀ p, g p = Flat.mirror (v.chart i).x (v.chart i).n p

theorem flip_iso (hv : Regular v) (i : Grid) : ∃ g, Reflects v i g := by
  obtain ⟨w,f,_,hg,_⟩ := gathered (hv.phys i)
  refine ⟨f.symm.trans (opposite f),?_⟩
  intro p
  obtain ⟨q,rfl⟩ := f.surjective p
  change f (turn (f.symm (f q))) = _
  rw [f.symm_apply_apply]
  have hh : Frame f (v.chart i).x (v.chart i).n := hg
  simpa [turn,loc] using Rim.copy_eq hh (v.chart i).unit (Euclid.splitSpace q)

variable {g : Space ≃ᵢ Space} (hg : Reflects v i g)
include hg

theorem back_back (p : Space) : g (g p) = p := by
  rw [hg,hg,Flat.mirror,flip (v.chart i).unit,Flat.mirror,mul_neg,neg_smul]
  abel

theorem shallow_match (hη : 0 ≤ η)
    (hl : ∀ p ∈ Y, dist (point j) p ≤ R → v.depth i p < 1/2 → v.depth i p ≤ 4*η)
    (hp : p ∈ Rim.reflected v i) (hd : dist (point j) p ≤ R-1 ∨ dist (point j) (g p) ≤ R-1) :
    ∃ q ∈ Rim.reflected v i, dist p (g q) ≤ 10*η := by
  by_cases h : g p ∈ Rim.reflected v i
  · exact ⟨_,h,by rw [back_back v hg,dist_self]; positivity⟩
  rcases mem_union.mp hp with hp|hp
  · have hh : v.depth i p < 1/2 := by
      by_contra! hn
      exact h (mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hn⟩,(hg p).symm⟩))
    have hq : dist p (g p) = 2*v.depth i p := by
      rw [hg,step_length (v.chart i).unit ((v.chart i).lower _ (v.contains hp))]
      rfl
    have hr : dist (point j) p ≤ R := by
      rcases hd with hd|hd
      · linarith
      linarith [dist_triangle (point j) (g p) p,dist_comm p (g p)]
    exact ⟨_,mem_union_left _ hp,by linarith [hl p hp hr hh]⟩
  obtain ⟨q,hq,he⟩ := mem_image.mp hp
  rw [← hg q] at he
  subst p
  rw [back_back v hg] at h
  exact (h (mem_union_left _ (mem_filter.mp hq).1)).elim

end Liu.Fold.Align

/-! ## TightProbe — Comparing the response of two packings to the same pair of tests -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

structure Probe (z : Space) (w φ : Space → ℝ) : Prop where
  value : ∀ p, 0 ≤ w p ∧ w p ≤ 1
  near : ∀ p, w p ≠ 0 → dist p z ≤ 40
  lip : ∀ p q, |w p - w q| ≤ 2*dist p q
  test : Bdd φ
  short : ∀ p q, |φ p - φ q| ≤ 2*dist p q

def factor (B : ℝ) := (Flat.multiplicity 3 : ℝ) * (240*Split.uniform + B)
theorem factor_nn (hb : 0 ≤ B) : 0 ≤ factor B :=
  mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) Split.uniform_nn) hb)

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)
variable (hd : ¬ Deep v j)
include hv hj he hd

theorem probe (hi : i ∈ activeGrid v j) (m : Grid) :
    Probe (point j) (labels v i j) (taskFun v i m) := by
  have h (p q : Space) : dist (project v i p) (project v i q) ≤ dist p q := by
    simpa using (projection v hv i).dist_le_mul p q
  refine ⟨fun _ => ⟨hat_nn ..,hat_le ..⟩,fun _ h => near_label u v hv hj he hd hi h,
    fun p q => ?_,test_bdd v hv i m,fun p q => ?_⟩
  · exact (hat_short (le_refl 1) _ _ _).trans (by linarith [h p q])
  exact (hat_short (show 1 ≤ L by linarith [v.large]) _ _ _).trans (by linarith [h p q])

theorem select_pair (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hb : 0 ≤ B) (hl : 0 < u.ctl.e j)
    (hf : factor B * u.ctl.e j < flux v j) (hi : i ∈ activeGrid v j) :
    ∃ k ∈ activeGrid v j,
      let w := labels v i j
      let φ := taskFun v i k
      B*u.ctl.e j < eval (weighted (separated_copies v k) w) φ -
        eval (weighted (separated_copies v i) w) φ := by
  by_contra hn
  push Not at hn
  apply hf.not_ge
  rw [subtract u v hv hj he hi]
  let c := (240*Split.uniform+B)*u.ctl.e j
  have h₀ : 0 ≤ c := mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) Split.uniform_nn) hb) hl.le
  refine le_trans (b := ∑ _k ∈ activeGrid v j, c) (sum_le_sum ?_) ?_
  · intro k hk
    have hc := (abs_le.mp (cost u v hv hj he hd _ (Link.certified hw hs (separated_copies v k))
      hk hi hl k)).2
    rw [formula v hv hw hs,formula v hv hw hs]
    unfold c
    linarith only [hn k hk,hc]
  rw [sum_const,nsmul_eq_mul,factor,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (active_count v j)) h₀

end Liu.Fold.Align

/-! ## TightCopies — Extending the kissing deficit bound at the origin to every mirror site -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

variable (v : Atlas D Y L) {g : Space ≃ᵢ Space} (hg : Reflects v i g)
include hg

theorem copy_loss (hR : 0 ≤ R) (hη : 0 ≤ η) (hu : η < 0.05)
    (hl : ∀ p ∈ Y, dist (point j) p ≤ R → v.depth i p < 1/2 → v.depth i p ≤ 4*η)
    (hq : q ∈ Y) (hp : g q ∈ Rim.reflected v i) (hd : dist (point j) (g q) ≤ R-5) :
    |kappa (Rim.reflected v i) (g q) - kappa (Rim.reflected v i) q| ≤ Mesh.siteCap R*(80*η) := by
  let X := Rim.reflected v i
  have hx := separated_copies v i
  have hy := unit_image hx g
  obtain ⟨σ,hσ⟩ := pairs hx hy j R hu
  have h₁ : ∀ a ∈ X, dist (point j) a ≤ R-2 → a ∈ paired X (X.image g) j R η := by
    intro a ha hd
    obtain ⟨p,hp,he⟩ := shallow_match v hg hη hl ha (Or.inl (by linarith))
    exact mem_filter.mpr ⟨ha,_,mem_image_of_mem g hp,he,Or.inl hd⟩
  have h₂ : ∀ a ∈ X.image g, dist (point j) a ≤ R-2 → a ∈ paired (X.image g) X j R η := by
    intro a ha hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,he⟩ := shallow_match v hg hη hl hp (Or.inr (by linarith))
    exact mem_filter.mpr ⟨ha,b,hb,by rwa [← back_back v hg b,g.dist_eq],Or.inl hd⟩
  have hh := kappa_bound hx hR hη hu h₁ h₂ σ hσ hp
    (mem_image_of_mem g (show q ∈ X from mem_union_left _ hq)) hd
    (by rw [dist_self];positivity)
  rwa [kappa_iso] at hh

theorem all_loss (hr : 0 ≤ r) (hw : 3*r+30 ≤ R) (hη : 0 ≤ η) (hu : η < 0.05)
    (hl : ∀ p ∈ Y, dist (point j) p ≤ R → v.depth i p < 1/2 → v.depth i p ≤ 4*η)
    (hc : ∀ p ∈ Y, dist (point j) p ≤ R-5 → kappa (Rim.reflected v i) p < η)
    (hj : -10 ≤ v.depth i (point j))
    (hp : p ∈ Rim.reflected v i) (hd : dist (point j) p ≤ r) :
    kappa (Rim.reflected v i) p < η + Mesh.siteCap R*(80*η) := by
  rcases mem_union.mp hp with h|h
  · exact (hc p h (by linarith)).trans_le (le_add_of_nonneg_right (by positivity))
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  rw [← hg q] at he
  subst p
  have hq' := (mem_filter.mp hq).1
  have hb : v.depth i (g q) = -v.depth i q := by
    rw [hg]; exact flip (v.chart i).unit _ _
  have hx : dist q (g q) = 2*v.depth i q := by
    rw [hg];exact step_length (v.chart i).unit ((v.chart i).lower _ (v.contains hq'))
  have hy : dist (point j) q ≤ R-5 := by
    linarith [slope v i (point j) (g q),dist_triangle_right (point j) q (g q)]
  have hh := copy_loss v hg (by linarith : 0 ≤ R) hη hu hl hq' hp (by linarith)
  linarith only [hc q hq' hy,(abs_le.mp hh).2]

end Liu.Fold.Align

/-! ## TightLocal — Kissing deficits in both packings on any fixed neighborhood -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

theorem small_sum (R : ℝ) (h : 0 < η) :
    small R η + Mesh.siteCap R*(80*small R η) ≤ η := by
  have hh := small_pos R h
  nlinarith only [small_mul R η,hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Mesh.siteCap R)) hh.le]

theorem found {X : Finset Space} {w φ : Space → ℝ} (hx : UnitSet X) (hy : UnitSet Y)
    (hn : eval (weighted hx w) φ ≠ eval (weighted hy w) φ) :
    ∃ p, w p ≠ 0 := by
  by_contra! hm
  have h (P : Finset Space) (hp : UnitSet P) : weighted hp w = 0 := by
    simp [weighted,hm]
  exact hn (by rw [h X hx,h Y hy])

open Rim
variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
  (hv : Regular v) (hj : j ∈ u.J) (he : u.ctl.e j ≤ 1)
variable (hd : ¬ Deep v j)
include hv hj he hd

theorem close_wall (hi : i ∈ activeGrid v j) (hk : k ∈ activeGrid v j)
    (hp : labels v i j p ≠ 0) : -10 ≤ v.depth k (point j) := by
  have ht := mem_closedBall.mp ((fine_in j).2.2 (project v i p) hp)
  have hm := (abs_le.mp (maps u v hv hj he hd hi hk
    (show dist (point j) (point j) ≤ 50 by simp)).1).2
  linarith [slope v i (project v i p) (point j),(folded_depth v i p).1]

variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)

omit he in
theorem both_sides (hη : 0 < η) (hr' : 0 ≤ r) (hw : 3*r+30 ≤ R) (hR : R ≤ L/20)
    (hf : Defect u v (build u v hk hr hrs h hy ha ht) R (small R η) B j)
    (hi : i ∈ activeGrid v j) (hstep : -10 ≤ v.depth i (point j))
    (hp : p ∈ Rim.reflected v i) (hp' : dist (point j) p ≤ r) :
    kappa (Rim.reflected v i) p < η := by
  obtain ⟨g,hg⟩ := flip_iso v hv i
  obtain ⟨hG,hreach⟩ := mem_filter.mp hi
  have h₀ := small_le R η
  have he' := hf.flat.2
  refine lt_of_lt_of_le (all_loss v hg hr' hw (small_pos R hη).le (by linarith)
    ?_ (hf.contact i hG hreach) hstep hp hp') (small_sum R hη)
  intro a ha' h₁ h₂
  have h₃ : a ∈ Rim.sites v := mem_biUnion.mpr ⟨i,hG,mem_filter.mpr ⟨ha',h₂⟩⟩
  have h₄ : depth (dilate K t) a < small R η :=
    (v.low_boundary (build u v hk hr hrs h hy ha ht) hf.member hf.loss.2 (by linarith) h₃ h₁).2.1
  have h₅ := depth_gap u v hv.toCoherent hj (by linarith) hreach (all_touch u v hd hi)
    ha' (by linarith [v.large])
  linarith

end Liu.Fold.Align

/-! ## TightCut — Trimming sites while preserving weighted measures, interior deficits and matching -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

structure Sample (X : Finset Space) (z : Space) (r η : ℝ) : Prop where
  unit : UnitSet X
  bounded : ∀ p ∈ X, dist p z ≤ r+4
  loss : ∀ p ∈ X, dist p z ≤ r → kappa X p < η

theorem Sample.cap (h : Sample X z r η) (hr : 0 ≤ r) : X.card ≤ Mesh.siteCap (r+4) := by
  refine le_trans (card_le_card ?_) (Mesh.site_bound h.unit (by positivity : 0 ≤ r+4) z)
  exact fun p hp => mem_filter.mpr ⟨hp,by linarith [h.bounded p hp]⟩

theorem trim (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hy : UnitSet Y) (hr : 52 ≤ r)
    (he : ∀ p, dist p z ≤ r → (p ∈ X ↔ p ∈ Y))
    {w φ : Space → ℝ} (hm : Probe z w φ) : weighted hx w = weighted hy w := by
  apply VectorMeasure.ext
  intro F _
  rw [weighted_extend hx _ (subset_union_left (s₂ := Split.sites Y)),
    weighted_extend hy _ (subset_union_right (s₁ := Split.sites X))]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : w p = 0
  · simp [hp]
  have hh : SameWindow X Y p := fun a ha =>
    he a (by linarith [dist_triangle a p z,hm.near p hp])
  rw [selected_agree hx (Link.mesh_laws hw hs _) hy (Link.mesh_laws hw hs _) hh
    (Set.singleton_subset_iff.mpr (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 2)))]

theorem cut (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hx : UnitSet X) (hr : 52 ≤ r) (hR : 3*(r+5)+30 ≤ R)
    (hu : e < 0.05) (hcov : ∀ p ∈ X, dist (point j) p ≤ R-2 → p ∈ paired X Y j R e)
    (hl : ∀ p ∈ X, dist (point j) p ≤ r+5 → kappa X p < η)
    {w φ : Space → ℝ} (hm : Probe (point j) w φ) :
    ∃ h : Sample (paired X Y j (r+4) e) (point j) r η, weighted h.unit w = weighted hx w := by
  let P := paired X Y j (r+4) e
  have hsub : P ⊆ X := filter_subset _ _
  have hc : ∀ p ∈ X, dist (point j) p ≤ (r+4)-2 → p ∈ P := by
    intro p hp hd
    obtain ⟨_,b,hb,he,_⟩ := mem_filter.mp (hcov p hp (by linarith))
    exact mem_filter.mpr ⟨hp,b,hb,he,Or.inl hd⟩
  have hv : Sample P (point j) r η := by
    refine ⟨fun _ hp _ hq hn => hx (hsub hp) (hsub hq) hn,?_,?_⟩
    · intro p hp
      linarith [(paired_bound hu hp).2,dist_comm p (point j)]
    intro p hp hd
    have hh : dist (point j) p ≤ r+4-4 := by linarith [dist_comm p (point j)]
    have heq := (truncate hp hh (Subset.refl P) (fun _ h _ => h)).trans
      (truncate (hsub hp) hh hsub hc).symm
    exact heq.trans_lt (hl p (hsub hp) (by linarith))
  exact ⟨hv,trim hw hs hv.unit hx hr (fun p hp =>
    ⟨fun h => hsub h,fun h => hc p h (by linarith [dist_comm p (point j)])⟩) hm⟩

end Liu.Fold.Align

/-! ## TightFailure — Reduction of failure of Theorem A to finite counterexamples in a fixed ball -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Rim
variable {η δ : ℝ}

def Failure (r η B : ℝ) : Prop :=
  ∃ (z : Space) (X Y : Finset Space) (hx : Sample X z r η) (hy : Sample Y z r η)
    (e : ℝ), 0 < e ∧ e < η ∧
      (∃ σ : ↥X ≃ ↥Y, ∀ p, dist p.val (σ p).val ≤ 10*e) ∧
      ∃ w φ, Probe z w φ ∧ B*e < eval (weighted hx.unit w) φ - eval (weighted hy.unit w) φ

variable {r₀ s₀ : ℝ}
theorem finite_failure (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (hn : ¬ Estimate r₀ s₀)
    (hr' : 52 ≤ r) (hh : 0 < η) (hb : 0 ≤ B) : Failure r η B := by
  let R := 3*(r+5)+30
  obtain ⟨l,hl,_,hR,K,hk,h,t,ht,_,Y,hy,u,_,H⟩ :=
    Rim.obstruction hw hs hr hrs hn R 0 0 (small_pos R hh) (factor_nn hb)
  obtain ⟨v,hv⟩ := construct hw hs hy.1 (hk.1.image (by fun_prop)) hy.2 u.support
    (show (6912:ℝ) ≤ l by exact_mod_cast hl)
  obtain ⟨j,d⟩ := H v hv.toCoherent
  have he := d.flat.2
  have hu := he.trans_le (small_le R η)
  have hj := d.boundary
  have hf : factor B * u.ctl.e j < flux v j :=
    lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg d.loss.1 (price_pos R).le)) d.strict
  have hp := lt_of_le_of_lt (mul_nonneg (factor_nn hb) d.flat.1) hf
  have he' : u.ctl.e j ≤ 1 := by linarith
  obtain ⟨hd,hpos⟩ := boundary_only u v hv hj he' hw hs hy.1 hp
  obtain ⟨i,hi⟩ := has_active v hp
  obtain ⟨k,hk',hg⟩ := select_pair u v hv hj he' hd hw hs hb hpos hf hi
  let w := labels v i j
  let φ := taskFun v i k
  have ht' := probe u v hv hj he' hd hi k
  obtain ⟨p,hp'⟩ := found (w := w) (φ := φ) (separated_copies v k)
    (separated_copies v i) (sub_pos.mp ((mul_nonneg hb hpos.le).trans_lt hg)).ne'
  have aux (m : Grid) (hm : m ∈ activeGrid v j) :
      ∀ a ∈ Rim.reflected v m, dist (point j) a ≤ r+5 → kappa (Rim.reflected v m) a < η :=
    fun a ha ha' => both_sides u v hv hj hd hk hr hrs h hy.1 (wide hl) ht hh
      (by linarith : 0 ≤ r+5) (le_refl R) hR d hm
      (close_wall u v hv hj he' hd hi hm hp') ha ha'
  obtain ⟨h₁,h₂,_⟩ := d.mates k (mem_filter.mp hk').1 (mem_filter.mp hk').2 i
    (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have he'' : u.ctl.e j < 0.05 := by linarith
  obtain ⟨hx,hx'⟩ := cut hw hs (separated_copies v k) hr' (le_refl R) he'' h₁ (aux k hk') ht'
  obtain ⟨hy,hy'⟩ := cut hw hs (separated_copies v i) hr' (le_refl R) he'' h₂ (aux i hi) ht'
  refine ⟨point j,_,_,hx,hy,_,hpos,he.trans_le (small_eta R hh),
    pairs (separated_copies v k) (separated_copies v i) j (r+4) he'',_,_,ht',?_⟩
  rw [hx',hy']
  exact hg

def Stable : Prop := ∃ r η B : ℝ, 52 ≤ r ∧ 0 < η ∧ 0 ≤ B ∧ ¬ Failure r η B

theorem linear_of_stable (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : Stable) : Estimate r₀ s₀ := by
  obtain ⟨r,η,B,hh,he,hb,hn⟩ := h
  exact by_contradiction fun hf => hn (finite_failure hw hs hr hrs hf hh he hb)

end Liu.Fold.Align
