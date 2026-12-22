module

public import Packing.RimStable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## RimCopies — Returning the reflected configuration to physical coordinates -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


open Oler.Edge Oler.Circular

theorem copy_eq {f : Space ≃ᵢ Space} (hf : Frame f o n) (hn : ‖n‖ = 1) (p : Point) :
    f (loc (Oler.mirror p)) = Flat.mirror o n (f (loc p)) := by
  let x := f (loc p)
  let y := f (loc (Oler.mirror p))
  have hd : ‖x-y‖^2 = (2*p.1)^2 := by
    unfold x y
    rw [← dist_eq_norm,f.dist_eq,dist_eq_norm,loc_sq]
    simp [d2,Oler.mirror]
    ring
  have hi : ⟪x-y,n⟫ = 2*p.1 := by
    rw [show x-y = (x-o)-(y-o) by abel,inner_sub_left]
    change height o n (f (loc p)) - height o n (f (loc (Oler.mirror p))) = _
    rw [hf,hf,level_loc,level_loc]
    change p.1 - -p.1 = _
    ring
  have h : x-y = (2*p.1) • n := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,hd,real_inner_smul_right,hi,norm_smul,
      Real.norm_eq_abs,hn,mul_one,sq_abs]
    ring
  rw [Flat.mirror,hf,level_loc]
  change y = x - (2*p.1) • n
  rw [← h]; abel

variable (v : Atlas D Y L)

def reflected (i : Grid) :=
  Y ∪ (Y.filter (fun p => 1/2 ≤ v.depth i p)).image
    (Flat.mirror (v.chart i).x (v.chart i).n)

theorem original (i : Grid) : ∃ (w : HalfPacking) (f : Space ≃ᵢ Space),
    w.X.image f = Y ∧ w.Y.image f = reflected v i ∧
    (∀ p, v.depth i (f p) = level p) ∧
    ∀ p ∈ w.X, Oler.b*kappa w.Y p ≤ (v.windows i).Δ.real {f p} := by
  obtain ⟨w,f,hx,hf,hc⟩ := (v.windows i).contact
  refine ⟨w,f,hx,?_,hf,hc⟩
  have hh : Frame f (v.chart i).x (v.chart i).n := hf
  have he : Y.filter (fun p => 1/2 ≤ v.depth i p) = (w.G.image loc).image f := by
    conv_lhs => arg 2; rw [← hx]
    ext p
    simp only [mem_filter,HalfPacking.X,mem_image]
    constructor
    · rintro ⟨⟨_,⟨q,hq,rfl⟩,rfl⟩,hp⟩
      change 1/2 ≤ height (v.chart i).x (v.chart i).n _ at hp
      rw [hh,level_loc] at hp
      exact ⟨_,⟨q,(mem_union.mp hq).resolve_left (fun h => (w.low _ h).2.not_ge hp),rfl⟩,rfl⟩
    rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    refine ⟨⟨_,⟨q,mem_union_right _ hq,rfl⟩,rfl⟩,?_⟩
    change 1/2 ≤ height (v.chart i).x (v.chart i).n _
    rw [hh,level_loc]
    exact w.far q hq
  rw [reflected,he,HalfPacking.Y,image_union,image_union]
  conv_rhs => lhs;rw [← hx,HalfPacking.X]
  simp only [image_image,Function.comp_def,copy_eq hh (v.chart i).unit]

theorem separated_copies (i : Grid) : UnitSet (reflected v i) := by
  obtain ⟨w,f,_,he,_⟩ := original v i
  rw [← he]
  exact Circular.unit_image w.packingY f

end Liu.Fold.Rim

/-! ## RimDeep — Local agreement of the two reflections at the interface between interior and supporting windows -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


theorem flip (hn : ‖n‖ = 1) (o a : Space) :
    height o n (Flat.mirror o n a) = -height o n a := by
  rw [Flat.mirror,height,sub_right_comm,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hn,height]; ring

theorem step_length (hn : ‖n‖ = 1) (hz : 0 ≤ height o n a) :
    dist a (Flat.mirror o n a) = 2*height o n a := by
  rw [Flat.mirror,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,hn,
    abs_of_nonneg (by positivity),mul_one]

theorem iso_copy (hn : ‖n‖ = 1) (o a : Space) :
    dist (Flat.mirror o n a) o = dist a o := by
  have hh := dist_nonneg (x := Flat.mirror o n a) (y := o)
  have he : dist (Flat.mirror o n a) o ^ 2 = dist a o ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,Flat.mirror,sub_right_comm,norm_sub_sq_real,
      real_inner_smul_right,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,height]
    ring
  nlinarith [dist_nonneg (x := a) (y := o)]

variable (v : Atlas D Y L)

theorem restrict_in (i : Grid) (ha : a ∈ D) : a ∈ reflected v i ↔ a ∈ Y := by
  refine ⟨fun h => ?_,fun hp => mem_union_left _ hp⟩
  rcases mem_union.mp h with h | h
  · exact h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have ht : 1/2 ≤ height (v.chart i).x (v.chart i).n p := (mem_filter.mp hp).2
  have hh := (v.chart i).lower _ ha
  rw [flip (v.chart i).unit] at hh
  linarith

theorem core (hd : IsClosed D) (hi : reach L j i) (hg : i ∈ v.G)
    (hn : ¬ Touch D L i) (hr : R ≤ L/10) :
    closedBall (point j) R ⊆ D := by
  apply Set.Subset.trans _ ((window_cases hd (v.touch i hg)).resolve_right hn)
  intro a ha
  unfold reach at hi
  rw [mem_closedBall] at ha ⊢
  linarith [dist_triangle a (point j) (L • point i),dist_comm (point j) (L • point i),v.large]

theorem interior_equal (hd : IsClosed D) (hi : reach L j i) (hg : i ∈ v.G)
    (hn : ¬ Touch D L i) (hr : R ≤ L/10) (k : Grid) :
    (reflected v k : Set Space) ∩ closedBall (point j) R =
      (Y : Set Space) ∩ closedBall (point j) R := by
  ext p
  exact and_congr_left fun hp => restrict_in v k (core v hd hi hg hn hr hp)

end Liu.Fold.Rim

/-! ## RimPair — Pointwise displacement and unique nearest neighbors of reflected sites -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


theorem unique_near (h : UnitSet Y) (he : e < 0.05) (ha : a ∈ Y) (hb : b ∈ Y)
    (h₁ : dist c a ≤ 10*e) (h₂ : dist c b ≤ 10*e) : a = b := by
  by_contra hn
  have hs : 1 ≤ ‖a-b‖^2 := h ha hb hn
  rw [← dist_eq_norm] at hs
  have hd : dist a b < 1 := by linarith [dist_triangle a c b,dist_comm a c]
  nlinarith [dist_nonneg (x := a) (y := b)]

variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j < 0.05)
  (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
  (hR : R ≤ L/10)

include hv hj he hj' hl hR

theorem partner (hi : reach L j i) (hG : i ∈ v.G) (hk' : reach L j k) (hK : k ∈ v.G)
    (hb : b ∈ reflected v i) (hd : dist (point j) b ≤ R-2) :
    ∃ c ∈ reflected v k, dist b c ≤ 10*u.ctl.e j := by
  have hz := u.ctl.nn _ hj
  by_cases hp : b ∈ Y
  · exact ⟨b,mem_union_left _ hp,by rw [dist_self]; linarith⟩
  have ho (m : Grid) (hm : reach L j m) (hM : m ∈ v.G) : Touch (dilate K t) L m := by
    by_contra hn
    have hD := core v u.closed hm hM hn hR
      (show b ∈ closedBall (point j) R from mem_closedBall.mpr (by linarith [dist_comm b (point j)]))
    exact hp ((restrict_in v i hD).mp hb)
  obtain ⟨a,hp',rfl⟩ := mem_image.mp ((mem_union.mp hb).resolve_left hp)
  obtain ⟨hy',hz'⟩ := mem_filter.mp hp'
  obtain ⟨hu₁,hu₂⟩ := touch_range v hv hi (ho i hi hG)
  obtain ⟨hw₁,hw₂⟩ := touch_range v hv hk' (ho k hk' hK)
  let p := (v.chart i).x
  let n := (v.chart i).n
  have hu : dist (point j) p ≤ 4*L := by
    have hx := (hv.outer i (ho i hi hG)).2.2
    unfold reach at hi
    unfold p
    linarith [dist_triangle (point j) (L • point i) (v.chart i).x,
      dist_comm (point j) (L • point i),v.large]
  have hn : ‖n‖ = 1 := (v.chart i).unit
  change dist (point j) (Flat.mirror p n a) ≤ R-2 at hd
  have hnear : dist (point j) a ≤ 100*L := by
    linarith only [hu,hd,hR,v.large,dist_triangle (point j) p a,dist_comm p a,
      iso_copy hn p a,dist_triangle (Flat.mirror p n a) (point j) p,
      dist_comm (Flat.mirror p n a) (point j)]
  obtain ⟨_,hgap,hcopy,_⟩ := u.compare hj (by linarith [u.large]) hu₁ hu₂ hw₁ hw₂ hnear
  have hzK : 1/2 ≤ v.depth k a := by
    by_contra! hsmall
    have ht' : height p n a < 1 := by
      change height (v.chart k).x (v.chart k).n a < 1/2 at hsmall
      unfold p n
      linarith [(abs_le.mp hgap).2]
    have hlocal : dist (point j) a ≤ R := by
      have hstep := step_length hn (show 0 ≤ height p n a from (v.chart i).lower a (v.contains hy'))
      linarith [dist_triangle (point j) (Flat.mirror p n a) a,dist_comm a (Flat.mirror p n a)]
    have hs : a ∈ sites v := mem_biUnion.mpr ⟨k,hK,mem_filter.mpr ⟨hy',hsmall⟩⟩
    have hh := (stable u v hk hr hrs h hy ha ht hv hj he.le hj' hl hR hlocal hi hG).mpr hs
    exact (not_lt.mpr hz') (mem_filter.mp hh).2
  exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy',hzK⟩)),hcopy⟩

theorem unique_partner (hi : reach L j i) (hG : i ∈ v.G) (hk' : reach L j k) (hK : k ∈ v.G)
    (hb : b ∈ reflected v i) (hd : dist (point j) b ≤ R-2) :
    ∃! c, c ∈ reflected v k ∧ dist b c ≤ 10*u.ctl.e j := by
  obtain ⟨c,hc,hc'⟩ := partner u v hk hr hrs h hy ha ht hv hj he hj' hl hR hi hG hk' hK hb hd
  exact ⟨c,⟨hc,hc'⟩,fun _ hg => unique_near (separated_copies v k) he hg.1 hc hg.2 hc'⟩

end Liu.Fold.Rim

/-! ## RimBijection — A bijection between reflected configurations on a buffered neighborhood -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable {X : Finset Space}

def paired (X Y : Finset Space) (j : Grid) (R e : ℝ) :=
  X.filter fun a => ∃ b ∈ Y, dist a b ≤ 10*e ∧
    (dist (point j) a ≤ R-2 ∨ dist (point j) b ≤ R-2)

theorem paired_bound (he : e < 0.05) (hp : a ∈ paired X Y j R e) :
    a ∈ X ∧ dist (point j) a ≤ R-1 := by
  obtain ⟨hx,b,_,hd,hh⟩ := mem_filter.mp hp
  refine ⟨hx,?_⟩
  rcases hh with hh|hh
  · linarith
  linarith [dist_triangle (point j) b a,dist_comm a b]

theorem paired_match (hp : a ∈ paired X Y j R e) :
    ∃ b ∈ paired Y X j R e, dist a b ≤ 10*e := by
  obtain ⟨hx,b,hy,hd,hh⟩ := mem_filter.mp hp
  exact ⟨b,mem_filter.mpr ⟨hy,a,hx,(dist_comm ..).trans_le hd,hh.symm⟩,hd⟩

theorem pairs (hx : UnitSet X) (hy : UnitSet Y) (j : Grid) (R : ℝ) (he : e < 0.05) :
    ∃ σ : ↥(paired X Y j R e) ≃ ↥(paired Y X j R e),
      ∀ p, dist p.val (σ p).val ≤ 10*e := by
  have h₁ (a : ↥(paired X Y j R e)) : ∃ b : ↥(paired Y X j R e), dist a.val b.val ≤ 10*e := by
    obtain ⟨b,hb,h⟩ := paired_match a.property
    exact ⟨⟨_,hb⟩,h⟩
  have h₂ (b : ↥(paired Y X j R e)) : ∃ a : ↥(paired X Y j R e), dist b.val a.val ≤ 10*e := by
    obtain ⟨a,ha,h⟩ := paired_match b.property
    exact ⟨⟨_,ha⟩,h⟩
  choose f hf using h₁
  choose g hg using h₂
  exact ⟨⟨f,g,fun a => Subtype.ext (unique_near hx he (paired_bound he (g (f a)).property).1
    (paired_bound he a.property).1 (hg (f a)) ((dist_comm ..).trans_le (hf a))),
    fun b => Subtype.ext (unique_near hy he (paired_bound he (f (g b)).property).1
      (paired_bound he b.property).1 (hf (g b)) ((dist_comm ..).trans_le (hg b)))⟩,hf⟩

variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j < 0.05)
  (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
  (hR : R ≤ L/10)

include hv hj he hj' hl hR

theorem matched (hi : reach L j i) (hG : i ∈ v.G) (hk' : reach L j k) (hK : k ∈ v.G) :
    let W := fun m n => paired (reflected v m) (reflected v n) j R (u.ctl.e j)
    (∀ p ∈ reflected v i, dist (point j) p ≤ R-2 → p ∈ W i k) ∧
    (∀ p ∈ reflected v k, dist (point j) p ≤ R-2 → p ∈ W k i) ∧
    ∃ σ : ↥(W i k) ≃ ↥(W k i), ∀ p, dist p.val (σ p).val ≤ 10*u.ctl.e j := by
  refine ⟨?_,?_,pairs (separated_copies v i) (separated_copies v k) j R he⟩
  · intro p hp hd
    obtain ⟨q,hq,hq'⟩ := partner u v hk hr hrs h hy ha ht hv hj he hj' hl hR hi hG hk' hK hp hd
    exact mem_filter.mpr ⟨hp,q,hq,hq',Or.inl hd⟩
  intro p hp hd
  obtain ⟨q,hq,hq'⟩ := partner u v hk hr hrs h hy ha ht hv hj he hj' hl hR hk' hK hi hG hp hd
  exact mem_filter.mpr ⟨hp,q,hq,hq',Or.inl hd⟩

end Liu.Fold.Rim

/-! ## RimExact — Local chamber agreement in the exactly flat case -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j = 0)
  (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
  (hR : R ≤ L/10) (h₀ : 14 ≤ R)
include hv hj he hj' hl hR h₀

theorem same (hi : reach L j i) (hG : i ∈ v.G) (hk' : reach L j k) (hK : k ∈ v.G) :
    SameWindow (reflected v i) (reflected v k) (point j) := by
  intro p hp
  have hd : dist (point j) p ≤ R-2 := by linarith [dist_comm p (point j)]
  have aux (m n : Grid) (hm : reach L j m) (hm' : m ∈ v.G)
      (hn : reach L j n) (hn' : n ∈ v.G) (hpm : p ∈ reflected v m) : p ∈ reflected v n := by
    obtain ⟨q,hq,hq'⟩ := partner u v hk hr hrs h hy ha ht hv hj (by linarith) hj' hl hR
      hm hm' hn hn' hpm hd
    rw [he,mul_zero] at hq'
    rwa [dist_le_zero.mp hq']
  exact ⟨aux i k hi hG hk' hK,aux k i hk' hK hi hG⟩

theorem actual_agree (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hi : reach L j i) (hG : i ∈ v.G) (hk' : reach L j k) (hK : k ∈ v.G) :
    weighted (separated_copies v i) (fineWeight j) =
      weighted (separated_copies v k) (fineWeight j) :=
  fine_agree _ (Link.certified hw hs _) _ (Link.certified hw hs _)
    (same u v hk hr hrs h hy ha ht hv hj he hj' hl hR h₀ hi hG hk' hK)

end Liu.Fold.Rim

/-! ## RimKappa — Explicit stability of kissing deficits under matched displacements -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


variable {X P₁ P₂ : Finset Space} {a' b' : Space}

theorem kiss_change (he : 0 ≤ e) (ha : dist a a' ≤ 10*e) (hb : dist b b' ≤ 10*e) :
    |value a b-value a' b'| ≤ 80*e := by
  have hh : |dist a b - dist a' b'| ≤ 20*e := by
    rw [abs_le]
    constructor <;> linarith [dist_triangle a a' b,dist_triangle a' b' b,
      dist_triangle a' a b',dist_triangle a b b',dist_comm a a',dist_comm b b']
  unfold value kiss
  rw [← dist_eq_norm,← dist_eq_norm]
  have h₁ := (abs_le.mp hh).1
  have h₂ := (abs_le.mp hh).2
  rw [abs_le]
  simp only [max_def]
  constructor <;> split_ifs <;> linarith

theorem truncate (ha : a ∈ X) (hd : dist (point j) a ≤ R-4) (hs : P₁ ⊆ X)
    (hc : ∀ p ∈ X, dist (point j) p ≤ R-2 → p ∈ P₁) :
    kappa X a = 12 + kiss 0 - ∑ p : ↥P₁, value a p.val := by
  have h : ∑ p ∈ P₁, value a p = ∑ p ∈ X, value a p := by
    apply sum_subset hs
    intro p hp hn
    have hh : R-2 < dist (point j) p := lt_of_not_ge (fun h => hn (hc p hp h))
    rw [value,← dist_eq_norm,kiss,max_eq_left (by linarith [dist_triangle (point j) a p])]
  rw [kappa,sum_coe_sort P₁ (value a),h,← add_sum_erase _ _ ha]
  simp only [value,sub_self,norm_zero]
  ring

theorem compare_sum (he : 0 ≤ e) (ha : dist a a' ≤ 10*e)
    (σ : ↥P₁ ≃ ↥P₂) (hs : ∀ p, dist p.val (σ p).val ≤ 10*e) :
    |(∑ p : ↥P₁, value a p.val)-(∑ p : ↥P₂, value a' p.val)| ≤ P₁.card*(80*e) := by
  rw [← Fintype.sum_equiv σ (fun p => value a' (σ p).val) (fun p => value a' p.val)
    (fun _ => rfl),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g := fun _ => 80*e) (fun p _ => kiss_change he ha (hs p))).trans ?_
  simp

theorem kappa_bound (hx : UnitSet X) (hR : 0 ≤ R) (he : 0 ≤ e) (hu : e < 0.05)
    (h₁ : ∀ p ∈ X, dist (point j) p ≤ R-2 → p ∈ paired X Y j R e)
    (h₂ : ∀ p ∈ Y, dist (point j) p ≤ R-2 → p ∈ paired Y X j R e)
    (σ : ↥(paired X Y j R e) ≃ ↥(paired Y X j R e)) (hs : ∀ p, dist p.val (σ p).val ≤ 10*e)
    (hp : a ∈ X) (hp' : a' ∈ Y) (hd : dist (point j) a ≤ R-5) (ha : dist a a' ≤ 10*e) :
    |kappa X a - kappa Y a'| ≤ Mesh.siteCap R*(80*e) := by
  have hd' : dist (point j) a' ≤ R-4 := by linarith [dist_triangle (point j) a a']
  have hc : (paired X Y j R e).card ≤ Mesh.siteCap R := by
    apply le_trans _ (Mesh.site_bound hx hR (point j))
    apply card_le_card
    intro p h
    obtain ⟨hx',hd⟩ := paired_bound hu h
    exact mem_filter.mpr ⟨hx',by linarith [dist_comm p (point j)]⟩
  rw [truncate hp (by linarith) (filter_subset _ _) h₁,
    truncate hp' hd' (filter_subset _ _) h₂,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (compare_sum he ha σ hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

end Liu.Fold.Rim

/-! ## RimContact — Kissing deficit bounds in every relevant window -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


theorem kappa_iso (Y : Finset Space) (a : Space) (f : Space ≃ᵢ Space) :
    kappa (Y.image f) (f a) = kappa Y a := by
  have h : (Y.image f).erase (f a) = (Y.erase a).image f := by
    ext q
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨h,p,hp,rfl⟩
      exact ⟨p,⟨fun h' => h (congrArg _ h'),hp⟩,rfl⟩
    rintro ⟨p,⟨h,hp⟩,rfl⟩
    exact ⟨fun h' => h (f.injective h'),p,hp,rfl⟩
  rw [kappa,kappa,h,sum_image f.injective.injOn]
  simp only [value,← dist_eq_norm,f.dist_eq]

theorem witness (v : Atlas D Y L) (hp : a ∈ Y)
    (hd : dist (point j) a ≤ L/20) :
    ∃ k ∈ v.G, reach L j k ∧ 1/16 ≤ hat L a k := by
  have hh : ∃ k ∈ cube L a, 1/16 ≤ hat L a k := by
    by_contra! hn
    have h := sum_le_sum (fun k hk => (hn k hk).le)
    rw [hats (Finset.Subset.refl _),sum_const,nsmul_eq_mul] at h
    have hc : ((cube L a).card:ℝ) ≤ 8 := by exact_mod_cast cube_card L a
    linarith
  obtain ⟨k,hk,ht⟩ := hh
  refine ⟨k,v.cover _ (v.contains hp) hk,?_,ht⟩
  unfold reach
  have hh := tight v.positive (show 0 < hat L a k by linarith)
  linarith [dist_triangle (L • point k) a (point j),dist_comm (point j) a]

theorem charge_contact (v : Atlas D Y L) (w : v.Rim s e)
    (hi : i ∈ v.G) (hp : a ∈ Y) (ht : 1/16 ≤ hat L a i)
    (hj : j ∈ v.J) (hd : dist (point j) a ≤ R) :
    kappa (reflected v i) a ≤ (v.ledger w R).value j / Oler.b := by
  obtain ⟨z,f,hx,hf,_,hc⟩ := original v i
  obtain ⟨p,hp',rfl⟩ := mem_image.mp (hx.symm ▸ hp : a ∈ z.X.image f)
  rw [← hf,kappa_iso,le_div_iff₀ (by linarith [b_bounds.1] : 0 < Oler.b),mul_comm]
  exact (hc p hp').trans (v.ledger_atom w hi hp ht hj hd)

variable (u : Charts K t (100*L) C) (v : Atlas (dilate K t) Y L)
variable {r₀ s₀ : ℝ} (hk : Body K) (hr : 0 < r₀) (hrs : r₀ < s₀)
  (h : Roundness r₀ s₀ K) (hy : UnitSet Y) (ha : 3 ≤ 100*L) (ht : 1 ≤ t)
  (hv : Coherent v) (hj : j ∈ u.J) (he : u.ctl.e j < 0.05)
  (hj' : j ∈ v.J) (hl : (v.ledger (build u v hk hr hrs h hy ha ht) R).value j < 1/4)
  (hR : R ≤ L/10)

include hv hj he hj' hl hR

theorem all_contact (hi : reach L j i) (hG : i ∈ v.G) (hr' : R ≤ L/20) (hp : a ∈ Y)
    (hd : dist (point j) a ≤ R-5) :
    kappa (reflected v i) a ≤
      (v.ledger (build u v hk hr hrs h hy ha ht) R).value j/Oler.b +
        Mesh.siteCap R*(80*u.ctl.e j) := by
  obtain ⟨k,hK,hk',h₁⟩ := witness v hp (show dist (point j) a ≤ L/20 by linarith)
  have h₂ := charge_contact v (build u v hk hr hrs h hy ha ht) hK hp h₁ hj'
    (show dist (point j) a ≤ R by linarith)
  obtain ⟨h₃,h₄,σ,hσ⟩ := matched u v hk hr hrs h hy ha ht hv hj he hj' hl hR hi hG hk' hK
  have hz := u.ctl.nn j hj
  have hh := kappa_bound (separated_copies v i) (by linarith [dist_nonneg (x := point j) (y := a)])
    hz he h₃ h₄ σ hσ (a' := a) (mem_union_left _ hp) (mem_union_left _ hp) hd
    (by rw [dist_self];linarith)
  linarith only [h₂,(abs_le.mp hh).2]

end Liu.Fold.Rim

/-! ## RimScale — A common scale for kissing deficit, flatness and loss thresholds -/
namespace Liu.Fold.Rim
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module
variable {Y : Finset Space} {P : Finset Point} {p q r : Point} {u v w x y z : ℝ}

open Flat Chamber.Split Oler.Rays
variable {D K : Set Space} {s t A e L C R η : ℝ} {a b c n o : Space} {i j k : Grid}
  {l : ℕ}


def small (R η : ℝ) : ℝ := min 0.01 (η / (1000*((Mesh.siteCap R:ℝ)+1)))

theorem small_pos (R : ℝ) (hh : 0 < η) : 0 < small R η := by unfold small; positivity

theorem small_le (R η : ℝ) : small R η ≤ 0.01 := min_le_left .. 

theorem small_mul (R η : ℝ) : small R η * (1000*((Mesh.siteCap R:ℝ)+1)) ≤ η :=
  (le_div_iff₀ (by positivity)).mp (min_le_right ..)

theorem small_eta (R : ℝ) (hh : 0 < η) : small R η ≤ η := by
  have h := mul_nonneg (small_pos R hh).le (Nat.cast_nonneg (α := ℝ) (Mesh.siteCap R))
  linarith only [small_pos R hh,h,small_mul R η]

theorem small_contact (hh : 0 < η) (hx : x < small R η) (hy : y < small R η) :
    x / Oler.b + Mesh.siteCap R * (80*y) < η := by
  have hb : 0 < Oler.b := by linarith [b_bounds.1]
  have h₁ : x / Oler.b ≤ 30 * small R η := by
    rw [div_le_iff₀ hb]
    linarith only [hx,mul_le_mul_of_nonneg_left b_bounds.1.le (small_pos R hh).le,small_pos R hh]
  have hn := Nat.cast_nonneg (α := ℝ) (Mesh.siteCap R)
  linarith only [h₁,small_pos R hh,small_mul R η,mul_nonneg (small_pos R hh).le hn,
    mul_le_mul_of_nonneg_left hy.le hn]

theorem choose_scale (R A : ℝ) (hh : 0 < η) :
    ∃ l : ℕ, 6912 ≤ l ∧ A ≤ l ∧ R ≤ (l:ℝ)/20 ∧ cutoff l R ≤ small R η := by
  obtain ⟨l,hl⟩ := exists_nat_gt (max (max (6912:ℝ) A)
    (max (20*R) (commonBound*price R/small R η)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  obtain ⟨h₁,hA⟩ := max_lt_iff.mp h₁
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₂
  have hp : 0 < (l:ℝ) := by linarith
  refine ⟨l,by exact_mod_cast h₁.le,hA.le,by linarith,?_⟩
  rw [cutoff,div_mul_eq_mul_div,div_le_iff₀ hp]
  rw [div_lt_iff₀ (small_pos R hh)] at h₃
  exact h₃.le.trans_eq (mul_comm ..)

end Liu.Fold.Rim
