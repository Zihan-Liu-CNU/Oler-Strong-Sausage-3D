module

public import Packing.Allocation
public import Oler.Cut

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

/-! ## Hats — Grid hats and truncation at shallow sites in Section 6 -/
namespace Liu.Fold
open Oler Oler.Local Real Finset

abbrev Grid := Fin 3 → ℤ

def tent (t : ℝ) (k : ℤ) : ℝ := max 0 (1 - |t - k|)
def hat (L : ℝ) (x : Space) (k : Grid) : ℝ := ∏ j, tent (x j / L) (k j)
def corner (L : ℝ) (x : Space) (u : Fin 3 → Bool) : Grid :=
  fun j => ⌊x j / L⌋ + if u j then 1 else 0
def cube (L : ℝ) (x : Space) : Finset Grid := univ.image (corner L x)

variable {L : ℝ} {x : Space} {k : Grid} {G : Finset Grid}

theorem tent_nn (t : ℝ) (k : ℤ) : 0 ≤ tent t k := le_max_left _ _
theorem tent_le (t : ℝ) (k : ℤ) : tent t k ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))
theorem hat_nn (L : ℝ) (x : Space) (k : Grid) : 0 ≤ hat L x k :=
  prod_nonneg fun _ _ => tent_nn _ _

theorem tent_pair (t : ℝ) :
    ∑ b : Bool, tent t (⌊t⌋ + if b then 1 else 0) = 1 := by
  have h₀ := Int.floor_le t
  have h₁ := Int.lt_floor_add_one t
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, add_zero, tent, Int.cast_add,
    Int.cast_one]
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem tent_pos {t : ℝ} {m : ℤ} (h : 0 < tent t m) : m = ⌊t⌋ ∨ m = ⌊t⌋+1 := by
  have hh := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  obtain ⟨ha,hb⟩ := abs_lt.mp (show |t - (m:ℝ)| < 1 by linarith)
  have h₀ : ⌊t⌋ < m+1 := by exact_mod_cast
    (show (⌊t⌋:ℝ) < (m:ℝ)+1 by linarith [Int.floor_le t])
  have h₁ : m < ⌊t⌋+2 := by exact_mod_cast
    (show (m:ℝ) < (⌊t⌋:ℝ)+2 by linarith [Int.lt_floor_add_one t])
  omega

theorem support (h : 0 < hat L x k) : k ∈ cube L x := by
  refine mem_image.mpr ⟨fun j => decide (k j ≠ ⌊x j / L⌋), mem_univ _,?_⟩
  funext j
  have hh : 0 < tent (x j / L) (k j) := by
    by_contra! hl
    have he := hl.antisymm (tent_nn _ _)
    exact h.ne' (prod_eq_zero (mem_univ j) he)
  rcases tent_pos hh with e|e <;> simp [corner,e]

theorem cube_card (L : ℝ) (x : Space) : (cube L x).card ≤ 8 := by
  apply card_image_le.trans
  simp

theorem hats (hc : cube L x ⊆ G) : ∑ k ∈ G, hat L x k = 1 := by
  have hi : Function.Injective (corner L x) := by
    intro a b e
    funext j
    have he := congrFun e j
    unfold corner at he
    cases ha : a j <;> cases hb : b j <;> simp_all
  rw [← sum_subset hc (fun i _ hu => le_antisymm
    (le_of_not_gt (fun hh => hu (support hh))) (hat_nn _ _ _)),cube,sum_image hi.injOn]
  exact (Fintype.prod_sum (κ := fun _ : Fin 3 => Bool)
    (fun j b => tent (x j / L) (⌊x j / L⌋ + if b then 1 else 0))).symm.trans
    (by simp only [tent_pair,prod_const_one])

theorem clipped {z : Grid → ℝ} (hL : 0 < L)
    (hz : ∀ k ∈ G, z k ≤ hat L x k) :
    (∑ k ∈ G, z k) - 72/L ≤ ∑ k ∈ G, max 0 (z k-9/L) := by
  have hh (k) (hk : k ∈ G) :
      z k ≤ max 0 (z k-9/L) + if k ∈ cube L x then 9/L else 0 := by
    split
    · linarith [le_max_right (0:ℝ) (z k-9/L)]
    next hn =>
      have ht := le_of_not_gt (fun h => hn (support (k := k) h))
      exact (hz k hk).trans (ht.trans (by simp))
  have h := sum_le_sum hh
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have hu : ((G.filter fun k => k ∈ cube L x).card:ℝ) ≤ 8 := by
    exact_mod_cast (card_le_card (show (G.filter fun k => k ∈ cube L x) ⊆ cube L x from
      fun _ hi => (mem_filter.mp hi).2)).trans (cube_card L x)
  rw [show 72/L = 8 * (9/L) by ring]
  linarith [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 9/L by positivity)]

theorem tent_diff (a b : ℝ) (z : ℤ) : tent a z - tent b z ≤ |a-b| := by
  have h := le_trans (le_abs_self _) (abs_abs_sub_abs_le_abs_sub (b-z) (a-z))
  rw [show b-z-(a-z) = b-a by ring, abs_sub_comm b a] at h
  unfold tent
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (abs_nonneg _) (le_max_left _ _)
  linarith [le_max_right 0 (1-|b-z|)]

theorem pair_diff {a b c d u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : a-b ≤ u) (h2 : c-d ≤ v) : a*c-b*d ≤ u+v := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hd, mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_right hd' hu, mul_le_mul_of_nonneg_right ha' hv]

theorem hat_diff (hL : 0 < L) (x y : Space) (k : Grid) :
    hat L x k - hat L y k ≤ √3 * dist x y / L := by
  have h (j : Fin 3) : tent (x j / L) (k j) - tent (y j / L) (k j) ≤
      dist (x j) (y j) / L := by
    convert tent_diff (x j / L) (y j / L) (k j) using 1
    rw [← sub_div,abs_div,abs_of_pos hL,Real.dist_eq]
  have ht (j : Fin 3) : 0 ≤ dist (x j) (y j) / L := by positivity
  have h₀ := pair_diff (tent_nn _ _) (tent_le _ _) (tent_nn _ _) (tent_le _ _)
    (ht 0) (ht 1) (h 0) (h 1)
  unfold hat
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  refine le_trans (pair_diff (mul_nonneg (tent_nn _ _) (tent_nn _ _))
    ((mul_le_of_le_one_right (tent_nn _ _) (tent_le _ _)).trans (tent_le _ _))
    (tent_nn _ _) (tent_le _ _) (add_nonneg (ht 0) (ht 1)) (ht 2) h₀ (h 2)) ?_
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hL.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3), EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  let d := fun j : Fin 3 => dist (x j) (y j)
  change (d 0+d 1+d 2)^2 ≤ 3*(d 0^2+d 1^2+d 2^2)
  nlinarith only [sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)]

theorem localized (hL : 0 < L) {p y : Space} (h : dist p y ≤ 5) (i : Grid) :
    max 0 (hat L p i - 9/L) ≤ hat L y i := by
  have h₀ : √3 ≤ 9/5 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hh : √3 * dist p y ≤ 9 := by
    nlinarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg 3)]
  exact max_le (hat_nn _ _ _) (by
    linarith [hat_diff hL p y i, div_le_div_of_nonneg_right hh hL.le])

end Liu.Fold

/-! ## Reserve — Different shallow sets in different windows of Lemma 6.1 -/
namespace Liu.Fold
open Oler Oler.Local Real Finset MeasureTheory

structure Boundary (X : Finset Space) (s e : ℝ) extends Diagram s e where
  L : ℝ
  large : 6912 ≤ L
  G : Finset Grid
  full : ∀ p ∈ X, cube L p ⊆ G
  shallow : Grid → Finset Space
  height : Grid → Space → ℝ
  small : ∀ i ∈ G, ∀ p ∈ shallow i, p ∈ X ∧ p ∈ I ∧ p ∈ P ∧
    d p ≤ height i p ∧ height i p ≤ 1/2
  Δ : Grid → Measure Space
  ξ : Grid → Space → Measure Space
  finite : ∀ i p, IsFiniteMeasure (ξ i p)
  support : ∀ i ∈ G, ∀ p ∈ shallow i, ∀ᵐ y ∂ξ i p, dist p y ≤ 5
  dominates : ∀ i ∈ G, ∑ p ∈ shallow i, ξ i p ≤ Δ i
  charge_le : ∀ i ∈ G, ∀ p ∈ shallow i, charge (height i p) ≤ (ξ i p).real Set.univ
  integrable : ∀ i ∈ G, Integrable (fun y => hat L y i) (Δ i)

namespace Boundary
variable {X : Finset Space} {s e : ℝ} (w : Boundary X s e)

def loss (i : Grid) := ∫ y, hat w.L y i ∂w.Δ i

theorem relocated (i) (hi : i ∈ w.G) (u : Space → ℝ) (hu : ∀ p ∈ w.shallow i, 0 ≤ u p)
    (test : ∀ p ∈ w.shallow i, ∀ y, dist p y ≤ 5 → u p ≤ hat w.L y i) :
    ∑ p ∈ w.shallow i, u p * charge (w.height i p) ≤ w.loss i := by
  have := w.finite i
  exact test_weights _ _ (w.dominates i hi) _ _ _ (w.integrable i hi)
    (Filter.Eventually.of_forall fun _ => hat_nn _ _ _) (w.charge_le i hi) hu
    (fun p hp => (w.support i hi p hp).mono (test p hp))

def z (p : Space) (i : Grid) := if p ∈ w.shallow i then hat w.L p i else 0
def a (p : Space) := ∑ i ∈ w.G, w.z p i
def Z := ∑ i ∈ w.G, ∑ p ∈ w.shallow i, hat w.L p i
def T := ∑ i ∈ w.G, w.loss i

theorem pos : 0 < w.L := by linarith [w.large]

theorem loss_nn (i) (hi : i ∈ w.G) : 0 ≤ w.loss i := by
  simpa using w.relocated i hi (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ _ _ => hat_nn _ _ _)

theorem loss_sum_nn : 0 ≤ w.T := sum_nonneg w.loss_nn

theorem z_le (p i) : w.z p i ≤ hat w.L p i := by
  unfold z
  split
  · exact le_rfl
  exact hat_nn _ _ _

theorem a_le (p) : w.a p ≤ 1 := by
  by_cases hp : p ∈ X
  · exact (sum_le_sum (fun i _ => w.z_le p i)).trans (hats (w.full p hp)).le
  have hz (i) (hi : i ∈ w.G) : w.z p i = 0 :=
    ite_eq_right fun hh => hp (w.small i hi p hh).1
  unfold a
  rw [sum_eq_zero hz]
  norm_num

theorem sum_z : ∑ p ∈ w.I, w.a p = w.Z := by
  unfold Z a
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  unfold z
  rw [← sum_filter,show w.I.filter (fun p => p ∈ w.shallow i) = w.shallow i by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(w.small i hi p h).2.1,h⟩⟩]

theorem local_loss (i) (hi : i ∈ w.G) :
    ∑ p ∈ w.I, max 0 (w.z p i-9/w.L) * charge (w.d p) ≤ w.loss i := by
  have hs : w.shallow i ⊆ w.I := fun p hp => (w.small i hi p hp).2.1
  rw [← sum_subset hs (by
    intro p _ hn
    rw [z,ite_eq_right hn,max_eq_left (sub_nonpos.mpr (div_nonneg (by norm_num) w.pos.le)),zero_mul])]
  apply le_trans _ (w.relocated i hi (fun p => max 0 (hat w.L p i-9/w.L))
    (fun _ _ => le_max_left _ _) (fun _ _ _ h => localized w.pos h _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hI,_,hl,hu⟩ := w.small i hi p hp
  rw [z,ite_eq_left hp]
  exact mul_le_mul_of_nonneg_left (comp_mono (w.range p hI).1 hl hu) (le_max_left _ _)

theorem payment :
    ∑ p ∈ w.I, (w.a p - 72/w.L)*charge (w.d p) ≤ w.T := by
  have h := sum_le_sum w.local_loss
  rw [sum_comm] at h
  refine le_trans (sum_le_sum fun p hp => ?_) h
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (clipped w.pos (fun i _ => w.z_le p i))
    (comp_nonneg (w.range p hp).1 (w.range p hp).2)

theorem at_site (p) (hp : p ∈ w.I) :
    w.a p - 0.96*((w.a p-72/w.L)*charge (w.d p)) + 0.04*w.β p ≤
      W (w.d p) + 2/√3 * w.excess p := by
  have he : 0 ≤ w.excess p := by unfold Diagram.excess; split <;> simp
  have hs : 0.04 ≤ 2/√3 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])
  have hh := mul_le_mul_of_nonneg_right hs he
  obtain ⟨hl,hu⟩ := w.range p hp
  unfold Diagram.β Diagram.extra
  split
  · have h := A.point_reserve (A := charge (w.d p)) w.large (w.a_le p) hu (weight_bound hl hu) rfl (comp_nonneg hl hu)
    linarith
  next hn =>
    have ha : w.a p = 0 := sum_eq_zero fun i hi => ite_eq_right (fun h => hn (w.small i hi p h).2.2.1)
    rw [ha,w.aux p hp hn,weight_zero,charge_zero]
    linarith

/-- The term β includes auxiliary points, positive parts and depth. -/
theorem reserve : w.Z - 0.96*w.T ≤ 2/√3*s - 0.04*w.total + e := by
  have h := (sum_le_sum w.at_site).trans w.shadow
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,w.sum_z] at h
  unfold Diagram.total
  linarith only [h,w.payment]

end Boundary
end Liu.Fold

/-! ## Marked — Testing marked measures of zero total mass in Sections 6.2–6.3 -/
namespace Liu.Fold
open Oler MeasureTheory Real Finset

theorem hat_le (L : ℝ) (x : Space) (i : Grid) : hat L x i ≤ 1 :=
  by
    unfold hat
    rw [Fin.prod_univ_three]
    exact (mul_le_of_le_one_right (mul_nonneg (tent_nn _ _) (tent_nn _ _)) (tent_le _ _)).trans
      ((mul_le_of_le_one_right (tent_nn _ _) (tent_le _ _)).trans (tent_le _ _))

theorem hat_cont (L : ℝ) (i : Grid) : Continuous (fun p => hat L p i) := by
  unfold hat tent
  fun_prop

theorem test_integrable (L : ℝ) (i : Grid) (μ : Measure Space) [IsFiniteMeasure μ] :
    Integrable (fun p => hat L p i) μ := by
  apply Integrable.of_bound (hat_cont L i).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (hat_nn _ _ _)]
  exact hat_le _ _ _

theorem average {L : ℝ} {G : Finset Grid} (μ : Measure Space) [IsFiniteMeasure μ]
    (hs : ∀ᵐ p ∂μ, cube L p ⊆ G) :
    ∑ i ∈ G, ∫ p, hat L p i ∂μ = μ.real Set.univ := by
  rw [← integral_finsetSum G (fun i _ => test_integrable L i μ)]
  have h : (fun p => ∑ i ∈ G, hat L p i) =ᵐ[μ] (fun _ => 1) := hs.mono fun _ h => hats h
  rw [integral_congr_ae h,integral_const,smul_eq_mul,mul_one]

/-- Two finite measures represent the folded positive and negative parts. Fine hat values at marks can be absorbed into them. -/
structure Mark where
  plus : Measure Space
  minus : Measure Space
  fp : IsFiniteMeasure plus
  fm : IsFiniteMeasure minus
  zero : plus.real Set.univ = minus.real Set.univ

attribute [instance] Mark.fp Mark.fm

namespace Mark
variable (m : Mark) (L : ℝ) (G : Finset Grid)

def test (i : Grid) := (∫ p, hat L p i ∂m.plus) - ∫ p, hat L p i ∂m.minus

def Seen : Prop := (∀ᵐ p ∂m.plus, cube L p ⊆ G) ∧ (∀ᵐ p ∂m.minus, cube L p ⊆ G)

theorem cancel (h : m.Seen L G) : ∑ i ∈ G, m.test L i = 0 := by
  unfold test
  rw [sum_sub_distrib,average _ h.1,average _ h.2,m.zero,sub_self]

theorem centered (hL : 0 < L) (q : Space) (i : Grid) (r : ℝ) (_hr : 0 ≤ r)
    (μ : Measure Space) [IsFiniteMeasure μ] (hs : ∀ᵐ p ∂μ, dist p q ≤ r) :
    |(∫ p, hat L p i ∂μ) - μ.real Set.univ * hat L q i| ≤
      μ.real Set.univ * (√3*r/L) := by
  have h : ∀ᵐ p ∂μ, |hat L p i - hat L q i| ≤ √3*r/L := by
    filter_upwards [hs] with p hp
    have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sqrt_nonneg 3)) hL.le
    rw [abs_sub_le_iff]
    exact ⟨(hat_diff hL p q i).trans ha,
      (hat_diff hL q p i).trans (by rwa [dist_comm])⟩
  have hu := integral_mono_ae (test_integrable L i μ) (integrable_const (hat L q i + √3*r/L))
    (h.mono fun p hp => by linarith [(abs_le.mp hp).2])
  have hl := integral_mono_ae (integrable_const (hat L q i - √3*r/L)) (test_integrable L i μ)
    (h.mono fun p hp => by linarith [(abs_le.mp hp).1])
  rw [integral_const,smul_eq_mul] at hl hu
  rw [abs_le]
  constructor <;> linarith

theorem small (hL : 0 < L) (q : Space) (i : Grid) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ᵐ p ∂m.plus, dist p q ≤ r) (hb : ∀ᵐ p ∂m.minus, dist p q ≤ r) :
    |m.test L i| ≤ (m.plus.real Set.univ + m.minus.real Set.univ) * (√3*r/L) := by
  have hp := abs_le.mp (centered L hL q i r hr _ ha)
  have hn := abs_le.mp (centered L hL q i r hr _ hb)
  rw [m.zero] at hp ⊢
  unfold test
  rw [abs_le]
  constructor <;> linarith
end Mark

/-- Replace by a common reference measure and bound absolute errors before summation. -/
theorem replace {G : Finset Grid} {L e : ℝ} (f : Grid → ℝ) (m : Mark)
    (hs : m.Seen L G) (he : ∑ i ∈ G, |f i - m.test L i| ≤ e) : |∑ i ∈ G, f i| ≤ e := by
  have h := (abs_sum_le_sum_abs (fun i => f i - m.test L i) G).trans he
  rwa [sum_sub_distrib,m.cancel _ _ hs,sub_zero] at h

end Liu.Fold

/-! ## Cancellation — Equation (6.2) from overlap counts and local replacement errors -/
namespace Liu.Fold
open Oler Oler.Local MeasureTheory Real Finset

def costAt {α : Type} (A : Finset α) (b : α → ℝ) (active : α → Finset Grid) (j : Grid) :=
  ∑ a ∈ A, if j ∈ active a then b a else 0

theorem overlap {α : Type} {A : Finset α} {b : α → ℝ} {active : α → Finset Grid}
    (J : Finset Grid) {M : ℕ} (hb : ∀ a ∈ A, 0 ≤ b a)
    (hm : ∀ a ∈ A, (active a).card ≤ M) :
    ∑ j ∈ J, costAt A b active j ≤ (M:ℝ) * ∑ a ∈ A, b a := by
  unfold costAt
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh : (J.filter fun j => j ∈ active a) ⊆ active a := fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hh).trans (hm a ha))) (hb a ha)

theorem cost_nn {α : Type} {A : Finset α} {b : α → ℝ} (active : α → Finset Grid)
    (j : Grid) (hb : ∀ a ∈ A, 0 ≤ b a) : 0 ≤ costAt A b active j :=
  sum_nonneg fun a ha => by split; exact hb a ha; exact le_rfl

variable {X : Finset Space} {s e : ℝ} (w : Boundary X s e)

/-- Assign each contact atom to at most M fine grid sites in a coarse window. Test values on the selected atoms are at least 1/16. -/
structure Ledger where
  M : ℕ
  useB : Space → Finset Grid
  countB : ∀ p ∈ w.I, (useB p).card ≤ M
  atoms : Grid → Finset Space
  mass : Grid → Space → ℝ
  test : Grid → Space → ℝ
  useT : Grid → Space → Finset Grid
  countT : ∀ i ∈ w.G, ∀ p ∈ atoms i, (useT i p).card ≤ M
  nn : ∀ i ∈ w.G, ∀ p ∈ atoms i, 0 ≤ mass i p
  lower : ∀ i ∈ w.G, ∀ p ∈ atoms i, 1/16 ≤ test i p
  pay : ∀ i ∈ w.G, ∑ p ∈ atoms i, test i p * mass i p ≤ w.loss i

namespace Ledger
variable {w} (l : Ledger w)

def value (j : Grid) := costAt w.I w.β l.useB j +
    ∑ i ∈ w.G, costAt (l.atoms i) (l.mass i) (l.useT i) j

theorem nonneg (j : Grid) : 0 ≤ l.value j :=
  add_nonneg (cost_nn _ _ w.beta_nn) (sum_nonneg fun i hi => cost_nn _ _ (l.nn i hi))

theorem spent (i) (hi : i ∈ w.G) : ∑ p ∈ l.atoms i, l.mass i p ≤ 16*w.loss i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l.pay i hi) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  exact sum_le_sum fun p hp => by
    linarith [mul_le_mul_of_nonneg_right (l.lower i hi p hp) (l.nn i hi p hp)]

/-- (6.4) -/
theorem balance (J : Finset Grid) :
    ∑ j ∈ J, l.value j ≤ l.M*w.total + 16*(l.M:ℝ)*w.T := by
  unfold value Boundary.T
  rw [sum_add_distrib,sum_comm (s := J) (t := w.G),mul_sum]
  refine add_le_add (overlap J w.beta_nn l.countB) (sum_le_sum fun i hi => ?_)
  refine le_trans (overlap J (l.nn i hi) (l.countT i hi)) ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (l.spent i hi) (by positivity)
end Ledger

/-- Each term includes the fine hat evaluated at its mark. -/
structure LocalMark extends Mark where
  q : Space
  r : ℝ
  nn : 0 ≤ r
  left : ∀ᵐ p ∂plus, dist p q ≤ r
  right : ∀ᵐ p ∂minus, dist p q ≤ r

def LocalMark.scale (m : LocalMark) :=
  (m.plus.real Set.univ + m.minus.real Set.univ) * (√3*m.r)

structure Fine (error : ℝ) where
  J : Finset Grid
  marks : Grid → Grid → LocalMark
  l : Ledger w
  C : ℝ
  η : ℝ
  c_nn : 0 ≤ C
  pos : 0 < η
  size : 16*C*l.M ≤ 0.02*η*w.L
  local_bound : ∀ j ∈ J, ∑ i ∈ w.G, (marks j i).scale ≤ C
  err : Grid → ℝ
  nn : ∀ j ∈ J, 0 ≤ err j
  total : ∑ j ∈ J, err j ≤ error
  compare : ∀ j ∈ J, l.value j < η → C / w.L ≤ err j ∨
    ∃ m : Mark, m.Seen w.L w.G ∧
      ∑ i ∈ w.G, |(marks j i).test w.L i - m.test w.L i| ≤ err j

namespace Fine
variable {w} {error : ℝ} (f : Fine w error)

def part (j i : Grid) := (f.marks j i).test w.L i
def col (j : Grid) := ∑ i ∈ w.G, f.part j i
def F := ∑ j ∈ f.J, f.col j

theorem uniform (j) (hj : j ∈ f.J) : |f.col j| ≤ f.C/w.L := by
  apply le_trans (abs_sum_le_sum_abs (f.part j) w.G)
  apply le_trans _ (div_le_div_of_nonneg_right (f.local_bound j hj) w.pos.le)
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  let m := f.marks j i
  have h := m.small w.L w.pos m.q i m.r m.nn m.left m.right
  unfold LocalMark.scale
  rw [← mul_div_assoc] at h
  exact h

theorem charge_col (j) (hj : j ∈ f.J) :
    |f.col j| ≤ (f.C/w.L/f.η)*f.l.value j + f.err j := by
  have hk : 0 ≤ f.C/w.L/f.η :=
    div_nonneg (div_nonneg f.c_nn w.pos.le) f.pos.le
  by_cases h : f.l.value j < f.η
  · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hk (f.l.nonneg j)))
    rcases f.compare j hj h with hl|⟨m,hs,he⟩
    · exact (f.uniform j hj).trans hl
    exact replace (f.part j) m hs he
  refine (f.uniform j hj).trans (le_trans ?_ (le_add_of_nonneg_right (f.nn j hj)))
  simpa only [div_mul_cancel₀ _ f.pos.ne'] using mul_le_mul_of_nonneg_left (le_of_not_gt h) hk

theorem cancellation : |f.F| ≤ 0.02*(w.total+w.T)+error := by
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum f.charge_col)
  rw [sum_add_distrib,← mul_sum] at h
  have h₀ : 0 ≤ f.C/w.L/f.η := div_nonneg (div_nonneg f.c_nn w.pos.le) f.pos.le
  have h₁ : f.C/w.L/f.η*(16*f.l.M) ≤ 0.02 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ f.pos, div_le_iff₀ w.pos]
    linarith only [f.size]
  have h₂ : (f.l.M:ℝ)*w.total + 16*(f.l.M:ℝ)*w.T ≤ 16*(f.l.M:ℝ)*(w.total+w.T) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) f.l.M) w.total_nn]
  refine h.trans (add_le_add ?_ f.total)
  refine (mul_le_mul_of_nonneg_left ((f.l.balance _).trans h₂) h₀).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (add_nonneg w.total_nn w.loss_sum_nn)

end Fine
end Liu.Fold

/-! ## Family — Summing folded windows and taking the maximum -/
namespace Liu.Fold
open Oler Oler.Local MeasureTheory Real Finset

def inside (D : Set Space) (L : ℝ) (i : Grid) := ∫ p in D, hat L p i

/-- Use the same Lebesgue measure inside the body for all coarse-window decompositions. -/
structure Scheme (D : Set Space) (X : Finset Space) (s e₁ e₂ e₃ : ℝ) where
  w : Boundary X s e₁
  fine : Fine w e₂
  cover : ∀ p ∈ D, cube w.L p ⊆ w.G
  gap : Grid → ℝ
  wall : 2*√2*(∑ i ∈ w.G, gap i) ≤ e₃
  expand : ∀ i ∈ w.G, ∑ j ∈ fine.J, fine.part j i =
    2*(∑ p ∈ X, hat w.L p i) - (∑ p ∈ w.shallow i, hat w.L p i) -
      2*√2*(inside D w.L i + gap i) + w.loss i

theorem Scheme.identity {D X s e₁ e₂ e₃} (a : Scheme D X s e₁ e₂ e₃)
    (hD : IsCompact D) :
    2*((X.card:ℝ)-√2*volume.real D) = a.fine.F - a.w.T + a.w.Z +
      2*√2*(∑ i ∈ a.w.G, a.gap i) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hv : (∑ i ∈ a.w.G, inside D a.w.L i) = volume.real D := by
    have h := average (L := a.w.L) (G := a.w.G) (volume.restrict D)
      ((ae_restrict_mem hD.measurableSet).mono fun p hp => a.cover p hp)
    simpa only [inside,measureReal_def,Measure.restrict_apply_univ] using h
  have hx : ∑ i ∈ a.w.G, ∑ p ∈ X, hat a.w.L p i = (X.card:ℝ) := by
    rw [sum_comm,sum_congr rfl (fun p hp => hats (a.w.full p hp))]
    simp
  unfold Fine.F Fine.col Boundary.T Boundary.Z
  rw [sum_comm,sum_congr rfl a.expand]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hv,hx]
  ring

/-- Geometric inputs for boundary charts, marked decompositions and local replacement. -/
def Family (r s : ℝ) : Prop :=
  ∃ t₀ c₁ c₂ c₃ : ℝ, ∀ K, Body K → Roundness r s K →
    ∀ t : ℝ, 1 ≤ t → t₀ ≤ t → ∀ X, Fits K t X →
      Nonempty (Scheme (dilate K t) X (S K*t^2) (c₁*t) (c₂*t) (c₃*t))

theorem windows {r s : ℝ} (h : Family r s) : Link.WindowEstimates r s := by
  obtain ⟨u,c,d,e,h⟩ := h
  refine ⟨u,c,d,e,fun K hk hr t ht hu X hx => ?_⟩
  obtain ⟨a⟩ := h K hk hr t ht hu X hx
  have he := a.identity (hk.1.image (by fun_prop))
  rw [volume_dilate K (by linarith)] at he
  exact ⟨_,_,_,_,_,a.w.total_nn,a.w.loss_sum_nn,he,a.w.reserve,a.fine.cancellation,a.wall⟩

theorem linear {r s : ℝ} (h : Family r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*V K*t^3 + S K/√3*t^2 + C*t :=
  Link.linear_max (windows h)
end Liu.Fold
