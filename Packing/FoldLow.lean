module

public import Packing.FoldActive

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## FoldGrid — Total scale and column balance on the common grid of several windows -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

def commonBound := (Flat.multiplicity 3 : ℝ) * groupBound

theorem commonBound_nn : 0 ≤ commonBound := mul_nonneg (by positivity) groupBound_nn

variable {H : Grid → Finset Space} {A : Grid → Set Space} {d : Grid → Space → ℝ}
  (w : ∀ i, Window Y (H i) (A i) (d i)) {L : ℝ}

def commonSet (G : Finset Grid) := G.biUnion fun i => (w i).bins

theorem grid_scale (G : Finset Grid) (L : ℝ) (j : Grid) :
    ∑ i ∈ G, ((w i).active L j i).scale ≤ commonBound := by
  let B := G.filter fun i => dist (point i) (L⁻¹ • point j) ≤ 3
  have he : ∀ i ∈ G, i ∉ B → ((w i).active L j i).scale = 0 := by
    intro i hi hn
    have hd : ¬ dist (point i) (L⁻¹ • point j) ≤ 3 :=
      fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    rw [Window.active,ite_eq_right hd,null_scale]
  rw [← sum_subset (show B ⊆ G from filter_subset ..) he]
  refine (sum_le_sum (g := fun _ => groupBound) fun i hi => ?_).trans ?_
  · rw [Window.active,ite_eq_left (mem_filter.mp hi).2]
    exact (w i).gather_bound j
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Flat.count G _ 3)) groupBound_nn

theorem grid_balance {G : Finset Grid} (hl : 12 ≤ L) {i : Grid} (hi : i ∈ G) :
    ∑ j ∈ commonSet w G, ((w i).active L j i).test L i =
      2*(∑ p ∈ Y, hat L p i) - (∑ p ∈ H i, hat L p i) -
        2*√2*inside (A i) L i + ∫ p, hat L p i ∂(w i).Δ := by
  simp only [Window.active_test _ hl]
  have hh : (w i).bins ⊆ commonSet w G :=
    fun _ hj => mem_biUnion.mpr ⟨i,hi,hj⟩
  rw [(w i).total hh]
  exact ((w i).integral (by linarith : 0 < L) i).2

end Liu.Fold.Chamber.Split

/-! ## FoldCover — A finite coarse grid for a convex body with interior and supporting windows -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

variable {D : Set Space} {L : ℝ} {i : Grid}

theorem cube_range (hl : 0 < L) (hi : i ∈ cube L p) :
    dist (L • point i) p ≤ 2*L := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  have hh (k : Fin 3) :
      dist ((L • point (Liu.Fold.corner L p u)) k) (p k) ^ 2 ≤ L^2 := by
    apply pow_le_pow_left₀ dist_nonneg _ 2
    change dist (L * ((⌊p k / L⌋ + if u k then 1 else 0 : ℤ) : ℝ)) (p k) ≤ L
    have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (p k / L))
    have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (p k / L))
    rw [Real.dist_eq,abs_le]
    split <;> push_cast <;> constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith [hh 0,hh 1,hh 2,sq_nonneg L]

def hits (D : Set Space) (L : ℝ) (i : Grid) :=
  ∃ p ∈ D, dist (L • point i) p ≤ 2*L

theorem cover_exists (hc : IsCompact D) (hL : 0 < L) :
    ∃ G : Finset Grid, (∀ p ∈ D, cube L p ⊆ G) ∧ ∀ i ∈ G, hits D L i := by
  obtain ⟨b,hb⟩ := hc.isBounded.subset_closedBall 0
  have hf : {i | hits D L i}.Finite := by
    by_contra hn
    obtain ⟨J,hJ,he⟩ := Set.Infinite.exists_subset_card_eq hn (Flat.multiplicity ((2*L+b)/L)+1)
    have h : (J.filter fun j => dist (point j) 0 ≤ (2*L+b)/L) = J := by
      apply filter_true_of_mem
      intro j hj
      obtain ⟨p,hp,hd⟩ := hJ hj
      have hp' := (dist_triangle _ p 0).trans (add_le_add hd (mem_closedBall.mp (hb hp)))
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hL.le] at hp'
      rw [dist_zero_right,le_div_iff₀ hL,mul_comm]
      exact hp'
    have hu := Flat.count J 0 ((2*L+b)/L)
    rw [h,he] at hu
    omega
  obtain ⟨G,hG⟩ := hf.exists_finset_coe
  have he (i : Grid) : i ∈ G ↔ hits D L i := Set.ext_iff.mp hG i
  exact ⟨G,fun p hp i hi => (he i).mpr ⟨p,hp,cube_range hL hi⟩,fun i => (he i).mp⟩

theorem window_cases (hc : IsClosed D) (hi : hits D L i) :
    closedBall (L • point i) (2*L) ⊆ D ∨
      ∃ x ∈ frontier D, dist (L • point i) x ≤ 2*L := by
  let B := closedBall (L • point i) (2*L)
  by_cases h : ∃ x ∈ frontier D, dist (L • point i) x ≤ 2*L
  · exact Or.inr h
  left
  have hb (x) (hx : x ∈ B) (hd : x ∈ D) : x ∈ interior D := by
    by_contra hn
    exact h ⟨x,⟨subset_closure hd,hn⟩,(dist_comm ..).trans_le (mem_closedBall.mp hx)⟩
  obtain ⟨p,hp,hd⟩ := hi
  have hp' : p ∈ B := mem_closedBall.mpr ((dist_comm ..).trans_le hd)
  intro y hy
  by_contra hn
  have he : B ⊆ interior D ∪ Dᶜ := fun x hx =>
    or_iff_not_imp_right.mpr fun hh => hb x hx (not_not.mp hh)
  have ht : IsPreconnected B := (convex_closedBall ..).isPreconnected
  obtain ⟨q,_,hq⟩ := ht _ _ isOpen_interior hc.isOpen_compl he
    ⟨p,hp',hb p hp' hp⟩ ⟨y,hy,hn⟩
  exact hq.2 (interior_subset hq.1)

end Liu.Fold.Chamber.Split

/-! ## FoldChoose — No shallow deduction for interior windows and actual supporting planes for boundary windows -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat Flat.Charts Oler.Rays

variable {D : Set Space} {L : ℝ} {i : Grid}

theorem distant (hc : IsCompact D) :
    ∃ x : Space, ∀ p ∈ D, 1/2 ≤ height x pole p := by
  obtain ⟨b,hb⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨(-(b+1)) • pole,?_⟩
  intro p hp
  have hn := mem_closedBall.mp (hb hp)
  rw [dist_zero_right] at hn
  have ht := abs_real_inner_le_norm p pole
  rw [pole_norm,mul_one] at ht
  rw [height,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,pole_norm]
  linarith [(abs_le.mp ht).1]

theorem full_hat (hL : 0 < L) (h : closedBall (L • point i) (2*L) ⊆ D) :
    inside D L i = ∫ p, hat L p i := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  by_contra hn
  exact hp (h (mem_closedBall.mpr ((dist_comm ..).trans_le
    (Flat.hat_range hL (lt_of_le_of_ne (hat_nn ..) (Ne.symm hn))))))

structure ChartAt (Y : Finset Space) (D : Set Space) (L : ℝ) (i : Grid) where
  x : Space
  n : Space
  unit : ‖n‖ = 1
  lower : ∀ p ∈ D, 0 ≤ height x n p
  data : Window Y (shallow Y x n) (half x n) (height x n)
  region : Set Space
  valid : Region D L i region
  integral : hits D L i → inside (half x n) L i = inside region L i
  boundary : (shallow Y x n).Nonempty →
    x ∈ frontier D ∧ Inward D x n ∧ dist (L • point i) x ≤ 2*L

theorem choose_chart (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hy : UnitSet Y) (hc : IsCompact D) (hd : (Y : Set Space) ⊆ D)
    (hn : ∀ x ∈ frontier D, ∃ z, Inward D x z) (hL : 0 < L) (i : Grid) :
    Nonempty (ChartAt Y D L i) := by
  by_cases he : ∃ x ∈ frontier D, dist (L • point i) x ≤ 2*L
  · obtain ⟨x,hx,hb⟩ := he
    obtain ⟨z,hz⟩ := hn x hx
    obtain ⟨w⟩ := half_window hw hs hy hz.unit (fun _ hp => hz.lower _ (hd hp))
    exact ⟨⟨x,z,hz.unit,hz.lower,w,half x z,Or.inr ⟨x,z,hx,hz,by linarith,rfl⟩,
      fun _ => rfl,fun _ => ⟨hx,hz,hb⟩⟩⟩
  obtain ⟨x,hx⟩ := distant hc
  have hl : ∀ p ∈ D, 0 ≤ height x pole p := fun p hp => le_trans (by norm_num) (hx p hp)
  obtain ⟨w⟩ := half_window hw hs hy pole_norm (fun _ hp => hl _ (hd hp))
  refine ⟨⟨x,pole,pole_norm,hl,w,D,Or.inl rfl,?_,?_⟩⟩
  · intro hi
    have hh := (window_cases hc.isClosed hi).resolve_right he
    exact (full_hat hL (hh.trans (show D ⊆ half x pole from fun p hp => hl p hp))).trans
      (full_hat hL hh).symm
  rintro ⟨p,hp⟩
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  exact False.elim ((hx p (hd hp)).not_gt hh)

end Liu.Fold.Chamber.Split

/-! ## FoldFamily — Simultaneous choice of coarse windows, a common fine grid and measures from upstream results -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

structure Atlas (D : Set Space) (Y : Finset Space) (L : ℝ) where
  large : 6912 ≤ L
  contains : (Y : Set Space) ⊆ D
  G : Finset Grid
  cover : ∀ p ∈ D, cube L p ⊆ G
  touch : ∀ i ∈ G, hits D L i
  chart : ∀ i, ChartAt Y D L i

variable {D K : Set Space} {L t B C : ℝ}

theorem atlas_exists (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hk : Body K) (hy : Fits K t Y) (a : Charts K t B C) (hl : 6912 ≤ L) :
    Nonempty (Atlas (dilate K t) Y L) := by
  have hc : IsCompact (dilate K t) := hk.1.image (by fun_prop)
  have hp : 0 < L := by linarith
  obtain ⟨G,hG,ht⟩ := cover_exists hc hp
  exact ⟨⟨hl,hy.2,G,hG,ht,fun i =>
    (choose_chart hw hs hy.1 hc hy.2 a.support hp i).some⟩⟩

namespace Atlas
variable (a : Atlas D Y L)

def low (i : Grid) := shallow Y (a.chart i).x (a.chart i).n
def depth (i : Grid) := height (a.chart i).x (a.chart i).n
def windows (i : Grid) := (a.chart i).data
def J := commonSet a.windows a.G
def marks (j i : Grid) := (a.windows i).active L j i
def loss (i : Grid) := ∫ p, hat L p i ∂(a.windows i).Δ

include a in
theorem positive : 0 < L := by linarith [a.large]

theorem local_bound (j : Grid) :
    ∑ i ∈ a.G, (a.marks j i).scale ≤ commonBound :=
  grid_scale a.windows a.G L j

theorem balance {i : Grid} (hi : i ∈ a.G) :
    ∑ j ∈ a.J, (a.marks j i).test L i =
      2*(∑ p ∈ Y, hat L p i) - (∑ p ∈ a.low i, hat L p i) -
        2*√2*inside (a.chart i).region L i + a.loss i := by
  rw [← (a.chart i).integral (a.touch i hi)]
  exact grid_balance a.windows (by linarith [a.large] : 12 ≤ L) hi

theorem payment (i : Grid) :
    ∑ p ∈ a.low i, max 0 (hat L p i - 9/L)*charge (a.depth i p) ≤ a.loss i :=
  (a.windows i).payment a.positive i

end Atlas

end Liu.Fold.Chamber.Split

/-! ## FoldBoundary — Applying shallow compensation to the boundary charts and windows -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat
variable {D : Set Space} {L s e : ℝ}

namespace Atlas
variable (a : Atlas D Y L)

/-- Charts must cover the shallow sites from every support plane with depth at most the plane height. -/
structure Rim (s e : ℝ) where
  diagram : Diagram s e
  covers : ∀ i ∈ a.G, ∀ p ∈ a.low i,
    p ∈ diagram.I ∧ p ∈ diagram.P ∧ diagram.d p ≤ a.depth i p

def edge (b : a.Rim s e) : Boundary Y s e where
  toDiagram := b.diagram
  L := L
  large := a.large
  G := a.G
  full p hp := a.cover p (a.contains hp)
  shallow := a.low
  height := a.depth
  small i hi p hp := by
    obtain ⟨h₁,h₂,h₃⟩ := b.covers i hi p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact ⟨hp,h₁,h₂,h₃,hd.le⟩
  Δ i := (a.windows i).Δ
  ξ i := (a.windows i).ξ
  finite i := (a.windows i).finite
  support i _ p hp := ((a.windows i).reserve p hp).2
  dominates i _ := (a.windows i).dominates
  charge_le i _ p hp := ((a.windows i).reserve p hp).1
  integrable i _ := ((a.windows i).integral a.positive i).1

theorem reserve (b : a.Rim s e) :
    (a.edge b).Z - 0.96*(a.edge b).T ≤ 2/√3*s - 0.04*(a.edge b).total + e :=
  (a.edge b).reserve

end Atlas

end Liu.Fold.Chamber.Split

/-! ## FoldLedger — Fine grid accounting from atoms of the loss measure with uniform multiplicity -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

theorem restrict_points (μ : Measure Space) (P : Finset Space) :
    μ.restrict (P : Set Space) = ∑ p ∈ P, μ.restrict {p} := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [coe_insert,Set.insert_eq,Measure.restrict_union'
      (Set.disjoint_singleton_left.mpr hp) (measurableSet_singleton _),ih,sum_insert hp]

theorem point_payment {μ : Measure Space} {L : ℝ} {i : Grid}
    (P : Finset Space) (hf : Integrable (fun p => hat L p i) μ) :
    ∑ p ∈ P, hat L p i * μ.real {p} ≤ ∫ p, hat L p i ∂μ := by
  have hi (p : Space) (_ : p ∈ P) : Integrable (fun x => hat L x i) (μ.restrict {p}) :=
    hf.mono_measure Measure.restrict_le_self
  have he := integral_mono_measure (Measure.restrict_le_self (s := (P : Set Space)))
    (Eventually.of_forall (fun p => hat_nn L p i)) hf
  rw [restrict_points,integral_finsetSum_measure hi] at he
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro p _
  rw [Measure.restrict_singleton,integral_smul_measure,integral_dirac,smul_eq_mul,mul_comm]
  rfl

namespace Atlas
variable {D : Set Space} {L s e : ℝ} (a : Atlas D Y L)

def nearby (R : ℝ) (p : Space) := a.J.filter fun j => dist (point j) p ≤ R

def charged (i : Grid) := Y.filter fun p => 1/16 ≤ hat L p i

def ledger (b : a.Rim s e) (R : ℝ) : Ledger (a.edge b) where
  M := Flat.multiplicity R
  useB := a.nearby R
  countB p _ := Flat.count _ p R
  atoms := fun i => charged (Y := Y) (L := L) i
  mass i p := (a.windows i).Δ.real {p}
  test i p := hat L p i
  useT _ := a.nearby R
  countT _ _ p _ := Flat.count _ p R
  nn _ _ _ _ := measureReal_nonneg
  lower _ _ _ hp := (mem_filter.mp hp).2
  pay i _ := point_payment _ ((a.windows i).integral a.positive i).1

end Atlas

end Liu.Fold.Chamber.Split

/-! ## FoldCompare — Constructing Fine and LocalWindows from replacement errors for common reference marks -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat
namespace Atlas
variable {D : Set Space} {l : ℕ} {s e u : ℝ} (a : Atlas D Y l) (b : a.Rim s e)

def discrepancy (m : Grid → Mark) (j : Grid) :=
  ∑ i ∈ a.G, |(a.marks j i).test l i - (m j).test l i|

def expense (b : a.Rim s e) (R η : ℝ) (m : Grid → Mark) (j : Grid) :=
  if (a.ledger b R).value j < η then min (commonBound/l) (a.discrepancy m j) else 0

theorem expense_nn (R η : ℝ) (m : Grid → Mark) (j : Grid) : 0 ≤ a.expense b R η m j := by
  unfold expense
  split
  · exact le_min (div_nonneg commonBound_nn a.positive.le) (sum_nonneg fun _ _ => abs_nonneg _)
  exact le_rfl

/-- Use the common reference only at low-cost sites in the low-loss comparison. -/
structure Comparison (b : a.Rim s e) (u : ℝ) where
  R : ℝ
  η : ℝ
  pos : 0 < η
  size : 16*commonBound*Flat.multiplicity R ≤ 0.02*η*l
  refMark : Grid → Mark
  visible : ∀ j ∈ a.J, (a.ledger b R).value j < η →
    a.discrepancy refMark j < commonBound / l → (refMark j).Seen l a.G
  bound : ∑ j ∈ a.J, a.expense b R η refMark j ≤ u

def finishFine (c : a.Comparison b u) : Fine (a.edge b) u where
  J := a.J
  marks := a.marks
  l := a.ledger b c.R
  C := commonBound
  η := c.η
  c_nn := commonBound_nn
  pos := c.pos
  size := c.size
  local_bound j _ := a.local_bound j
  err := a.expense b c.R c.η c.refMark
  nn j _ := a.expense_nn b _ _ _ j
  total := c.bound
  compare j hj h := by
    rw [expense,ite_eq_left h]
    rcases le_or_gt (commonBound / l) (a.discrepancy c.refMark j) with hn|hn
    · exact Or.inl (le_min le_rfl hn)
    exact Or.inr ⟨c.refMark j,c.visible j hj h hn,le_min hn.le le_rfl⟩

def finish (c : a.Comparison b u) : LocalWindows D Y l s e u where
  w := a.edge b
  length := rfl
  fine := a.finishFine b c
  cover := a.cover
  U i := (a.chart i).region
  chart i _ := (a.chart i).valid
  balance _ hi := a.balance hi

end Atlas

end Liu.Fold.Chamber.Split

/-! ## FoldResult — Assembly of Theorem A from geometric estimates -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

variable {K : Set Space} {r s t C : ℝ} {l : ℕ}

/-- The upstream estimates supply the window identities and uniform fine grid bounds without requiring boundary charts. -/
theorem window_family (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hk : Body K) (hy : Fits K t Y) (a : Charts K t (100*l) C) (hl : 6912 ≤ l) :
    ∃ v : Atlas (dilate K t) Y l,
      (∀ j, ∑ i ∈ v.G, (v.marks j i).scale ≤ commonBound) ∧
      (∀ i ∈ v.G, ∑ j ∈ v.J, (v.marks j i).test l i =
        2*(∑ p ∈ Y, hat l p i) - (∑ p ∈ v.low i, hat l p i) -
          2*√2*inside (v.chart i).region l i + v.loss i) ∧
      ∀ i, ∑ p ∈ v.low i, max 0 (hat l p i - 9/l)*charge (v.depth i p) ≤ v.loss i := by
  obtain ⟨v⟩ := atlas_exists hw hs hk hy a (show (6912:ℝ) ≤ l by exact_mod_cast hl)
  exact ⟨v,v.local_bound,fun _ hi => v.balance hi,v.payment⟩

/-- Boundary charts and replacement estimates must hold for the same windows. Arbitrary choices of marks are unnecessary. -/
def GeometricEstimates (r s : ℝ) : Prop :=
  ∃ (l : ℕ) (t₀ c₁ c₂ : ℝ), 6912 ≤ l ∧ ∀ K, Body K → Roundness r s K →
    ∀ t : ℝ, 1 ≤ t → t₀ ≤ t → ∀ Y, Fits K t Y →
      ∀ _a : Charts K t (100*l) (coeff r s (100*l)),
        ∃ (v : Atlas (dilate K t) Y l) (b : v.Rim (Oler.S K*t^2) (c₁*t)),
          Nonempty (v.Comparison b (c₂*t))

theorem construction (h : GeometricEstimates r s) : Flat.Construction r s := by
  obtain ⟨l,t₀,c₁,c₂,hl,h⟩ := h
  refine ⟨l,t₀,c₁,c₂,by omega,?_⟩
  intro K hk hr t ht h₀ X hx a
  obtain ⟨v,b,⟨c⟩⟩ := h K hk hr t ht h₀ X hx a
  exact ⟨v.finish b c⟩

theorem linear (hr : 0 < r) (hrs : r < s) (h : GeometricEstimates r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t:ℝ) ≤ √2*Oler.V K*t^3 + Oler.S K/√3*t^2 + C*t :=
  Flat.linear hr hrs (construction h)

end Liu.Fold.Chamber.Split

/-! ## FoldLow — Boundary depth and reflected kissing deficits near low-loss fine grid sites -/
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Flat

theorem entry_le {α : Type} {A : Finset α} {g : α → ℝ} {active : α → Finset Grid}
    {p : α} {j : Grid} (hg : ∀ p ∈ A, 0 ≤ g p) (hp : p ∈ A) (hj : j ∈ active p) :
    g p ≤ costAt A g active j := by
  unfold costAt
  have hh := single_le_sum (f := fun q => if j ∈ active q then g q else 0)
    (fun q hq => by split <;> [exact hg q hq;exact le_rfl]) hp
  rwa [ite_eq_left hj] at hh

namespace Atlas
variable {D : Set Space} {L s e R η : ℝ} (a : Atlas D Y L) (r : a.Rim s e)
  {j i : Grid}

theorem ledger_atom (hi : i ∈ a.G) (hp : p ∈ Y) (ht : 1/16 ≤ hat L p i)
    (hj : j ∈ a.J) (hd : dist (point j) p ≤ R) :
    (a.windows i).Δ.real {p} ≤ (a.ledger r R).value j := by
  let l := a.ledger r R
  have hn (k) (hk : k ∈ (a.edge r).G) :
      0 ≤ costAt (l.atoms k) (l.mass k) (l.useT k) j :=
    cost_nn _ _ (l.nn k hk)
  have hi' : i ∈ (a.edge r).G := hi
  refine le_trans ?_ (le_add_of_nonneg_left (cost_nn l.useB j (a.edge r).beta_nn))
  refine le_trans ?_ (single_le_sum hn hi')
  exact entry_le (l.nn i hi') (show p ∈ l.atoms i from mem_filter.mpr ⟨hp,ht⟩)
    (show j ∈ l.useT i p from mem_filter.mpr ⟨hj,hd⟩)

theorem low_boundary (hj : j ∈ a.J) (h : (a.ledger r R).value j < η) (hη : η ≤ 1)
    (hp : p ∈ r.diagram.I) (hd : dist (point j) p ≤ R) :
    p ∈ r.diagram.P ∧ r.diagram.d p < η ∧ r.diagram.excess p < η := by
  let l := a.ledger r R
  have h₁ := entry_le (a.edge r).beta_nn (show p ∈ (a.edge r).I from hp)
    (show j ∈ l.useB p from mem_filter.mpr ⟨hj,hd⟩)
  have h₂ : r.diagram.β p < η := lt_of_le_of_lt (h₁.trans (le_add_of_nonneg_right
    (sum_nonneg fun i hi => cost_nn _ j (l.nn i hi)))) h
  have hx : 0 ≤ r.diagram.excess p := by unfold Diagram.excess;split <;> simp
  have hu := (r.diagram.range p hp).1
  rw [Diagram.β,Diagram.extra] at h₂
  split at h₂
  · rename_i hm
    exact ⟨hm,by linarith,by linarith⟩
  linarith

theorem low_contact (hi : i ∈ a.G) :
    ∃ (w : HalfPacking) (f : Space ≃ᵢ Space),
      w.X.image f = Y ∧ (∀ p, a.depth i (f p) = Circular.level p) ∧
      ∀ p ∈ w.X, 1/16 ≤ hat L (f p) i → ∀ j ∈ a.J, dist (point j) (f p) ≤ R →
        (a.ledger r R).value j < η → kappa w.Y p < η / b := by
  obtain ⟨w,f,he,hd,hc⟩ := (a.windows i).contact
  refine ⟨w,f,he,hd,?_⟩
  intro p hp ht j hj hr hu
  have hy : f p ∈ Y := he ▸ mem_image_of_mem f hp
  rw [lt_div_iff₀ (by linarith [b_bounds.1] : 0 < b),mul_comm]
  exact lt_of_le_of_lt ((hc p hp).trans (a.ledger_atom r hi hy ht hj hr)) hu

end Atlas

end Liu.Fold.Chamber.Split
