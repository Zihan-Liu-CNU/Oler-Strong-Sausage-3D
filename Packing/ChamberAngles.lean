module

public import Packing.Applications

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical ENNReal RealInnerProductSpace

/-! ## ChamberPiece — Loss measure (3.4) from mesh cells and exposed patches -/
namespace Liu.Fold.Chamber
open Oler Oler.Local MeasureTheory Metric Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {F : Set Space}

/-- Whole noncritical cells may have coincident marks. -/
structure Piece (m : Mesh Y n) where
  cells : Finset (Fin n)
  Q : Set Space
  bQ : Space
  measurable : MeasurableSet Q
  short : Q ⊆ closedBall bQ 2
  raw : ∀ c ∈ cells, ¬(m.crit c).Nonempty
  tile : (⋃ c ∈ cells, m.bulk.body c) =ᵐ[volume] Q ∩ covered Y
  patches : ∀ c ∈ cells, m.exposed.body c ⊆ closedBall bQ 2
  marks : ∀ c ∈ cells, m.mark c ∈ closedBall bQ 2

namespace Piece
variable (P : Piece m)
def gap := P.Q \ covered Y
theorem gap_meas : MeasurableSet P.gap :=
  P.measurable.diff (covered_compact Y).measurableSet
theorem finite : volume P.Q ≠ ⊤ :=
  measure_ne_top_of_subset P.short measure_closedBall_lt_top.ne
theorem gap_finite : volume P.gap ≠ ⊤ :=
  measure_ne_top_of_subset Set.sdiff_subset P.finite

def alpha (v : Space) := ∑ c ∈ P.cells, m.coef c v
def mass := rho*volume.real P.Q - ∑ v ∈ Y, P.alpha v
def signed : SM :=
  (∑ c ∈ P.cells, (m.nuCell c - m.P c)) + rho • boundedPart volume P.gap P.gap_finite

theorem cut_eval (hf : MeasurableSet F) :
    P.signed F = (∑ c ∈ P.cells, (tau*m.exposed.part c F + m.bonus c F)) +
      rho*volume.real (F ∩ P.gap) := by
  rw [signed,add_apply,sums,smul_apply,smul_eq_mul,part_apply hf]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [sub_apply,m.cell_eval,Mesh.bonus,ite_eq_right (P.raw c hc),ite_eq_right (P.raw c hc)]
  ring

theorem positive_charge (h : m.Laws) : 0 ≤ P.signed := by
  apply VectorMeasure.le_iff.mpr
  intro F hf
  rw [zero_apply,P.cut_eval hf]
  exact add_nonneg (sum_nonneg fun c _ => add_nonneg (mul_nonneg (by linarith [tau_lower])
    (m.exposed.nonneg c hf)) (m.bonus_nonneg h c hf))
      (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)

def M (h : m.Laws) := positive P.signed (P.positive_charge h)

instance finite_M (h : m.Laws) : IsFiniteMeasure (P.M h) := positive_finite

theorem eval (h : m.Laws) (hf : MeasurableSet F) : (P.M h).real F = P.signed F :=
  positive_eval hf

theorem radius (h : m.Laws) : ∀ᵐ x ∂P.M h, dist x P.bQ ≤ 2 := by
  let B := closedBall P.bQ 2
  have hb : MeasurableSet B := measurableSet_closedBall
  have hg : Bᶜ ∩ P.gap = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hx.1 (P.short hx.2.1)
  have hz : (P.M h).real Bᶜ = 0 := by
    rw [P.eval h hb.compl,P.cut_eval hb.compl,hg,measureReal_empty,mul_zero,add_zero]
    apply sum_eq_zero
    intro c hc
    have hd : Bᶜ ∩ m.exposed.body c = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 (P.patches _ hc hx.2)
    have hm : m.mark c ∉ Bᶜ := fun ht => ht (P.marks c hc)
    simp [Pieces.part,part_apply hb.compl,hd,Mesh.bonus,atom_eval _ hb.compl,hm]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz

theorem volume_cut (hf : MeasurableSet F) :
    ∑ c ∈ P.cells, m.bulk.part c F = volume.real (F ∩ (P.Q ∩ covered Y)) := by
  have he : (⋃ c ∈ P.cells, F ∩ m.bulk.body c) =ᵐ[volume] F ∩ (P.Q ∩ covered Y) := by
    simp only [← Set.inter_iUnion]
    exact ae_eq_set_inter (by rfl) P.tile
  rw [← measureReal_congr he,measureReal_biUnion_finset₀ _ _
    (fun c _ => ne_top_of_le_ne_top (m.bulk.finite c) (measure_mono Set.inter_subset_right))]
  · exact sum_congr rfl fun _ _ => part_apply hf
  · exact fun _ _ _ _ h => (m.bulk.disjoint h).mono Set.inter_subset_right Set.inter_subset_right
  exact fun c _ => (hf.inter (m.bulk.measurable c)).nullMeasurableSet

theorem raw_sum (hf : MeasurableSet F) :
    (∑ c ∈ P.cells, m.nuCell c F) =
      (∑ v ∈ Y, P.alpha v * atom v F) - rho*volume.real (F ∩ P.Q) + P.signed F := by
  have hv : volume.real (F ∩ (P.Q ∩ covered Y)) + volume.real (F ∩ P.gap) =
      volume.real (F ∩ P.Q) := by
    rw [← Set.inter_assoc,show F ∩ P.gap = (F ∩ P.Q) \ covered Y by ext; simp [gap,and_assoc]]
    exact measureReal_inter_add_sdiff (covered_compact Y).measurableSet
      (measure_ne_top_of_subset Set.inter_subset_right P.finite)
  have hp : (∑ c ∈ P.cells, m.P c F) = (∑ v ∈ Y, P.alpha v * atom v F) -
      rho*volume.real (F ∩ (P.Q ∩ covered Y)) := by
    simp only [Mesh.P_eval,sum_sub_distrib,← mul_sum,alpha,sum_mul]
    rw [sum_comm,P.volume_cut hf]
  rw [signed,add_apply,sums,smul_apply,smul_eq_mul,part_apply hf]
  simp only [sub_apply,sum_sub_distrib]
  linarith only [hp,congrArg (rho * ·) hv]

theorem total (h : m.Laws) : (P.M h).real Set.univ = P.mass := by
  have he := P.raw_sum MeasurableSet.univ
  simp only [Mesh.cell_zero,sum_const_zero,atom_total,mul_one,Set.univ_inter] at he
  rw [P.eval h MeasurableSet.univ,mass]
  linarith

theorem mass_nonnegative (h : m.Laws) : 0 ≤ P.mass := by
  rw [← P.total h]; exact measureReal_nonneg

end Piece

end Liu.Fold.Chamber

/-! ## ChamberSystem — Nonnegative losses for a finite family of chambers with the kissing deficit retained -/
namespace Liu.Fold.Chamber
open Oler Oler.Local MeasureTheory Metric Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {F : Set Space}

structure System (m : Mesh Y n) {ι : Type} (I : Finset ι) where
  part : ι → Piece m
  separate : (I : Set ι).PairwiseDisjoint (fun i => (part i).cells)
  empty_space : (I : Set ι).Pairwise
    (Function.onFun (AEDisjoint volume) fun i => (part i).gap)

variable {ι : Type} {I : Finset ι}
namespace System
variable (D : System m I) (h : m.Laws)

def moved (h : m.Laws) := ∑ i ∈ I, (D.part i).M h

instance moved_finite (h : m.Laws) : IsFiniteMeasure (D.moved h) :=
  Reflected.finite_sum I (fun i => (D.part i).M h)

def cells := I.biUnion fun i => (D.part i).cells

theorem gaps (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    ∑ i ∈ I, volume.real (F ∩ (D.part i).gap) ≤ volume.real (F \ covered Y) := by
  rw [← measureReal_biUnion_finset₀ _ _ (fun _ _ => measure_ne_top_of_subset
    Set.inter_subset_left hb)]
  · apply measureReal_mono _ (measure_ne_top_of_subset Set.sdiff_subset hb)
    intro x hx
    obtain ⟨i,_,hF,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨hF,hx.2⟩
  · exact fun _ hi _ hj hn => (D.empty_space hi hj hn).mono
      Set.inter_subset_right Set.inter_subset_right
  exact fun i _ => (hf.inter (D.part i).gap_meas).nullMeasurableSet

theorem moved_bound (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    contactLoss Y F + (D.moved h).real F ≤ (m.Delta h).real F := by
  let w := fun c => tau*m.exposed.part c F + m.bonus c F
  have hw (c) : 0 ≤ w c := add_nonneg
    (mul_nonneg (by linarith [tau_lower]) (m.exposed.nonneg c hf)) (m.bonus_nonneg h c hf)
  have hl : (∑ i ∈ I, ∑ c ∈ (D.part i).cells, w c) ≤ ∑ c, w c := by
    rw [← sum_biUnion D.separate]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hw c
  have he : 0 ≤ ∑ E ∈ m.edges, m.cluster E * atom (Mesh.edgeMark E) F :=
    sum_nonneg fun E hE => mul_nonneg (h.edges E hE) (atom_nonneg _ hf)
  have hs : (∑ c, w c) = tau*(surface Y).real F + ∑ c, m.bonus c F := by
    simp only [w,sum_add_distrib,← mul_sum,m.exposed.additivity hf,Set.inter_univ]
  have hq : (D.moved h).real F = (∑ i ∈ I, ∑ c ∈ (D.part i).cells, w c) +
      rho*∑ i ∈ I, volume.real (F ∩ (D.part i).gap) := by
    rw [moved,Reflected.eval_sum]
    simp only [Piece.eval _ _ hf,Piece.cut_eval _ hf,sum_add_distrib,mul_sum,w]
  rw [hq,m.Delta_eval h hf hb,m.inside_formula hf]
  linarith only [hl,he,hs,mul_le_mul_of_nonneg_left (D.gaps hf hb)
    (show 0 ≤ rho by linarith [rho_bounds.1])]

theorem moved_le : D.moved h ≤ m.Delta h := by
  apply Measure.le_iff.mpr
  intro F hf
  let U := ⋃ i ∈ I, closedBall (D.part i).bQ 2
  have hu : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet
    fun _ _ => measurableSet_closedBall
  have hn : volume U ≠ ⊤ := (measure_biUnion_lt_top I.finite_toSet
    (fun _ _ => measure_closedBall_lt_top)).ne
  have hz : D.moved h Uᶜ = 0 := by
    rw [moved,_root_.sum_apply]
    refine sum_eq_zero fun i hi => ?_
    have hs : closedBall (D.part i).bQ 2 ⊆ U := Set.subset_iUnion₂
      (s := fun i _ => closedBall (D.part i).bQ 2) i hi
    exact measure_mono_null (Set.compl_subset_compl.mpr hs) ((D.part i).radius h)
  have hb := measure_ne_top_of_subset (show F ∩ U ⊆ U from Set.inter_subset_right) hn
  have hc := D.moved_bound h (hf.inter hu) hb
  have hk := loss_nonneg h.kissing (hf.inter hu)
  rw [← measure_sdiff_null (s := F) hz,Set.sdiff_compl]
  refine le_trans ?_ (measure_mono (show F ∩ U ⊆ F from Set.inter_subset_left))
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (m.Delta_finite h hb)).mp
    ((le_add_of_nonneg_left hk).trans hc)

def rest (h : m.Laws) := m.Delta h - D.moved h
theorem decompose : m.Delta h = D.rest h + D.moved h :=
  (Measure.sub_add_cancel_of_le (D.moved_le h)).symm

theorem rest_finite (hb : volume F ≠ ⊤) : D.rest h F ≠ ⊤ :=
  ne_top_of_le_ne_top (m.Delta_finite h hb) ((show D.rest h ≤ m.Delta h from Measure.sub_le) F)

theorem rest_eval (hb : volume F ≠ ⊤) :
    (m.Delta h).real F = (D.rest h).real F + (D.moved h).real F := by
  conv_lhs => rw [D.decompose h]
  exact measureReal_add_apply (D.rest_finite h hb) (measure_ne_top _ _)

theorem retains (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    contactLoss Y F ≤ (D.rest h).real F := by
  have hh := D.moved_bound h hf hb
  rw [D.rest_eval h hb] at hh
  exact le_of_add_le_add_right hh

end System

end Liu.Fold.Chamber

/-! ## ChamberBalance — Local identity and radius-five allocation in Proposition 3.2 for whole cells -/
namespace Liu.Fold.Chamber
open Oler Oler.Local MeasureTheory Metric Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {F : Set Space}

namespace Piece
variable (P : Piece m)
def term : SM :=
  (∑ v ∈ Y, P.alpha v • atom v) - rho • boundedPart volume P.Q P.finite + P.mass • atom P.bQ

theorem term_eval (hf : MeasurableSet F) :
    P.term F = (∑ v ∈ Y, P.alpha v * atom v F) - rho*volume.real (F ∩ P.Q) +
      P.mass * atom P.bQ F := by
  rw [term,add_apply,sub_apply,sums,smul_apply,smul_apply,part_apply hf]
  simp only [smul_apply,smul_eq_mul]

theorem term_zero : P.term Set.univ = 0 := by
  simp only [P.term_eval MeasurableSet.univ,Set.univ_inter,atom_total,mul_one,mass]
  ring

instance finite_atom (h : m.Laws) : IsFiniteMeasure (Relocation.atom (P.M h) P.bQ) := by
  constructor
  simp [Relocation.atom,smul_apply]

theorem change (h : m.Laws) (hf : MeasurableSet F) :
    P.term F + (P.M h).real F =
      (∑ c ∈ P.cells, m.nuCell c F) + (Relocation.atom (P.M h) P.bQ).real F := by
  have he : (Relocation.atom (P.M h) P.bQ).real F = P.mass * atom P.bQ F := by
    rw [Relocation.atom,measureReal_ennreal_smul_apply,← P.total h,atom_eval _ hf,
      measureReal_def,Measure.dirac_apply' _ hf]
    split <;> rename_i he <;> simp [measureReal_def,he]
  rw [P.term_eval hf,P.raw_sum hf,P.eval h hf,he]
  ring
end Piece

variable {ι : Type} {I : Finset ι}
namespace System
variable (D : System m I) (h : m.Laws)

def collapsed (h : m.Laws) := ∑ i ∈ I, Relocation.atom ((D.part i).M h) (D.part i).bQ
def adjusted (h : m.Laws) := D.rest h + D.collapsed h

instance collapsed_finite (h : m.Laws) : IsFiniteMeasure (D.collapsed h) :=
  Reflected.finite_sum I (fun i => Relocation.atom ((D.part i).M h) (D.part i).bQ)

theorem adjusted_eval (hb : volume F ≠ ⊤) :
    (D.adjusted h).real F = (D.rest h).real F + (D.collapsed h).real F :=
  measureReal_add_apply (D.rest_finite h hb) (measure_ne_top _ _)

theorem keeps_contact (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (∑ p ∈ Y, b*kappa Y p * atom p F) ≤ (D.adjusted h).real F := by
  rw [← loss_eval,D.adjusted_eval h hb]
  exact (D.retains h hf hb).trans (le_add_of_nonneg_right measureReal_nonneg)

theorem change_sum (hf : MeasurableSet F) :
    (∑ i ∈ I, (D.part i).term F) + (D.moved h).real F =
      (∑ c ∈ D.cells, m.nuCell c F) + (D.collapsed h).real F := by
  rw [moved,collapsed,Reflected.eval_sum,Reflected.eval_sum,cells,sum_biUnion D.separate,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (D.part i).change h hf

/-- Equation (3.3) for measurable cuts of finite volume, preserving unselected cells and critical clusters. -/
theorem balance (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    Oler.Local.count Y F - rho*volume.real F + (D.adjusted h).real F =
      (∑ i ∈ I, (D.part i).term F) + (∑ c ∈ univ \ D.cells, m.nuCell c F) +
        ∑ E ∈ m.edges, m.nuEdge E F := by
  have he := m.balance h hf hb
  rw [D.rest_eval h hb,← sum_sdiff (s₁ := D.cells) (subset_univ _)] at he
  rw [D.adjusted_eval h hb]
  linarith only [he,D.change_sum h hf]

open Oler.Edge Reflected
theorem simultaneous (a : HalfPacking) (hw : WeightedKissing) {m : Mesh a.Y n}
    (D : System m I) (h : m.Laws) :
    ∃ f : Point → Measure Space, (∑ p ∈ a.S, f p) ≤ D.adjusted h ∧
      ∀ p ∈ a.S, IsFiniteMeasure (f p) ∧ (f p).real Set.univ = (ξ a p).real Set.univ ∧
        charge p.1 ≤ (f p).real Set.univ ∧ ∀ᵐ y ∂f p, dist (loc p) y ≤ 5 :=
  relocated_all a hw m h I (fun i => (D.part i).M h) (fun i => (D.part i).bQ) (D.rest h)
    (D.decompose h) (fun i _ => (D.part i).radius h)

end System

end Liu.Fold.Chamber

/-! ## ModelChamber — Power diagram labels, critical edges and barycentric radii near regular tetrahedra and octahedra -/
namespace Liu.Fold.Chamber
open Oler Oler.Local MeasureTheory Metric Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {F : Set Space}

open Power Real
variable {V : Finset Space} {p q : Space}

/-- Shared metric conditions on tetrahedral and octahedral models in common coordinates. -/
structure Model (V : Finset Space) where
  size : V.card = 4 ∨ V.card = 6
  partner : Space → Space
  close : ∀ v ∈ V, dist v (partner v) ≤ 0.001
  lengths : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
    dist (partner v) (partner w) = 1 ∨ dist (partner v) (partner w) = √2

namespace Model
variable (D : Model V)
include D

theorem ranges (hp : p ∈ V) (hq : q ∈ V) (h : p ≠ q) :
    ‖p-q‖ ≤ 1.002 ∨ 1.412 ≤ ‖p-q‖ ∧ ‖p-q‖ ≤ 1.417 := by
  rw [← dist_eq_norm]
  have hx := D.close _ hp
  have hy := D.close _ hq
  have hu := dist_triangle4 p (D.partner p) (D.partner q) q
  have hl := dist_triangle4 (D.partner p) p q (D.partner q)
  rw [dist_comm (D.partner q) q] at hu
  rw [dist_comm (D.partner p) p] at hl
  rcases D.lengths p hp q hq h with he|he
  · left; linarith
  have hr : 1.414 ≤ √(2:ℝ) ∧ √(2:ℝ) ≤ 1.415 := by
    constructor
    · rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [sqrt_le_iff]; norm_num
  right; constructor <;> linarith

theorem no_critical (S : Finset Space) (hs : S ⊆ V) : ¬ (Power.critical S).Nonempty := by
  rintro ⟨E,hE⟩
  obtain ⟨he,h₂,hc⟩ := mem_critical.mp hE
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h₂
  rw [length_pair hxy,Bump.critical,Bump.hi] at hc
  rcases D.ranges (hs (he (mem_insert_self ..))) (hs (he (by simp))) hxy with h|h <;>
    linarith [Marchal.bounds.1]

theorem center (hp : p ∈ V) : dist p (avg V) ≤ 1.19 := by
  have hn := card_pos.mpr (show V.Nonempty from ⟨_,hp⟩)
  have hn' : (0:ℝ) < V.card := by positivity
  have he : p - avg V = (V.card:ℝ)⁻¹ • ∑ q ∈ V.erase p, (p-q) := by
    have hs : (∑ q ∈ V.erase p, (p-q)) = ∑ q ∈ V, (p-q) := by
      simpa using sum_erase_add V (fun q => p-q) hp
    rw [hs,sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hn'.ne',avg]
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hn'.le)).trans
  rw [inv_mul_le_iff₀ hn']
  calc
    _ ≤ ∑ _ ∈ V.erase p, (1.417:ℝ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      rcases D.ranges hp hq hne.symm with h|h <;> linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hp,Nat.cast_sub hn]
      rcases D.size with h|h <;> rw [h] <;> norm_num

theorem near (hp : p ∈ V) (hq : dist q p ≤ R) : q ∈ closedBall (avg V) 2 := by
  apply mem_closedBall.mpr
  linarith [dist_triangle q p (avg V),D.center hp,Liu.Link.Flux.rRange.2]

def whole (hy : UnitSet Y) (D : Model V) (C : Finset (Fin (keys Y).card))
    (labels : ∀ i ∈ C, (idx Y i).1 ⊆ V)
    (tile : (⋃ i ∈ C, (mesh Y hy).bulk.body i) =ᵐ[volume]
      (convexHull ℝ (V : Set Space)) ∩ covered Y) : Piece (mesh Y hy) where
  cells := C
  Q := convexHull ℝ (V : Set Space)
  bQ := avg V
  measurable := (V.finite_toSet.isClosed_convexHull ℝ).measurableSet
  short := convexHull_min (fun _ hp => mem_closedBall.mpr (by linarith [D.center hp]))
    (convex_closedBall ..)
  raw i hi := D.no_critical _ (labels i hi)
  tile := tile
  patches i hi := by
    rintro q ⟨p,hp,hq⟩
    have ht : p ∈ (idx Y i).1 := by rw [hp]; simp
    exact D.near (labels i hi ht) (mem_sphere.mp hq).le
  marks i hi := by
    obtain ⟨p,hp⟩ := (idx_valid hy i).data.2.1
    exact D.near (labels i hi hp) ((dist_comm ..).trans_le ((idx_valid hy i).near hp))

end Model

end Liu.Fold.Chamber

/-! ## ChamberAngles — Eliminating diagonals from (3.2) with power diagram sector and dihedral angles -/
namespace Liu.Fold.Chamber
open Oler Oler.Local MeasureTheory Metric Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {F : Set Space}

open Power Real
variable {V : Finset Space} {p q : Space}

namespace Model
variable (D : Model V) (hy : UnitSet Y) (C : Finset (Fin (keys Y).card))

def edges (D : Model V) (p : Space) :=
  (V.erase p).filter fun q => dist (D.partner p) (D.partner q) = 1

theorem diagonal (hp : p ∈ V) (hq : q ∈ V) (hn : p ≠ q) (he : q ∉ D.edges p) :
    value p q = 0 := by
  have hd : dist (D.partner p) (D.partner q) = √2 :=
    (D.lengths _ hp _ hq hn).resolve_left
      fun h => he (mem_filter.mpr ⟨mem_erase.mpr ⟨hn.symm,hq⟩,h⟩)
  have ht := dist_triangle4 (D.partner p) p q (D.partner q)
  rw [hd,dist_comm (D.partner p) p,dist_eq_norm p q] at ht
  have hr : 1.414 ≤ √(2:ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  unfold value kiss
  exact max_eq_left (by linarith [D.close p hp,D.close q hq])

def coefficient (D : Model V) (p : Space) (Ω : ℝ) (θ : Space → ℝ) :=
  (1+12*b)/(4*π) * Ω - b/(2*π) * ∑ q ∈ D.edges p, θ q * value p q

variable (labels : ∀ i ∈ C, (idx Y i).1 ⊆ V)
    (tile : (⋃ i ∈ C, (mesh Y hy).bulk.body i) =ᵐ[volume]
      (convexHull ℝ (V : Set Space)) ∩ covered Y)

theorem off_vertices (hp : p ∉ V) : (D.whole hy C labels tile).alpha p = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hn : p ∉ (idx Y i).1 := fun h => hp (labels i hi h)
  change (1+12*b)/(4*π) * omega Y (idx Y i) p -
    b/(2*π)*(∑ q ∈ Y.erase p, theta Y (idx Y i) p q * value p q) = 0
  simp [omega_zero Y hn,theta_zero Y hn]

theorem alpha_eq (hV : V ⊆ Y) (hp : p ∈ V) :
    (D.whole hy C labels tile).alpha p =
      D.coefficient p (∑ i ∈ C, omega Y (idx Y i) p)
        (fun q => ∑ i ∈ C, theta Y (idx Y i) p q) := by
  let θ := fun i : Fin (keys Y).card => fun q => theta Y (idx Y i) p q
  have he (i) (hi : i ∈ C) :
      ∑ q ∈ Y.erase p, θ i q * value p q = ∑ q ∈ D.edges p, θ i q * value p q := by
    symm
    refine sum_subset ((filter_subset ..).trans (erase_subset_erase p hV)) ?_
    intro q hq he
    by_cases hv : q ∈ V
    · rw [D.diagonal hp hv (mem_erase.mp hq).1.symm he,mul_zero]
    have hq' : q ∉ (idx Y i).1 := fun h => hv (labels i hi h)
    unfold θ
    rw [theta_symm,theta_zero Y hq',zero_mul]
  change (∑ i ∈ C, ((1+12*b)/(4*π) * omega Y (idx Y i) p -
    b/(2*π)*(∑ q ∈ Y.erase p, θ i q * value p q))) = _
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_congr rfl he,coefficient]
  simp only [θ,sum_mul]
  rw [sum_comm (s := D.edges p) (t := C)]

theorem mass_eq (hV : V ⊆ Y) :
    (D.whole hy C labels tile).mass =
      rho*volume.real (convexHull ℝ (V : Set Space)) -
        ∑ p ∈ V, D.coefficient p (∑ i ∈ C, omega Y (idx Y i) p)
          (fun q => ∑ i ∈ C, theta Y (idx Y i) p q) := by
  rw [Piece.mass,← sum_subset hV (fun p _ hp => D.off_vertices hy C labels tile hp)]
  exact congrArg (_ - ·) (sum_congr rfl fun _ hp => D.alpha_eq hy C labels tile hV hp)

include labels tile in
theorem mass_nn (hV : V ⊆ Y) (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) :
    0 ≤ rho*volume.real (convexHull ℝ (V : Set Space)) -
      ∑ p ∈ V, D.coefficient p (∑ i ∈ C, omega Y (idx Y i) p)
        (fun q => ∑ i ∈ C, theta Y (idx Y i) p q) := by
  rw [← D.mass_eq hy C labels tile hV]
  exact Piece.mass_nonnegative _ (Link.mesh_laws hw hs hy)

end Model

end Liu.Fold.Chamber
