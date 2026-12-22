module

public import Packing.ShapeResponse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal

/-! ## BlockEval — Termwise testing of signed measures with nonnegative weights -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}


variable {φ w : Space → ℝ}

theorem scaled_eval (h : Bdd φ) (μ : SM) (hc : 0 ≤ C) :
    eval (C • μ) φ = C*eval μ φ := by
  let aux (P : Measure Space) [IsFiniteMeasure P] :
      IsFiniteMeasure (ENNReal.ofReal C • P) := by
    constructor
    rw [_root_.smul_apply,smul_eq_mul]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  let _ := aux (Raw.positive μ)
  let _ := aux (Raw.negative μ)
  rw [eval_eq h (ENNReal.ofReal C • Raw.positive μ) (ENNReal.ofReal C • Raw.negative μ) (by
    intro F hf
    rw [measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hc,
      smul_apply,smul_eq_mul,← mul_sub,Raw.diff μ hf]),
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal hc,eval,mul_sub]

theorem eval_many {ι : Type} (h : Bdd φ) (I : Finset ι) (μ : ι → SM) :
    eval (∑ i ∈ I, μ i) φ = ∑ i ∈ I, eval (μ i) φ := by
  have he : eval 0 φ = 0 := by simpa using (eval_sub h 0 0)
  have ha (A B : SM) : eval (A+B) φ = eval A φ + eval B φ := by
    have hh := eval_sub h (A+B) B
    rw [add_sub_cancel_right] at hh
    linarith
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty,he]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,ha,ih]

open Oler.Power
variable {I : Finset (Finset Space)}
structure Rooms (hy : UnitSet Y) (z : Space) (I : Finset (Finset Space)) : Prop where
  listed : I ⊆ modelRooms Y
  all : ∀ V ∈ modelRooms Y, dist (avg V) z ≤ 40 → V ∈ I
  rest : ∀ i, dist ((mesh Y hy).mark i) z ≤ 40 → residual hy (modelRooms Y) i = 0
  edges : ∀ E ∈ (mesh Y hy).edges, dist (Mesh.edgeMark E) z ≤ 40 → (mesh Y hy).nuEdge E = 0

theorem Rooms.picked {hy : UnitSet Y} (h : Rooms hy z I) (hp : dist p z ≤ 40) :
    selected hy {p} = ∑ V ∈ I, pick {p} (avg V) (geometric V) := by
  have h₁ : (∑ i, pick {p} ((mesh Y hy).mark i) (residual hy (modelRooms Y) i)) = 0 := by
    apply sum_eq_zero
    intro i _
    unfold pick
    split
    · rename_i hi
      exact h.rest i (by rwa [show (mesh Y hy).mark i = p from hi])
    rfl
  have h₂ : (∑ E ∈ (mesh Y hy).edges, pick {p} (Mesh.edgeMark E) ((mesh Y hy).nuEdge E)) = 0 := by
    apply sum_eq_zero
    intro E he
    unfold pick
    split
    · rename_i hi
      exact h.edges E he (by rwa [show Mesh.edgeMark E = p from hi])
    rfl
  rw [selected,h₁,h₂,add_zero,add_zero]
  symm
  apply sum_subset h.listed
  intro V hv hn
  exact ite_eq_right (fun he : avg V ∈ ({p} : Set Space) =>
    hn (h.all V hv (by rwa [show avg V = p from he])))

end Liu.Fold.Align

/-! ## BlockRooms — The selected measure as a weighted sum of relevant geometric chambers under local decomposition -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {φ w : Space → ℝ} {I : Finset (Finset Space)} {g : Space → Space}

theorem Rooms.weight {hy : UnitSet Y} (h : Rooms hy z I) (hp : Probe z w φ) :
    weighted hy w = ∑ V ∈ I, w (avg V) • geometric V := by
  have he (p : Space) : w p • selected hy {p} =
      ∑ V ∈ I, w p • pick {p} (avg V) (geometric V) := by
    by_cases hn : w p = 0
    · simp [hn]
    rw [h.picked (hp.near _ hn),smul_sum]
  rw [weighted,sum_congr rfl (fun p _ => he p),sum_comm]
  refine sum_congr rfl fun V hv => ?_
  have hm : avg V ∈ Split.sites Y :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (h.listed hv)))
  rw [sum_eq_single_of_mem (avg V) hm]
  · rw [pick,ite_eq_left (Set.mem_singleton _)]
  intro p _ hn
  rw [pick,ite_eq_right (show avg V ∉ ({p}:Set Space) from fun h => hn h.symm),smul_zero]

theorem Rooms.integral {hy : UnitSet Y} (h : Rooms hy z I) (hp : Probe z w φ) :
    eval (weighted hy w) φ = ∑ V ∈ I, w (avg V) * eval (geometric V) φ := by
  rw [h.weight hp,eval_many hp.test]
  exact sum_congr rfl fun V _ => scaled_eval hp.test _ (hp.value _).1

end Liu.Fold.Align

/-! ## BlockPlan — Stability of local tests from conditions on chambers and remainders -/
namespace Liu.Fold.Align
open Oler Oler.Local MeasureTheory Real Metric Finset Filter Module Oler.Edge Oler.Circular
open Chamber Chamber.Split Flat Flat.Charts
variable {Y X S : Finset Space} {U D K F : Set Space} {x y z p q a b n o : Space}
  {s t e r L A B C R : ℝ} {i j k : Grid} {f : Space ≃ᵢ Space} {d : Space → ℝ}

open Oler.Power
variable {φ w : Space → ℝ} {I : Finset (Finset Space)} {g : Space → Space}

def rateOf (V : Finset Space) (g : Space → Space) (r : ℝ) :=
  2*variation (geometric V) + responseRate V (V.image g) r

structure Plan (hx : UnitSet X) (hy : UnitSet Y) (z : Space) (e B : ℝ) where
  I : Finset (Finset Space)
  move : Space → Space
  inj : Function.Injective move
  source : Rooms hx z I
  target : Rooms hy z (I.image (fun V => V.image move))
  rad : ℝ
  length : ℝ
  fit : ∀ V ∈ I, V.Nonempty ∧ Track V move (10*e) rad length ∧
    ∃ c, closedBall c rad ⊆ hull V ∧ closedBall c rad ⊆ hull (V.image move)
  bound : (∑ V ∈ I, rateOf V move rad) * 10 ≤ B

theorem Plan.test {hx : UnitSet X} {hy : UnitSet Y} (h : Plan hx hy z e B) (he : 0 < e)
    (hp : Probe z w φ) :
    eval (weighted hx w) φ - eval (weighted hy w) φ ≤ B*e := by
  have hi : Function.Injective (fun V : Finset Space => V.image h.move) := by
    intro V T ht
    exact Finset.Subset.antisymm ((image_subset_image_iff h.inj).mp ht.subset)
      ((image_subset_image_iff h.inj).mp ht.symm.subset)
  rw [h.source.integral hp,h.target.integral hp,sum_image hi.injOn,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.bound he.le)
  rw [mul_assoc,sum_mul]
  apply sum_le_sum
  intro V hv
  obtain ⟨hn,hm,c,hc,hc'⟩ := h.fit V hv
  exact (le_abs_self _).trans (hm.tagged hn hc hc' hp)

def RoomLaw {N : ℕ} (x : Fin N → Space) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧
    ∀ (z : Space) (X Y : Finset Space) (hx : UnitSet X) (hy : UnitSet Y)
      (a : Fin N ≃ ↥X) (b : Fin N ≃ ↥Y),
      CloseTo x z a δ → CloseTo x z b δ →
      ∀ e : ℝ, 0 < e → e < δ → (∀ i, dist (a i).val (b i).val ≤ 10*e) →
      Nonempty (Plan hx hy z e B)

theorem room_local {N : ℕ} {x : Fin N → Space} (h : RoomLaw x) : LocalLaw x := by
  obtain ⟨δ,B,hδ,hb,H⟩ := h
  refine ⟨δ,B,hδ,hb,?_⟩
  intro z X Y hx hy a b ha hb' e he hd w φ hp
  let t := min e (δ/2)
  have ht : 0 < t := lt_min he (by positivity)
  have hu : t < δ := lt_of_le_of_lt (min_le_right ..) (by linarith)
  have hm (i) : dist (a i).val (b i).val ≤ 10*t := by
    have hh : dist (a i).val (b i).val ≤ 2*δ := by
      rw [← dist_sub_right _ _ z]
      linarith [ha i,hb' i,dist_triangle_right ((a i).val-z) ((b i).val-z) (x i)]
    unfold t
    rcases le_total e (δ/2) with h'|h'
    · rw [min_eq_left h'];exact hd i
    rw [min_eq_right h'];linarith
  obtain ⟨m⟩ := H _ _ _ hx hy a b ha hb' t ht hu hm
  exact (m.test ht hp).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hb)

def GeometricCriterion : Prop :=
  ∃ r : ℝ, 55 ≤ r ∧ ∀ N ≤ Mesh.siteCap (r+4), ∀ x : Fin N → Space,
    Exact r x → Covered r x → (Twelve r x ∨ Crowded r x) → RoomLaw x

theorem from_rooms {r₀ s₀ : ℝ} (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
    (hr : 0 < r₀) (hrs : r₀ < s₀) (h : GeometricCriterion) : Rim.Estimate r₀ s₀ := by
  obtain ⟨r,h₁,H⟩ := h
  exact linear hw hs hr hrs ⟨r,h₁,fun N hN x hx hc ht => room_local (H N hN x hx hc ht)⟩

end Liu.Fold.Align
