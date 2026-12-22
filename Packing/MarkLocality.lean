module

public import Packing.LocalWindows

/-!
# Marked measures on the original power diagram

Jordan decomposition provides zero mass, support and variation bounds simultaneously for marks in a
ball of radius two.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Liu.Fold.Raw
open Oler Oler.Local MeasureTheory Real Metric Finset
open Power

variable {X Y : Finset Space} {Z : Set Space} {z : Space}

abbrev signed (hx : UnitSet X) (Z : Set Space) := (mesh X hx).marked Z

theorem transport (hx : UnitSet X) (hy : UnitSet Y) (f : Space ≃ᵢ Space)
    (h : ∀ p, dist p z ≤ 10 → (p ∈ Y ↔ p ∈ X.image f))
    (hz : Z ⊆ closedBall z 2) :
    signed hy Z = (signed hx (f ⁻¹' Z)).map f := by
  apply Mesh.by_marks
  intro u hu
  refine (marked_agree hy (Circular.unit_image hx f) ?_).trans (move X hx f u)
  intro p hp
  exact h p (by linarith [dist_triangle p u z,mem_closedBall.mp (hz hu)])

theorem agree (hx : UnitSet X) (hy : UnitSet Y)
    (h : ∀ p, dist p z ≤ 10 → (p ∈ Y ↔ p ∈ X)) (hz : Z ⊆ closedBall z 2) :
    signed hy Z = signed hx Z := by
  have he := transport hx hy (IsometryEquiv.refl Space)
    (z := z) (by change ∀ p, dist p z ≤ 10 → (p ∈ Y ↔ p ∈ X.image id); simpa using h) hz
  apply VectorMeasure.ext
  intro A ha
  rw [he,VectorMeasure.map_apply _ (IsometryEquiv.refl Space).continuous.measurable ha]
  rfl

def positive (ν : SM) := ν.toJordanDecomposition.posPart
def negative (ν : SM) := ν.toJordanDecomposition.negPart

instance (ν : SM) : IsFiniteMeasure (positive ν) := ν.toJordanDecomposition.posPart_finite
instance (ν : SM) : IsFiniteMeasure (negative ν) := ν.toJordanDecomposition.negPart_finite

theorem diff (ν : SM) {S : Set Space} (hm : MeasurableSet S) :
    (positive ν).real S - (negative ν).real S = ν S := by
  have h : (positive ν).toSignedMeasure - (negative ν).toSignedMeasure = ν :=
    ν.toSignedMeasure_toJordanDecomposition
  conv_rhs => rw [← h]
  rw [sub_apply,Measure.toSignedMeasure_apply_measurable hm,
    Measure.toSignedMeasure_apply_measurable hm]

def mark (hx : UnitSet X) (Z : Set Space) : Mark where
  plus := positive (signed hx Z)
  minus := negative (signed hx Z)
  fp := inferInstance
  fm := inferInstance
  zero := sub_eq_zero.mp ((diff _ MeasurableSet.univ).trans (Mesh.marked_zero ..))

variable (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus)
include hw hs

theorem variation (hx : UnitSet X) (hz : Z ⊆ closedBall z 2) :
    (mark hx Z).plus.real Set.univ + (mark hx Z).minus.real Set.univ ≤ 2*Mesh.markCap 32 := by
  have hh {F : Set Space} (hf : MeasurableSet F) :
      |signed hx Z F| ≤ Mesh.markCap 32 :=
    (Power.regular hx).marked_bound (by norm_num) hx (Link.certified hw hs hx) z
      (hz.trans (closedBall_subset_closedBall (by norm_num))) hf
  obtain ⟨i,hi,_,_,hp,hn⟩ := (signed hx Z).toJordanDecomposition_spec
  change (positive _).real _ + (negative _).real _ ≤ _
  rw [positive,negative,hp,hn,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ MeasurableSet.univ,Set.inter_univ,Set.inter_univ]
  linarith only [(abs_le.mp (hh hi)).2,(abs_le.mp (hh hi.compl)).1]

theorem support (hx : UnitSet X) (hz : Z ⊆ closedBall z 2) :
    (∀ᵐ p ∂(mark hx Z).plus, dist p z ≤ 10) ∧
    (∀ᵐ p ∂(mark hx Z).minus, dist p z ≤ 10) := by
  let A := (closedBall z 10)ᶜ
  have ha : MeasurableSet A := measurableSet_closedBall.compl
  have ho (U : Set Space) (hu : MeasurableSet U) : signed hx Z (U ∩ A) = 0 := by
    have he : Z ∩ Mesh.crossing 32 (U ∩ A) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro u ⟨h,⟨p,hp,_,hp'⟩,_⟩
      exact hp' (mem_closedBall.mpr (by
        linarith [dist_triangle p u z,mem_closedBall.mp (hz h),mem_closedBall.mp hp]))
    rw [signed,(Power.regular hx).cross (by norm_num) (Link.certified hw hs hx) _
      (hu.inter ha),he,Mesh.marked_off _ (by simp),zero_apply]
  obtain ⟨i,hi,_,_,hp,hn⟩ := (signed hx Z).toJordanDecomposition_spec
  constructor
  · rw [ae_iff]
    change (positive (signed hx Z)) A = 0
    rw [positive,hp,SignedMeasure.toMeasureOfZeroLE_apply _ _ _ ha]
    simp [ho i hi]
  · rw [ae_iff]
    change (negative (signed hx Z)) A = 0
    rw [negative,hn,SignedMeasure.toMeasureOfLEZero_apply _ _ _ ha]
    simp [ho iᶜ hi.compl]

def localTerm (hx : UnitSet X) (hz : Z ⊆ closedBall z 2) : LocalMark where
  toMark := mark hx Z
  q := z
  r := 10
  nn := by norm_num
  left := (support hw hs hx hz).1
  right := (support hw hs hx hz).2

theorem hat_bound (hx : UnitSet X) (hz : Z ⊆ closedBall z 2) {L : ℝ}
    (hl : 0 < L) (i : Grid) :
    |(mark hx Z).test L i| ≤ 2*Mesh.markCap 32*(√3*10/L) := by
  obtain ⟨ha,hb⟩ := support hw hs hx hz
  exact ((mark hx Z).small L hl z i 10 (by norm_num) ha hb).trans
    (mul_le_mul_of_nonneg_right (variation hw hs hx hz) (by positivity))

end Liu.Fold.Raw
