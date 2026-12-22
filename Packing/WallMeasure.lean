module

public import Packing.WallUncut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace Topology

/-! ## WallPayment — Exact componentwise decomposition of the one-site nuCell into signed terms of zero mass -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


variable {F : Set Space}
def oneTerm (Y : Finset Space) (p : Space) (U F : Set Space) :=
  rho*(volume.real (region Y {p} ∩ U)*atom p F - volume.real ((F ∩ region Y {p}) ∩ U)) +
    patchTerm Y p p U F

theorem one_zero (Y : Finset Space) (p : Space) (U : Set Space) :
    oneTerm Y p U Set.univ = 0 := by simp [oneTerm,atom_total,patch_zero]

theorem one_split (hy : UnitSet Y) (hp : p ∈ Y) (hf : MeasurableSet F) :
    cellPay Y ({p},none) F = ∑ U ∈ labels hy p, oneTerm Y p U F := by
  have hc : ¬ (critical {p}).Nonempty := by
    rintro ⟨E,hE⟩
    obtain ⟨h,h',_⟩ := mem_critical.mp hE
    have hh := card_le_card h
    simp [h'] at hh
  have hm : mark ({p},none) = p := by simp [mark,avg]
  have hb := bulk_split hy hp MeasurableSet.univ
  simp only [Set.univ_inter] at hb
  rw [cellPay,ite_eq_right hc,patch_sum hy hf (k := ({p},none)) rfl,hm]
  simp only [Power.mass,score,body,sum_singleton,oneTerm,sum_add_distrib,← mul_sum,
    sum_sub_distrib,← sum_mul]
  rw [bulk_split hy hp hf,hb]
  ring

theorem mesh_split (hy : UnitSet Y) (hp : p ∈ Y) (hf : MeasurableSet F)
    (i : Fin (keys Y).card) (hi : idx Y i = ({p},none)) :
    (mesh Y hy).nuCell i F = ∑ U ∈ labels hy p, oneTerm Y p U F := by
  rw [pay_cell hy i hf,hi,one_split hy hp hf]

theorem localized {U : Set Space} (hf : MeasurableSet F)
    (hs : Disjoint F (closedBall p R)) :
    oneTerm Y p U F = 0 := by
  have hn : p ∉ F := fun h => Set.disjoint_left.mp hs h (mem_closedBall_self Rpos.le)
  have he : F ∩ region Y {p} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,hh⟩
    have h : x ≠ p := fun h => hn (h ▸ hx)
    exact Set.disjoint_left.mp hs hx (ball_subset_closedBall (ray_forward hh h).1)
  have he' : F ∩ sphere p R = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h =>
      Set.disjoint_left.mp hs h.1 (sphere_subset_closedBall h.2)
  simp [oneTerm,patchTerm,he,he',atom_eval p hf,hn]

end Liu.Fold.Chamber

/-! ## WallMeasure — A finite family of signed local terms of radius R from a one-site cell -/
namespace Liu.Fold.Chamber
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter
variable {Y S T : Finset Space} {p q u v w x y z : Space} {d r : ℝ} {a b : Space → ℝ}


open Oler.Rays
variable {F U : Set Space}

theorem region_finite (Y : Finset Space) (p : Space) (U : Set Space) :
    volume (region Y {p} ∩ U) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ h => h.1.1) (covered_compact Y).measure_lt_top.ne

def coefficient (Y : Finset Space) (p : Space) (U : Set Space) :=
  (1+12*Oler.b)/(4*π) * (4*π*angular.real (directionsIn Y p U))

def subpatch (Y : Finset Space) (p : Space) (U : Set Space) : SM :=
  let := covered_finite Y
  coefficient Y p U • atom p -
    rho • boundedPart volume (region Y {p} ∩ U) (region_finite Y p U) +
    tau • boundedPart (surface Y) (sphere p R ∩ U) (measure_ne_top _ _)

theorem subpatch_eval (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p)
    (hf : MeasurableSet F) : subpatch Y p U F = oneTerm Y p U F := by
  let := covered_finite Y
  have h : coefficient Y p U = rho*volume.real (region Y {p} ∩ U) -
      tau*(surface Y).real (sphere p R ∩ U) := by
    unfold coefficient;linarith only [piece_score hy hp hu]
  simp only [subpatch,add_apply,sub_apply,smul_apply,smul_eq_mul,part_apply hf,h,oneTerm,
    patchTerm,Set.inter_assoc]
  ring

theorem subpatch_split (hy : UnitSet Y) (hp : p ∈ Y)
    (i : Fin (keys Y).card) (hi : idx Y i = ({p},none)) :
    (mesh Y hy).nuCell i = ∑ U ∈ labels hy p, subpatch Y p U := by
  apply VectorMeasure.ext
  intro F hF
  rw [mesh_split hy hp hF i hi,sums]
  exact sum_congr rfl fun _ hu => (subpatch_eval hy hp hu hF).symm

theorem subpatch_zero (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) :
    subpatch Y p U Set.univ = 0 := by
  rw [subpatch_eval hy hp hu MeasurableSet.univ,one_zero]

theorem subpatch_radius (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) :
    (∀ᵐ x ∂Raw.positive (subpatch Y p U), dist x p ≤ R) ∧
    (∀ᵐ x ∂Raw.negative (subpatch Y p U), dist x p ≤ R) := by
  let A := (closedBall p R)ᶜ
  have ha : MeasurableSet A := measurableSet_closedBall.compl
  have ho (F : Set Space) (hf : MeasurableSet F) : subpatch Y p U (F ∩ A) = 0 := by
    rw [subpatch_eval hy hp hu (hf.inter ha)]
    exact localized (hf.inter ha) (Set.disjoint_left.mpr fun _ h h' => h.2 h')
  obtain ⟨i,hi,_,_,h₁,h₂⟩ := (subpatch Y p U).toJordanDecomposition_spec
  constructor
  · rw [ae_iff]
    change Raw.positive (subpatch Y p U) A = 0
    rw [Raw.positive,h₁,SignedMeasure.toMeasureOfZeroLE_apply _ _ _ ha]
    simp [ho i hi]
  rw [ae_iff]
  change Raw.negative (subpatch Y p U) A = 0
  rw [Raw.negative,h₂,SignedMeasure.toMeasureOfLEZero_apply _ _ _ ha]
  simp [ho iᶜ hi.compl]

def radialMark (hy : UnitSet Y) (hp : p ∈ Y) (hu : U ∈ labels hy p) : LocalMark where
  plus := Raw.positive (subpatch Y p U)
  minus := Raw.negative (subpatch Y p U)
  fp := inferInstance
  fm := inferInstance
  zero := sub_eq_zero.mp ((Raw.diff _ MeasurableSet.univ).trans (subpatch_zero hy hp hu))
  q := p
  r := R
  nn := Rpos.le
  left := (subpatch_radius hy hp hu).1
  right := (subpatch_radius hy hp hu).2

theorem radial_identity (hy : UnitSet Y) (hp : p ∈ Y) (hf : MeasurableSet F)
    (i : Fin (keys Y).card) (hi : idx Y i = ({p},none)) :
    (mesh Y hy).nuCell i F = ∑ U ∈ (labels hy p).attach,
      ((radialMark hy hp U.2).plus.real F - (radialMark hy hp U.2).minus.real F) := by
  rw [subpatch_split hy hp i hi,sums,← sum_attach]
  exact sum_congr rfl fun U _ => (Raw.diff _ hf).symm

end Liu.Fold.Chamber
