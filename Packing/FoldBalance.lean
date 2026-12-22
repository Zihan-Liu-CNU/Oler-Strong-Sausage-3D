module

public import Packing.FoldMarks

/-! # Coarse window identity for reflected half-space configurations retaining shallow sites and actual nonnegative loss -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical RealInnerProductSpace Topology ENNReal
namespace Liu.Fold.Chamber.Split
open Oler Oler.Local Oler.Power MeasureTheory Real Metric Finset Filter Module
variable {Y S T V : Finset Space} {p q o x y z : Space} {r : ℝ} {k : Key}
  {Z U F : Set Space} {I : Finset (Finset Space)}
variable (hy : UnitSet Y) (hl : (mesh Y hy).Laws)


open Oler.Edge

variable {J : Finset Grid} {L : ℝ} (hc : (mesh Y hy).Certificate)

theorem folded_credit (Y : Finset Space) (L : ℝ) (i : Grid) :
    (∫ p, hat L p i ∂(credit Y).map fold) = ∑ p ∈ Y, hat L (fold p) i := by
  rw [credit,push_sum,integral_finsetSum_measure
    (fun p _ => test_integrable L i ((Measure.dirac p).map fold))]
  simp only [Measure.map_dirac,integral_dirac]

def foldedLoss (L : ℝ) (i : Grid) := ∫ p, hat L p i ∂(budget Y hy hl).map fold

theorem foldedLoss_nn (L : ℝ) (i : Grid) : 0 ≤ foldedLoss hy hl L i :=
  integral_nonneg fun _ => hat_nn ..

theorem folded_integral (hj : fineSet Y ⊆ J) (hL : 0 < L) (i : Grid) :
    Integrable (fun p => hat L p i) ((budget Y hy hl).map fold) ∧
    ∑ j ∈ J, (folded hy hc j).test L i =
      (∑ p ∈ Y, hat L (fold p) i) - 2*√2*inside upperHalf L i + foldedLoss hy hl L i := by
  have he := folded_measure hy hl hc hj
  let M := folded hy hc
  have h₁ := test_integrable L i (posSum J M)
  have h₂ := test_integrable L i (negSum J M)
  have h₃ := test_integrable L i ((credit Y).map fold)
  have hu := (Flat.hat_integrable hL i).restrict (s := upperHalf)
  have h₄ := (hu.add_measure hu).smul_measure (ENNReal.ofReal_ne_top (r := rho))
  have h₅ : Integrable (fun p => hat L p i) ((budget Y hy hl).map fold) := by
    apply (h₁.add_measure h₄).mono_measure
    rw [he]
    exact Measure.le_add_left le_rfl
  have hi := congrArg (fun μ : Measure Space => ∫ p, hat L p i ∂μ) he
  rw [integral_add_measure h₁ h₄,integral_add_measure (h₂.add_measure h₃) h₅,
    integral_add_measure h₂ h₃,integral_smul_measure,integral_add_measure hu hu,
    ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1]),smul_eq_mul,folded_credit] at hi
  refine ⟨h₅,?_⟩
  rw [← net_hat,inside,foldedLoss]
  unfold rho at hi
  linarith only [hi]

theorem reflected_balance (a : HalfPacking) (hw : WeightedKissing)
    (hs : SaturatedScores Marchal.hminus) (hj : fineSet a.Y ⊆ J) (hL : 0 < L) (i : Grid) :
    ∑ j ∈ J, (folded a.packingY (Link.certified hw hs a.packingY) j).test L i =
      2*(∑ p ∈ a.X, hat L p i) - (∑ p ∈ a.S, hat L (loc p) i) -
        2*√2*inside upperHalf L i + foldedLoss a.packingY (Link.mesh_laws hw hs a.packingY) L i := by
  rw [(folded_integral a.packingY (Link.mesh_laws hw hs a.packingY)
      (Link.certified hw hs a.packingY) hj hL i).2,reflect_count a (fun p => hat L p i)]

end Liu.Fold.Chamber.Split
