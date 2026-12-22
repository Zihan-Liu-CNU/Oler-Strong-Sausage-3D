module

public import ViaTsk
public import Packing.LayerResult

/-! # Using the S7 goodList, Cell3, TSK and GRK results directly -/
@[expose] public section
set_option autoImplicit false
namespace Liu.Link
open Oler Kepler Kepler.Text Kepler.Text.Fan Kepler.Assembly

theorem pair_via_tsk
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hrest : pack_nonlinear_rest) (hox : ox3q1hP25) : TheoremA ∧ TheoremB :=
  prior_AB (Oler.KeplerLink.weighted_of_archive tc
      Kepler.Text.LP.DenseCore.goodListArchiveS7 lp hn hm)
    (Oler.KeplerLink.scores ⟨nliCell3Bank,nliTskBank,nliGrkBank,hrest⟩ hox)

end Liu.Link
