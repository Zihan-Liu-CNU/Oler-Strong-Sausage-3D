module

public import ViaBanks
public import Kepler.Nli.Assembly.NliTskCell3

/-! # Combining the Cell3, TSK and GRK nonlinear proofs. -/
@[expose] public section
set_option autoImplicit false
namespace Liu.Link
open Oler Kepler Kepler.Text Kepler.Text.Fan Kepler.Assembly

theorem via_tsk
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hrest : pack_nonlinear_rest) (hox : ox3q1hP25) : Results :=
  via_s7 tc lp hn hm ⟨nliCell3Bank,nliTskBank,nliGrkBank,hrest⟩ hox

end Liu.Link
