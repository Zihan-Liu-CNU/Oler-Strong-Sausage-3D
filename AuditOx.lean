module
import PairViaTsk
import Kepler.Nli.Assembly.NliOx
import Kepler.Text.Local.JejtvgbDirect

open Oler Kepler Kepler.Text Kepler.Text.Fan Kepler.Assembly

theorem Liu.Link.pair_via_ox
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hrest : pack_nonlinear_rest) :
    Liu.Link.TheoremA ∧ Liu.Link.TheoremB :=
  Liu.Link.pair_via_tsk tc lp hn Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved
    hrest nliOx3q1h

#check Liu.Link.pair_via_ox
#print axioms Liu.Link.pair_via_ox
#print axioms Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved
#print axioms Kepler.Assembly.nliOx3q1h
