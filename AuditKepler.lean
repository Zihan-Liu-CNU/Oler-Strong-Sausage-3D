module

import ViaKepler
import Packing.TurnResult

#check Oler.KeplerLink.weighted_of_archive
#check Oler.KeplerLink.scores
#check Liu.Link.via_kepler
#print axioms Oler.KeplerLink.weighted_of_archive
#print axioms Oler.KeplerLink.scores
#print axioms Liu.Link.via_kepler

#check Liu.Link.via_s7
#print axioms Liu.Link.via_s7

/-  Explicit parameters from the Kepler archive without importing Full. -/
open Kepler Kepler.Text Kepler.Geom Kepler.Graphs Kepler.Text.Fan Kepler.Assembly

theorem Liu.Link.paperB_via_s7
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) : Liu.Link.TheoremB :=
  (Liu.Link.via_s7 tc lp hn hm hnl hox).paperB

#check Liu.Link.paperB_via_s7
#print axioms Liu.Link.paperB_via_s7
