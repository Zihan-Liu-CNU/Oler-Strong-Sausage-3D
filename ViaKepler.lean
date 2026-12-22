module

public import Packing.Applications
public import Verified.Archive
public import Verified.Scores
public import Kepler.LP.StaticBridge.S7FilterFgraph

/-!
# Reduction to the Kepler formalization

This intermediate entry point exposes the classification, linear programming and nonlinear
estimates. Complete uses Full to supply the certificates.
-/
@[expose] public section
set_option autoImplicit false
namespace Liu.Link
open Oler Kepler Kepler.Text Kepler.Geom Kepler.Graphs Kepler.Text.Fan Kepler.Assembly

theorem via_kepler {a : List (fgraph ℕ)}
    (tc : StaticTameClassification a) (hg : AllGoodList a) (lp : LinearProgrammingResultsOn a)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) : Results :=
  from_prior (Oler.KeplerLink.weighted_of_archive tc hg lp hn hm)
    (Oler.KeplerLink.scores hnl hox)

/-- Reuse the goodList proof for every graph in the S7 archive. -/
theorem via_s7
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) : Results :=
  via_kepler tc Kepler.Text.LP.DenseCore.goodListArchiveS7 lp hn hm hnl hox

end Liu.Link
