module
public import PairViaTsk
public import Kepler.Graphs.StaticPeel.StaticCapstoneBridge
public import Kepler.LP.StaticBridge.AllHlpS7Static
public import Kepler.Nli.Assembly.NliOx
public import Kepler.Text.Local.JejtvgbDirect

open Oler Kepler Kepler.Text Kepler.Text.Fan Kepler.Assembly

public theorem Liu.Link.pair_via_archive
    (hn : LpIneqs) (hrest : pack_nonlinear_rest) :
    Liu.Link.TheoremA ∧ Liu.Link.TheoremB :=
  Liu.Link.pair_via_tsk Kepler.Graphs.StaticPeel.static_tame_classification_s7
    (fun V hf ⟨hlp, hm, L, hL, iso⟩ =>
      Kepler.LP.StaticBridge.lpArchiveCertificatesTightS7Static hlp hm V hf L hL iso)
    hn Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved hrest nliOx3q1h

#check Liu.Link.pair_via_archive
#print axioms Liu.Link.pair_via_archive
#print axioms Kepler.Graphs.StaticPeel.static_tame_classification_s7
#print axioms Kepler.LP.StaticBridge.lpArchiveCertificatesTightS7Static
