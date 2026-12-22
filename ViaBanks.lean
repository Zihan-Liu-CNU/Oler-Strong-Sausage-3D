module

public import ViaKepler
public import Kepler.Text.Packing.PA21.GrkCell3
public import Kepler.Nli.Certs.TskCell3.TskGxsa
public import Kepler.Nli.Certs.TskCell3.TskRibSharp
public import Kepler.Nli.Certs.RestCompact.CloseW1A

/-! # Reducing the nonlinear inputs using two GRK and four TSK estimates -/
@[expose] public section
set_option autoImplicit false
namespace Liu.Link
open Oler Kepler Kepler.Text Kepler.Text.Fan Kepler.Assembly

theorem grk_verified : grk_bank :=
  ⟨bank_GRKIBMPAV2_proof,bank_GRKIBMPBV2_proof⟩

def RemainingTsk := bank_TSKAJXYIYOUOBFsharpv2 ∧ bank_TSKAJXYTADIAMB ∧
  bank_TSKAJXYWKGUESBsym ∧ bank_TSKAJXYXLLIPLS ∧ bank_TSKAJXYdx4 ∧ bank_TSKAJXYeulerA

theorem complete_tsk (h : RemainingTsk) : tsk_bank := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨Kepler.Nli.TskCell3.nliTskGXSA,a,Kepler.Nli.RestCompact.CloseW1A.nliTskIYOUOBFsym,
    Kepler.Nli.TskCell3.nliTskRIBCYXUsharp,Kepler.Nli.RestCompact.CloseW1A.nliTskRIBCYXUsym,
    b,c,d,e,f⟩

theorem via_banks
    (tc : StaticTameClassification Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (lp : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hn : LpIneqs) (hm : lp_main_estimate)
    (hcell : cell3_bank) (ht : RemainingTsk) (hrest : pack_nonlinear_rest)
    (hox : ox3q1hP25) : Results :=
  via_s7 tc lp hn hm ⟨hcell,complete_tsk ht,grk_verified,hrest⟩ hox

end Liu.Link
