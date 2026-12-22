module
import PairViaTsk
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

#check Liu.Link.pair_via_tsk
#print axioms Liu.Link.pair_via_tsk
open Lean
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``Kepler.Assembly.nliCell3Bank, ``Kepler.Assembly.nliTskBank,
      ``Kepler.Assembly.nliGrkBank, ``Liu.Link.pair_via_tsk] do
    let deps ← collectAxioms n
    let extra := deps.filter (fun a => !permitted.contains a)
    unless extra.isEmpty do
      throwError "unexpected dependencies of {n}: {extra}"
    logInfo m!"{n}: {deps}"
