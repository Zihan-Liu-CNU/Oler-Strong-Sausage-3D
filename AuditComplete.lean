module
import Complete
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

#print Liu.Link.TheoremA
#print Liu.Link.TheoremB
#check Liu.Paper.linear_oler
#check Liu.Paper.strong_sausage
#check Liu.Link.both
#print axioms Liu.Link.both
#print axioms Liu.Paper.linear_oler
#print axioms Liu.Link.theoremA
#check Oler.theorem11_max
#check Liu.Link.established.laws
#check Liu.Link.established.balls
#check Liu.Link.established.large
#check Liu.Link.established.polytope
#check Liu.Link.established.linear
#check Liu.Link.established.flat
#check Liu.Link.established.angular
#check Liu.Link.established.sausage
#print axioms Oler.weighted_kissing
#print axioms Oler.saturated_scores
#print axioms Liu.Link.established
#check Liu.Link.established.boundary
#check Liu.Link.established.rim
#check Liu.Link.established.seams
#print axioms Liu.Link.Results.seams
#check Liu.Link.established.single_level
#check Liu.Link.established.variation
#check Liu.Link.established.bending
#check Liu.Link.theoremB
#print axioms Liu.Link.theoremB
#print axioms Liu.Paper.strong_sausage
#check Liu.Paper.finite_local_balance
#print axioms Liu.Paper.finite_local_balance
#check Liu.Paper.atlas
#print axioms Liu.Paper.atlas
#check Liu.Paper.rim_system
#print axioms Liu.Paper.rim_system

open Lean
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[
      ``Oler.weighted_kissing,
      ``Oler.saturated_scores,
      ``Liu.Link.theoremA,
      ``Liu.Link.theoremB,
      ``Liu.Link.both,
      ``Liu.Paper.linear_oler,
      ``Liu.Paper.strong_sausage,
      ``Liu.Paper.finite_local_balance,
      ``Liu.Paper.atlas,
      ``Liu.Paper.rim_system,
      ``Liu.Link.established,
      ``Liu.Link.Results.seams] do
    let deps ← collectAxioms n
    let extra := deps.filter (fun a => !permitted.contains a)
    unless extra.isEmpty do
      throwError "unexpected dependencies of {n}: {extra}"
    logInfo m!"{n}: {deps}"
