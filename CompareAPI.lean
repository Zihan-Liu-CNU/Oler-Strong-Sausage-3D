import Lean.CoreM

/-!
Compare the public signatures of the local modules and entry points.

Build Packing, Complete and WithOler in both projects first. Run lake env lean --run
CompareAPI.lean ORIGINAL_DIRECTORY from this directory. Use only trusted build products from the
same Lean version.
-/
open Lean System

private abbrev Index := Std.HashMap Name ConstantInfo

private def readAPI (root : FilePath) : IO (Index × Index) := do
  let dir := root / ".lake" / "build" / "lib" / "lean"
  let mut files := #[dir / "Complete.olean", dir / "WithOler.olean", dir / "Packing.olean"]
  for file in ← (root / "Packing").readDir do
    if file.path.extension == some "lean" then
      files := files.push (dir / "Packing" / (file.path.withExtension "olean").fileName.get!)
  let mut index : Index := {}
  let mut aux : Index := {}
  for f in files do
    let mut layers := #[f]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName f
      if ← part.pathExists then layers := layers.push part
    let parts ← readModuleDataParts layers
    let some (pub, _) := parts[0]? | throw (IO.userError s!"cannot load {f}")
    let some (allInfo, _) := parts.back? | throw (IO.userError s!"cannot load {f}")
    let names := Std.HashSet.ofArray pub.constNames
    for c in allInfo.constants do
      if let .str _ tag := c.name then
        if tag.startsWith "_proof_" || tag.startsWith "_abel_" then aux := aux.insert c.name c
      if c.name.isInternal || !names.contains c.name then continue
      if let some old := index[c.name]? then
        unless old.type == c.type do throw (IO.userError s!"duplicate {c.name}")
      index := index.insert c.name c
  IO.println s!"{files.size} modules, {index.size} public names"
  return (index, aux)

/-- Expand file-local auxiliary proofs using their actual proof terms. -/
private partial def expandAux (aux : Index) (e : Expr) : Expr :=
  e.replace fun t => do
    let .const n us := t | none
    let c ← aux[n]?
    guard c.isTheorem
    some (expandAux aux (c.instantiateValueLevelParams! us true))

/-- Allow bound variable renaming and check all implicit and instance binder annotations separately. -/
private partial def binderInfoEq (a b : Expr) : Bool :=
  match a, b with
  | .lam _ t e bi, .lam _ u f bj
  | .forallE _ t e bi, .forallE _ u f bj =>
    bi == bj && binderInfoEq t u && binderInfoEq e f
  | .letE _ t v e _, .letE _ u w f _ =>
    binderInfoEq t u && binderInfoEq v w && binderInfoEq e f
  | .app t e, .app u f => binderInfoEq t u && binderInfoEq e f
  | .mdata _ t, .mdata _ u
  | .proj _ _ t, .proj _ _ u => binderInfoEq t u
  | _, _ => true

private def sameExpr (a b : Expr) : Bool :=
  Expr.equal a b || (Expr.eqv a b && binderInfoEq a b)


private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def main (args : List String) : IO Unit := do
  let [original] := args | throw (IO.userError "expected the original project directory")
  let (before, oldAux) ← readAPI original
  let (localAfter, newAux) ← readAPI "."
  let mut after := localAfter
  -- An equation lemma can arrive via an upstream import. Look there only if the local index lacks it.
  if before.toList.any (fun (n, _) => !localAfter.contains n) then
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Packing}] {}
    for (n, _) in before do
      if !localAfter.contains n then
        if let some d := env.find? n then
          IO.println s!"via imports: {n}"
          after := after.insert n d
  let mut auxCount := 0
  let mut bad := 0
  let mut thms := 0
  let mut defs := 0
  for (n, c) in before do
    if c.isTheorem then thms := thms + 1
    let some d := after[n]? | do
      IO.eprintln s!"missing {n}"
      bad := bad + 1
      continue
    if let some b := c.value? then
      defs := defs + 1
      let some a := d.value? | throw (IO.userError s!"missing definition body {n}")
      unless sameExpr a b || sameExpr (expandAux oldAux b) (expandAux newAux a) do
        IO.eprintln s!"changed definition body {n}"
        bad := bad + 1
    let mut typesMatch := sameExpr c.type d.type
    if !typesMatch then
      auxCount := auxCount + 1
      typesMatch := sameExpr (expandAux oldAux c.type) (expandAux newAux d.type)
    unless kind c == kind d && c.levelParams == d.levelParams &&
        c.isUnsafe == d.isUnsafe && c.isPartial == d.isPartial && typesMatch do
      IO.eprintln s!"changed {n}"
      bad := bad + 1
  for (n, _) in after do
    unless before.contains n do
      IO.println s!"additional declaration: {n}"
  for n in [`Liu.Link.TheoremA, `Liu.Link.TheoremB, `Liu.Link.theoremA,
      `Liu.Link.theoremB, `Liu.Link.both, `Liu.Paper.linear_oler, `Liu.Paper.strong_sausage] do
    let some b := before[n]?.bind (·.value? true) | throw (IO.userError s!"missing original {n}")
    let some a := after[n]?.bind (·.value? true) | throw (IO.userError s!"missing current {n}")
    unless sameExpr a b do throw (IO.userError s!"changed value {n}")
    IO.println s!"matching value (alpha): {n}"
  IO.println s!"expanded internal proofs for {auxCount} signatures"
  unless bad == 0 do throw (IO.userError s!"{bad} differences")
  IO.println s!"OK: {defs} matching definition bodies"
  IO.println s!"OK: {before.size} matching signatures, including {thms} theorems"
