import AxiologicalLogic

/-!
# Axiom audit

`lake env lean Audit.lean` goes through every declaration of the project (all modules
`AxiologicalLogic.*`), collects the axioms on which it depends, and fails if one of them is not among
the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`.  In particular it fails
if a proof uses `sorry` (axiom `sorryAx`) or compiled evaluation (`Lean.ofReduceBool`, `native_decide`), or
if the project declares an axiom of its own.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut others : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let mut own : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`AxiologicalLogic).isPrefixOf mod do continue
    match info with
    | .thmInfo _ => theorems := theorems + 1
    | .defnInfo _ => definitions := definitions + 1
    | .axiomInfo _ => own := own.push name
    | _ => others := others + 1
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do bad := bad.push (name, ax)
  logInfo m!"theorems: {theorems}, definitions: {definitions}, other declarations: {others}"
  unless own.isEmpty do throwError "axioms declared in the project: {own}"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"all declarations depend only on {allowed}"
