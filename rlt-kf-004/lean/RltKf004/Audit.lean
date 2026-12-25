/-
RLT-KF-004 axiom audit. `#kf_audit_h` visits every constant declared in a module `RltKf004.*` or in the
file that runs it. It refuses any declared axiom and any dependence on an axiom outside the three standard
ones (`sorryAx` included), and prints one line per stated theorem. Dependencies are followed through the
imported Mathlib, so it is audited too. An error makes the build fail.
-/
import RltKf004.Levy
import RltKf004.Bridge
import RltKf004.Carriers
import RltKf004.Controls

open Lean Elab Command

/-- The axioms of Lean's standard classical logic. Nothing else is admissible. -/
def RLT.auditPermittedH : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#kf_audit_h" : command => do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | none => true
    | some i => (`RltKf004).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (init := #[]) fun acc n _ => if ours n then acc.push n else acc
  let mut theorems := 0
  let mut bad := 0
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let some c := env.find? n | continue
    if c matches .axiomInfo _ then
      bad := bad + 1
      logError m!"AUDIT FAIL: {n} is a declared axiom"
    let axs := (← collectAxioms n).qsort (fun a b => a.toString < b.toString)
    for a in axs do
      unless RLT.auditPermittedH.contains a do
        bad := bad + 1
        logError m!"AUDIT FAIL: {n} depends on {a}"
    if c matches .thmInfo _ then
      unless n.isInternal || isReservedName env n do
        theorems := theorems + 1
        IO.println s!"THEOREM {n} AXIOMS {axs.toList}"
  if theorems == 0 then
    logError "AUDIT FAIL: no theorem found"
  else if bad == 0 then
    IO.println s!"AUDIT PASS: {names.size} constants, {theorems} theorems, permitted axioms only"

#kf_audit_h
