/-
RLT-KF-001B axiom audit. `#kf_audit` visits every constant declared in a module `RltKf001.*` or in
the file that runs it, whatever its namespace. It refuses any declared axiom and any dependence on an
axiom outside the three standard ones (`sorryAx` included), and prints one line per stated theorem
(Lean's own equation lemmas are audited but not listed). An error makes the build fail.
-/
import RltKf001.NormalForm
import RltKf001.NegativeControls

open Lean Elab Command

/-- The axioms of Lean's standard classical logic. Nothing else is admissible. -/
def RLT.auditPermitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#kf_audit" : command => do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | none => true
    | some i => (`RltKf001).isPrefixOf env.header.moduleNames[i.toNat]!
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
      unless RLT.auditPermitted.contains a do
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

#kf_audit
