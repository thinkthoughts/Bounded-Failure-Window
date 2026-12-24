/-
RLT-KF-001D export helper. `#kf_carriers_d a b …` adds, for each theorem `a`, the definition `Carrier.a : Prop := <statement of a>`.
The carriers are exported before the theorems in every compared export. The exporter keeps one copy of terms that differ in binder
names only, with the names it met first, and RLT's statement digest covers binder names; without carriers the proofs exported
earlier rename binders of later statements. A carrier proves nothing and no theorem uses one.
-/
import Lean

open Lean Elab Command

elab "#kf_carriers_d " ids:ident+ : command => do
  for id in ids do
    let n := `RLT.KF001D ++ id.getId
    let some c := (← getEnv).find? n | throwError "unknown theorem {n}"
    liftCoreM <| addDecl <| .defnDecl
      { name := `RLT.KF001D.Carrier ++ id.getId, levelParams := c.levelParams, type := .sort .zero, value := c.type,
        hints := .abbrev, safety := .safe }
