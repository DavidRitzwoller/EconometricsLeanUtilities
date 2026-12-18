import ELU
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Audit the transitive axioms of declarations originating in the ELU root or an
ELU submodule, including declarations placed in other namespaces.

This diagnostic uses legacy imports so theorem bodies remain available for
the audit. The scaffold is explicitly empty. Its first mathematical module
must add a reviewed declaration registry and replace the zero-declaration
guard with a complete nonempty inventory check. Audit coverage must not shrink.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let inProjectModule := (env.getModuleIdxFor? name).any fun idx =>
      (`ELU).isPrefixOf env.header.moduleNames[idx]!
    if inProjectModule || (`ELU).isPrefixOf (privateToUserName name) then
      declarations := declarations + 1
      if let .thmInfo _ := info then
        theorems := theorems + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "ELU declaration {name} depends on unapproved axiom {axiomName}"
  if declarations != 0 then
    throwError "Found {declarations} ELU declarations in the empty scaffold. Add a reviewed result registry and complete nonempty audit before admitting mathematics."
  logInfo m!"Scaffold audit passed with {declarations} ELU declarations and {theorems} kernel theorem declarations. No new mathematical result is claimed."
