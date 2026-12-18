import ELU
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Audit the exact registered authored declarations and the transitive axioms of
every declaration originating in the ELU root or an ELU submodule, including
generated declarations and declarations placed in other namespaces.

Legacy imports preserve theorem bodies for this audit. The registry supplies
names and defining modules. Source inventory and hashes are checked separately
by `scripts/check.py`, including the namespace-only extraction provenance.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let source ← liftIO <| IO.FS.readFile "registry/results.json"
  let registry ← liftIO <| IO.ofExcept (Json.parse source)
  let schema ← liftIO <| IO.ofExcept (registry.getObjValAs? Nat "schema_version")
  let stage ← liftIO <| IO.ofExcept (registry.getObjValAs? String "stage")
  unless schema == 2 && stage == "library" do
    throwError "The compiled audit requires registry schema 2 in the library stage"
  let records ← liftIO <| IO.ofExcept (registry.getObjValAs? (Array Json) "modules")
  let expectedTheorems ← liftIO <| IO.ofExcept (registry.getObjValAs? Nat "authored_theorem_count")
  let expectedDefinitions ← liftIO <| IO.ofExcept (registry.getObjValAs? Nat "definition_count")
  let mut registered : Array Name := #[]
  let mut registeredModules : Array Name := #[`ELU]
  let mut authoredTheorems := 0
  let mut authoredDefinitions := 0
  for record in records do
    let file ← liftIO <| IO.ofExcept (record.getObjValAs? String "lean_file")
    let moduleName := (file.replace ".lean" "" |>.replace "/" ".").toName
    if registeredModules.contains moduleName then
      throwError "Duplicate registered module {moduleName}"
    registeredModules := registeredModules.push moduleName
    for field in ["declarations", "definitions"] do
      let names ← liftIO <| IO.ofExcept (record.getObjValAs? (Array String) field)
      for nameString in names do
        let name := nameString.toName
        if registered.contains name then
          throwError "Duplicate registered declaration {name}"
        registered := registered.push name
        let some info := env.find? name
          | throwError "Registered declaration {name} does not exist in the compiled environment"
        let some index := env.getModuleIdxFor? name
          | throwError "Registered declaration {name} has no defining module"
        unless env.header.moduleNames[index]! == moduleName do
          throwError "Registered declaration {name} is not defined by {moduleName}"
        if field == "declarations" then
          unless (match info with | .thmInfo _ => true | _ => false) do
            throwError "Registered theorem {name} is not a kernel theorem declaration"
          authoredTheorems := authoredTheorems + 1
        else
          unless (match info with | .defnInfo _ | .inductInfo _ => true | _ => false) do
            throwError "Registered definition/structure {name} has the wrong declaration kind"
          authoredDefinitions := authoredDefinitions + 1
  unless authoredTheorems == expectedTheorems && authoredDefinitions == expectedDefinitions &&
      authoredTheorems > 0 && authoredDefinitions > 0 do
    throwError "Compiled authored declaration counts differ from the nonempty registry"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let definingModule := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx]!
    let inProjectModule := definingModule.any fun moduleName => (`ELU).isPrefixOf moduleName
    if inProjectModule || (`ELU).isPrefixOf (privateToUserName name) then
      unless definingModule.any registeredModules.contains do
        throwError "Project declaration {name} originates outside registered ELU modules"
      unless registered.any (fun root => root.isPrefixOf (privateToUserName name)) do
        throwError "Unregistered compiled ELU declaration {name} is outside all registered declaration families"
      declarations := declarations + 1
      if let .thmInfo _ := info then
        theorems := theorems + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "ELU declaration {name} depends on unapproved axiom {axiomName}"
  logInfo m!"Library audit passed with {authoredTheorems} registered authored theorems, {authoredDefinitions} definitions/structures, and transitive axiom checks for all {declarations} ELU-origin declarations ({theorems} kernel theorems, including generated declarations)."
