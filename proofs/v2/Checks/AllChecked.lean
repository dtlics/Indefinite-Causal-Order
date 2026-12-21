import Indefinite

/-!
Run against a fresh build of the umbrella module. The non-`module` import
loads private declarations too. Select by defining module, never by a
declaration's namespace, visibility, or source range.

Lean 4.30 computes transitive axiom sets with a shared cache when exporting
each module. `Lean.collectAxioms` looks up these imported entries directly
(Lean/Util/CollectAxioms.lean). Query it once per declaration and check all
three allowed names together. No traversal per candidate axiom is needed.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let dest ← IO.getEnv "AXIOMS_OUT"
  let sink ← dest.mapM (fun path => IO.FS.Handle.mk path .write)
  let mut names : NameSet := {}
  let mut thmNames : NameSet := {}
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  unless mods.size == data.size do
    throwError "mismatched module and declaration tables"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  let mut modules := 0
  let mut constants := 0
  let mut theorems := 0
  let mut violations := 0
  for i in [:mods.size] do
    let modName := mods[i]!
    if (`Indefinite).isPrefixOf modName then
      let decls := data[i]!.constants
      let mut thms := 0
      for c in decls do
        if c matches .thmInfo _ then thms := thms + 1
        let axs ← Lean.collectAxioms c.name
        names := names.insert c.name
        if c matches .thmInfo _ then thmNames := thmNames.insert c.name
        if let some out := sink then
          let entry := Json.mkObj [
            ("module", toJson modName.toString), ("name", toJson c.name.toString),
            ("theorem", toJson (c matches .thmInfo _)),
            ("private", toJson (isPrivateName c.name)), ("internal", toJson c.name.isInternal),
            ("axioms", toJson (axs.map (fun ax => ax.toString)))]
          out.putStrLn entry.compress
        for ax in axs do
          used := used.insert ax
        if (c matches .axiomInfo _) || axs.any (fun ax => !allowed.contains ax) then
          violations := violations + 1
          IO.println s!"VIOLATION {modName} {c.name} AXIOMS {axs}"
      modules := modules + 1
      constants := constants + decls.size
      theorems := theorems + thms
      IO.println s!"MODULE {modName} CONSTANTS {decls.size} THEOREMS {thms}"
  if let some out := sink then out.flush
  IO.println s!"DISTINCT_CONSTANTS {names.toList.length} DISTINCT_THEOREMS {thmNames.toList.length}"
  IO.println s!"AXIOMS {used.toList}"
  IO.println s!"ALL_MODULES {modules} CONSTANTS {constants} THEOREMS {theorems} VIOLATIONS {violations}"
  if modules == 0 || constants == 0 || theorems == 0 then
    throwError "empty Indefinite audit"
  if violations != 0 then
    throwError "unexpected axioms in {violations} declarations"
