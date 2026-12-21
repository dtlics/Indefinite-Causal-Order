import Indefinite

/-!
# Axioms of every declaration of the package

For every constant declared in a module `Indefinite.*` (theorems, definitions, instances and the
auxiliary declarations Lean generates), `Lean.collectAxioms` lists the axioms it depends on.  The
union must be contained in `{propext, Classical.choice, Quot.sound}`, and no constant may use any
other axiom. The audit reports its result on the `AXIOM-AUDIT` line, followed by the name of
any declaration outside this bound.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let roots := env.constants.fold (fun acc n _ =>
      match env.getModuleIdxFor? n with
      | some idx => if (`Indefinite).isPrefixOf mods[idx.toNat]! then acc.push n else acc
      | none => acc) (#[] : Array Name)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut union : NameSet := {}
  let mut bad : Array String := #[]
  for n in roots do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      union := union.insert ax
    if axs.any (fun ax => !allowed.contains ax) then
      bad := bad.push s!"{n} uses {axs}"
  logInfo s!"AXIOM-AUDIT: {roots.size} constants of Indefinite.* modules; axioms in the union: {union.toList}; constants using other axioms: {bad.size}"
  for b in bad do
    logInfo s!"AXIOM-AUDIT BAD: {b}"
