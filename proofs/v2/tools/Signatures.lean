import Indefinite

/-!
# Dump of the public declarations of the `Indefinite` modules

Writes every public declaration of the modules `Indefinite.*` (its kind, module and type, and for
definitions a hash of the body) to the file named by the environment variable `SIGS_OUT`, sorted
by name. Comparing dumps taken before and after a revision identifies any changes to the
interface, including changes to definition bodies when the public declaration types agree.

-/

open Lean Elab Command

/-- Public, user-facing names (no private, internal or auxiliary declarations). -/
def sigInteresting (n : Name) : Bool :=
  !(isPrivateName n) && !n.isInternal &&
    match n with
    | .str _ s => !(s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
        s == "eq_def" || s.startsWith "_")
    | _ => false

/-- One line: newlines become spaces, runs of spaces become one space. -/
def sigOneLine (s : String) : String := Id.run do
  let mut out := ""
  let mut prevSpace := false
  for c in s.toList do
    let c := if c == '\n' then ' ' else c
    if c == ' ' then
      if !prevSpace then out := out.push ' '
      prevSpace := true
    else
      out := out.push c
      prevSpace := false
  return out

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let consts := env.constants.fold (fun acc n ci => acc.push (n, ci))
    (#[] : Array (Name × ConstantInfo))
  let mut out : Array String := #[]
  for (n, ci) in consts do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := mods[idx.toNat]!
      if (`Indefinite).isPrefixOf m && sigInteresting n then
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
          | .axiomInfo _ => "AXIOM" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
          | .recInfo _ => "rec" | .quotInfo _ => "quot"
        let ty ← liftTermElabM do
          return toString (← Meta.ppExpr ci.type)
        let body := match ci with
          | .defnInfo d => s!" | body-hash {d.value.hash}"
          | _ => ""
        out := out.push s!"{n} | {kind} | {m}{body}\n    : {sigOneLine ty}"
    | none => pure ()
  let some path ← (IO.getEnv "SIGS_OUT" : IO (Option String)) | throwError "SIGS_OUT not set"
  IO.FS.writeFile path ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
  logInfo m!"wrote {out.size} declarations to {path}"
