import Indefinite

/-!
Set `TYPES_OUT` to the output JSONL path. Include every public declaration
from each imported Indefinite module, including generated public names and
names declared outside the Indefinite namespace. Source ranges are optional.
The type is printed from the elaborated declaration. Hashes are recorded as
decimal strings to avoid precision loss in JSON readers.
-/

open Lean Elab Command

set_option maxHeartbeats 0
set_option pp.maxSteps 100000000
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.fullNames true

run_cmd do
  let some path ← (IO.getEnv "TYPES_OUT" : IO (Option String))
    | throwError "set TYPES_OUT to the destination JSONL path"
  let env ← getEnv
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  unless mods.size == data.size do
    throwError "mismatched module and declaration tables"
  let out ← IO.FS.Handle.mk path .write
  let mut rows := 0
  let mut theorems := 0
  for i in [:mods.size] do
    let modName := mods[i]!
    if (`Indefinite).isPrefixOf modName then
      for c in data[i]!.constants do
        let n := c.name
        if isPrivateName n || n.isInternal then continue
        let kind := match c with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .opaqueInfo _ => "opaque"
          | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "ctor"
          | .recInfo _ => "rec"
          | .quotInfo _ => "quot"
        let bodyHash : Option String := match c with
          | .defnInfo d => some (toString d.value.hash)
          | .opaqueInfo d => some (toString d.value.hash)
          | _ => none
        let loc ← findDeclarationRanges? n
        let ty ← liftTermElabM do
          return (← Meta.ppExpr c.type).pretty 104
        let recJson := Json.mkObj [
          ("module", toJson modName.toString), ("name", toJson n.toString),
          ("kind", toJson kind), ("type", toJson ty),
          ("typeHash", toJson (toString c.type.hash)), ("bodyHash", toJson bodyHash),
          ("line", toJson (loc.map fun d => d.range.pos.line)),
          ("end", toJson (loc.map fun d => d.range.endPos.line))]
        out.putStrLn recJson.compress
        rows := rows + 1
        if c matches .thmInfo _ then theorems := theorems + 1
  out.flush
  if rows == 0 || theorems == 0 then throwError "empty Indefinite type inventory"
  IO.println s!"PUBLIC_CONSTANTS {rows} THEOREMS {theorems} FILE {path}"
