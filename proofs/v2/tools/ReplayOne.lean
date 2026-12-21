import LeanChecker
open Lean

/-- Use Lean's checker on precisely one compiled project module. -/
def projectTarget : IO Name := do
  let some value ← IO.getEnv "INDEFINITE_TARGET"
    | throw <| IO.userError "Set INDEFINITE_TARGET"
  let n := value.toName
  unless n.getRoot == `Indefinite do
    throw <| IO.userError "Expected an Indefinite module"
  return n

#eval show IO Unit from do
  let n ← projectTarget
  IO.println s!"REPLAY {n}"
  replayFromImports n
  IO.println s!"CHECKED {n}"
