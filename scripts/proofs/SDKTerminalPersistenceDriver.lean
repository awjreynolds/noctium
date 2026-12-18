import proofs.SDKPersistence

open Noctium.SDKPersistence

/-! The private CAS has already supplied a matching receipt. This schedule
models only the terminal attempt record and its acknowledgement. The Rust
comparison checks the mailbox, private revision and original chain receipt. -/

private def terminalStatus (acknowledged : Bool) : List String :=
  [if acknowledged then "step_done" else "step_error", "Committed", "true",
    toString acknowledged, toString acknowledged, toString acknowledged]

private def terminalSchedule (scenario : String) (writeFirst : Bool) : Except String (List String) := do
  let accepted : Entry := ⟨3, [3]⟩
  let terminal : Bytes := [4]
  let predecessor := some accepted.revision
  let stored ← if writeFirst then
    match persist true (some accepted) predecessor terminal with
    | .written entry => pure entry
    | _ => throw "terminal change must advance the attempt revision"
  else pure accepted
  let (kind, revision) ← match persist true (some stored) predecessor terminal with
    | .retained revision => pure ("retained", revision)
    | .written entry => pure ("written", entry.revision)
    | .refused => throw "identical terminal retry was refused"
  return [scenario, toString stored.revision] ++ terminalStatus false ++
    [kind, toString revision] ++ terminalStatus true

def main : IO Unit := do
  -- All four responses leave the caller using the last acknowledged revision.
  for (scenario, writeFirst) in [("before-write", false), ("after-write", true),
      ("wrong-digest", true), ("stale-revision", true)] do
    let row ← IO.ofExcept (terminalSchedule scenario writeFirst)
    IO.println (String.intercalate "\t" row)
