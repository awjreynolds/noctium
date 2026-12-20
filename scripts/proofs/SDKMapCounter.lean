import proofs.SDKMapCounter

namespace Noctium.SDKMapCounter

open Lean in
run_cmd do
  let env ← getEnv
  for root in [``lookup_mark, ``two_marks, ``write_result, ``two_inserts, ``count_write, ``retry_guard] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing map theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def readSpent (state : LedgerState) (probe : Nat) : Option Value := do
  let entries ← state.maps.lookup "spent"
  entries.lookup (.native probe)

private def replay : Except String Unit := do
  let start := ledger 0 seed
  let (out₁, first) ← run 0 1 start
  unless out₁ == [("nextCount", .uint 255 1)] && first == ledger 1 (mark 1 seed) do
    throw "first transition"
  let .error "state transition guard failed" := run 0 1 first
    | throw "stale retry"
  let (out₂, second) ← run 1 2 first
  unless out₂ == [("nextCount", .uint 255 2)] && second == ledger 2 (mark 2 (mark 1 seed)) do
    throw "second transition"
  unless readSpent second 1 == some (.bool Bool.true) &&
      readSpent second 2 == some (.bool Bool.true) &&
      readSpent second 9 == some (.bool Bool.false) && readSpent second 10 == none do
    throw "spent lookup"
  let .error "helper assertion failed" := advance.run ctx (frame 0 1 2) start
    | throw "bad witness reply"
  let .error "missing state map 'spent'" := run 0 1 {start with maps := []}
    | throw "missing map"
  let .error "state map type mismatch 'spent'" := run 0 1 (ledger 0 [(.native 9, .native 0)])
    | throw "malformed map"
  let (_, replaced) ← run 0 1 (ledger 0 [(.native 1, .bool Bool.false)])
  unless replaced.maps == [("spent", [(.native 1, .bool Bool.true)])] do
    throw "replacement"

#eval show IO Unit from do
  if let .error reason := replay then throw (IO.userError reason)

end Noctium.SDKMapCounter
