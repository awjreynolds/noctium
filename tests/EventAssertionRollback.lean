import contracts.EventAssertionRollback

open Noctium

#guard
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let initial : LedgerState := {cells := [("count", .uint 255 0)]}
  match EventAssertionRollback.entrypoints.find? (·.name == "pauseThenAssert") with
  | none => Bool.false
  | some ep =>
    match ep.run ctx [("allowed", .bool Bool.true)] initial,
          ep.run ctx [("allowed", .bool Bool.false)] initial with
    | .ok (_, state), .error _ => state.cells.lookup "count" == some (.uint 255 1)
    | _, _ => Bool.false
