import proofs.SDKPairCallerPolicy

namespace SDKCallerProcessorMatrix

open Noctium
open SDKPairComposition (Forward Opening caller routeState)

private def row (routeIndex : Nat) (route selector : List Nat) (opening : Opening)
    (amount : Fin 256) (flag : _root_.Bool) (expected : Fin 256) : Except String String := do
  let preimage := [opening.val, amount.val, flag.toNat, expected.val]
  let columns := toString routeIndex :: preimage.map toString
  let label := String.intercalate "/" columns
  let forward : Forward := ⟨opening, ⟨amount, flag⟩, expected⟩
  let digest := 1 + ((opening.val * 256 + amount.val) * 2 + flag.toNat) * 256 + expected.val
  let ctx : EvalContext :=
    { modulus := Field.modulus
      poseidon2 := fun _ _ _ => .error "unexpected poseidon2"
      transientHash := fun observed =>
        if observed == preimage then .ok digest else .error "wrong transient hash input" }
  let observation ← (SDKPairCallerVerification.evaluate ctx forward route).mapError
    (fun message => s!"{label}: {message}")
  unless observation == (route, selector, digest) do
    throw s!"{label}: incorrect caller route, selector or digest"
  let .error "reference evaluator does not execute cross-contract claims" :=
    caller.run ctx forward.env (routeState route)
    | throw s!"{label}: reference evaluator did not refuse foreign dispatch"
  return String.intercalate "\t" columns

def matrix : Except String (Array String) := do
  let selector := EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name
  let routes := [(0, List.range 32), (1, (List.range 32).map (255 - ·))]
  let openings : List Opening := [⟨0, by decide⟩, ⟨101, by decide⟩, ⟨65535, by decide⟩]
  let amounts : List (Fin 256) := [0, 255]
  let flags : List _root_.Bool := [Bool.false, Bool.true]
  let expectedAmounts : List (Fin 256) := [0, 14, 255]
  let mut rows := #[]
  for (routeIndex, route) in routes do
    for opening in openings do
      for amount in amounts do
        for flag in flags do
          for expected in expectedAmounts do
            rows := rows.push (← row routeIndex route selector opening amount flag expected)
  return rows

end SDKCallerProcessorMatrix

def main : IO Unit := do
  for line in ← IO.ofExcept SDKCallerProcessorMatrix.matrix do
    IO.println line
