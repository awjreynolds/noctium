import proofs.SDKInitializerInspection

open Lean Noctium Noctium.SDKInitializerInspection

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def schedules : Nat → List (List _root_.Bool)
  | 0 => [[]]
  | n + 1 => (schedules n).flatMap fun xs => [xs ++ [Bool.false], xs ++ [Bool.true]]

-- Rust has one failed circuit check for both source refusals.
private def reply : Outcome → Except String Json
  | .error "circuit constraint failed" | .error "state transition guard failed" => .ok .null
  | .ok [("amountResult", .uint 65535 n)] => .ok (toJson n)
  | _ => .error "unexpected inspection result"

private def row (seed : Nat) (requests : List _root_.Bool) : Except String Json := do
  let before ← SDKInitializerVerification.evaluate context seed
  let (responses, after) := history context before requests
  let some (.uint 65535 amount) := after.cells.lookup "initialAmount" | throw "missing amount"
  let some (.bool spent) := after.cells.lookup "spent" | throw "missing spent flag"
  return .arr #[toJson seed, toJson requests, toJson (← responses.mapM reply), toJson amount, toJson spent]

def main : IO Unit := do
  let mut rows := #[]
  for seed in [0, 19, 65535] do
    for size in List.range 5 do
      for requests in schedules size do
        rows := rows.push (← IO.ofExcept (row seed requests))
  IO.println (Json.arr rows).compress
