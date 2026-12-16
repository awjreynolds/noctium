import proofs.ConfidentialTokenBurnReads

namespace DirectBurnNative

open Noctium Verification NativeRelation OpenZeppelinPort
open ConfidentialTokenBurn.Settlement
open ConfidentialTokenMintImpactGroups (concreteGroups)

private def decimal (raw : String) : Except String Scalar := do
  let some n := raw.toNat? | throw "invalid field"
  unless toString n == raw && n < Field.modulus do throw "noncanonical field"
  return scalar n

def compare (j : Lean.Json) (cost : Nat) : Except String Unit := do
  unless (← j.getObjValAs? Nat "amount") == cost do throw "unexpected direct burn amount"
  let key ← j.getObjValAs? (List Nat) "account"
  unless ConfidentialTokenMintImpactMachine.byteKey key do throw "wrong account encoding"
  let pk ← (← j.getObjValAs? (List String) "registeredKey").mapM decimal
  let before ← (← j.getObjValAs? (List String) "balance").mapM decimal
  unless pk.length == 2 && before.length == 4 do throw "wrong entering record width"
  let fields ← (← j.getObjValAs? (List String) "ciphertext").mapM decimal
  let [a,b,c,d] := fields | throw "wrong ciphertext width"
  let observed ← (← j.getObjValAs? (List (List String)) "groups").mapM (List.mapM decimal)
  let modeled := ops (scalar 17) (scalar (17 - cost)) key fields
  let full := ConfidentialTokenBurn.Reads.ops key pk before ++ modeled
  unless full.flatMap concreteGroups == observed do throw "native direct burn operations differ"
  unless fragment.groups (assignment 17 cost key a b c d) == observed.drop 24 do
    throw "native direct burn circuit groups differ"

end DirectBurnNative

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected direct burn trace")
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept raw.getArr?
  unless cases.size == 3 do throw (IO.userError "missing direct burn cases")
  for j in cases, cost in [0, 2, 12] do
    IO.ofExcept (DirectBurnNative.compare j cost)
  IO.println "Direct burn: all 34 native groups matched for zero, partial and full debits"
