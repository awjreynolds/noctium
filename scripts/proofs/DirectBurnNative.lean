import proofs.ConfidentialTokenBurnReadCircuit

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
  let [kx,ky] := pk | throw "wrong key width"
  let [x,y,z,t] := before | throw "wrong entering balance width"
  let tape ← (← j.getObjValAs? (List String) "publicTape").mapM decimal
  unless ConfidentialTokenBurn.ReadCircuit.publicTape key ⟨kx,ky,x,y,z,t⟩ (scalar 17) == tape do
    throw "native direct burn public inputs differ"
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
    let tape ← IO.ofExcept (j.getObjVal? "publicTape" >>= Lean.Json.getArr?)
    for i in [:tape.size] do
      let other := if tape[i]! == .str "0" then "1" else "0"
      let changed := j.setObjVal! "publicTape" (.arr (tape.set! i (.str other)))
      if (DirectBurnNative.compare changed cost).isOk then
        throw (IO.userError s!"accepted changed public input {i}")
  IO.println "Direct burn: all 34 native groups and 15 public inputs matched for zero, partial and full debits"
