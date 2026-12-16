import proofs.ConfidentialTokenBurnSourceInputs

namespace DirectBurnNative

open Noctium Verification NativeRelation OpenZeppelinPort
open ConfidentialTokenBurn.Settlement
open ConfidentialTokenMintImpactGroups (concreteGroups)

private def decimal (raw : String) : Except String Scalar := do
  let some n := raw.toNat? | throw "invalid field"
  unless toString n == raw && n < Field.modulus do throw "noncanonical field"
  return scalar n

/-- Read the ten named inputs from the Rust session before transcript packing. -/
def environment (args : Lean.Json) : Except String EvalEnv := do
  unless (← args.getObj?).size == 10 do throw "wrong burn operand count"
  let bytes := fun (name : String) => do
    let raw ← args.getObjVal? name
    let bs ← raw.getObjValAs? (List Nat) "values"
    unless (← raw.getObj?).size == 2 && (← raw.getObjValAs? String "kind") == "bytes" &&
        ConfidentialTokenMintImpactMachine.byteKey bs do
      throw s!"invalid byte operand {name}"
    return Value.bytes 32 bs
  let field := fun (name : String) => do
    let x ← decimal (← args.getObjValAs? String name)
    return x.val
  return [("accountId", ← bytes "accountId"),
    ("value", .uint ConfidentialTokenMintSupply.uint128Max (← field "value")),
    ("balanceC1X", .native (← field "balanceC1X")),
    ("balanceC1Y", .native (← field "balanceC1Y")),
    ("balanceC2X", .native (← field "balanceC2X")),
    ("balanceC2Y", .native (← field "balanceC2Y")),
    ("$helper6", ← bytes "$helper6"), ("$helper8", ← bytes "$helper8"),
    ("$helper10", ← bytes "$helper10"), ("$helper14", .uint (2^248-1) (← field "$helper14"))]

def compare (j : Lean.Json) (cost : Nat) : Except String Unit := do
  unless (← j.getObjValAs? Nat "amount") == cost do throw "unexpected direct burn amount"
  let key ← j.getObjValAs? (List Nat) "account"
  unless ConfidentialTokenMintImpactMachine.byteKey key do throw "wrong account encoding"
  let pk ← (← j.getObjValAs? (List String) "registeredKey").mapM decimal
  let before ← (← j.getObjValAs? (List String) "balance").mapM decimal
  let [kx,ky] := pk | throw "wrong key width"
  let [x,y,z,t] := before | throw "wrong entering balance width"
  let env ← environment (← j.getObjVal? "operands")
  unless env.lookup "accountId" == some (.bytes 32 key) &&
      env.lookup "balanceC1X" == some (.native x.val) &&
      env.lookup "balanceC1Y" == some (.native y.val) &&
      env.lookup "balanceC2X" == some (.native z.val) &&
      env.lookup "balanceC2Y" == some (.native t.val) do
    throw "burn operands differ from entering account or balance"
  let some i := ConfidentialTokenBurn.SourceInputs.decode env | throw "invalid burn inputs"
  unless i.amount.val == cost && i.balance.val == 12 &&
      i.identity.toList == List.replicate 32 17 && i.opening.toList == List.replicate 32 7 &&
      i.randomness.toList == List.replicate 32 0x33 do
    throw "burn operands differ from synthetic wallet and request"
  let tape ← (← j.getObjValAs? (List String) "publicTape").mapM decimal
  unless ConfidentialTokenBurn.ReadCircuit.publicTape key ⟨kx,ky,x,y,z,t⟩ (scalar 17) == tape do
    throw "native direct burn public inputs differ"
  let privateValues ← (← j.getObjValAs? (List String) "privateTape").mapM decimal
  unless privateValues == ConfidentialTokenBurn.PrivateTape.tape i do
    throw "native direct burn private inputs differ"
  let skips ← j.getObjValAs? (List (Option Nat)) "skips"
  unless skips == List.replicate 34 none do throw "unexpected skipped burn operations"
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
    let args ← IO.ofExcept (j.getObjVal? "operands")
    for (name, value) in (← IO.ofExcept args.getObj?).toList do
      let other ← match value with
        | .str s => pure (.str (if s == "0" then "1" else "0"))
        | _ => do
          let bs ← IO.ofExcept (value.getObjVal? "values" >>= Lean.Json.getArr?)
          let byte := if bs[0]! == .num 0 then Lean.Json.num 1 else .num 0
          pure (value.setObjVal! "values" (.arr (bs.set! 0 byte)))
      let changed := args.setObjVal! name other
      let env ← IO.ofExcept (DirectBurnNative.environment changed)
      unless (OpenZeppelinPort.ConfidentialTokenBurn.SourceInputs.decode env).isSome do
        throw (IO.userError s!"invalid mutation of {name}")
      if (DirectBurnNative.compare (j.setObjVal! "operands" changed) cost).isOk then
        throw (IO.userError s!"accepted changed burn operand {name}")
    for name in ["publicTape", "privateTape"] do
      let tape ← IO.ofExcept (j.getObjVal? name >>= Lean.Json.getArr?)
      for i in [:tape.size] do
        let other := if tape[i]! == .str "0" then "1" else "0"
        let changed := j.setObjVal! name (.arr (tape.set! i (.str other)))
        if (DirectBurnNative.compare changed cost).isOk then
          throw (IO.userError s!"accepted changed {name} input {i}")
  IO.println "Direct burn: 10 operands, 34 groups, 34 skip entries, 15 public and 98 private inputs matched for zero, partial and full debits"
