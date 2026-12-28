import Noctium.Backend.Impact
import Noctium.Backend.Impact.EvaluatedJson
import Noctium.Claim
import Noctium.Backend.Zkir

open Noctium
open Noctium.Backend.Impact

def main (args : List String) : IO Unit := do
  let ctx : EvalContext := {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "transcript planner must not invoke a hash oracle" }
  let env : EvalEnv := [("root", .native 99), ("campaign", .native 7),
    ("suppliedNullifier", .native 123), ("nullifier", .native 123),
    ("storedRoot", .native 99), ("storedCampaign", .native 7)]
  let contract ← match Claim.contract with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  let some entry := contract.entrypoints.head? | throw (IO.userError "missing claim entrypoint")
  let plan ← match lower contract.state entry with
    | .ok p => pure p
    | .error d => throw (IO.userError d.message)
  unless plan.reads.length == 6 && plan.guards.length == 3 do
    throw (IO.userError "transcript read/guard count mismatch")
  if args == ["--zkir"] then
    match Noctium.Backend.Zkir.lowerEntrypoint contract.state entry with
    | .error d => throw (IO.userError d.message)
    | .ok json => IO.println json.compress
    return
  let ops ← match plan.toJson ctx env with
    | .ok json => pure json
    | .error e => throw (IO.userError e)
  IO.println ops.compress

private def pathPlan : Plan := {operations := [
  .indexPath 4 true [.sized 2 (.native 513), .bit true],
  .push (.field (.native 99)) true, .insert 3, .subImmediate (.uint (2^32-1) 7)]}

private def pathJson : Except String Lean.Json :=
  pathPlan.toJson {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"} []

#guard match pathJson, Lean.Json.parse r#"[
  {"idx":{"cached":false,"pushPath":true,"path":[
    {"tag":"value","value":{"value":[[4]],"alignment":[{"tag":"atom","value":{"tag":"bytes","length":1}}]}},
    {"tag":"value","value":{"value":[[1,2]],"alignment":[{"tag":"atom","value":{"tag":"bytes","length":2}}]}},
    {"tag":"value","value":{"value":[[1]],"alignment":[{"tag":"atom","value":{"tag":"bytes","length":1}}]}}]}},
  {"push":{"storage":true,"value":{"tag":"cell","content":{"value":[[99]],"alignment":[{"tag":"atom","value":{"tag":"field"}}]}}}},
  {"ins":{"cached":false,"n":3}},{"subi":{"immediate":7}}]"# with
  | .ok actual, .ok expected => actual == expected
  | _, _ => false
