import Noctium.Backend.Impact

open Noctium Noctium.Backend.Impact

private def operations : List Op :=
  [.dup, .newMap, .member, .checkpoint, .insert 15, .addImmediate (.uint (2^32-1) (2^32-1)),
   .subImmediate (.uint (2^32-1) 1), .index 7 false, .index 7 true,
   .indexPath 7 true (List.replicate 15 (.sized 1 (.native 9))),
   .mapIndex 3 (.nativeFields [.native 0, .native 1]),
   .push (.field (.native 7)) true, .push (.bit true) false,
   .push (.bytes 33 (.bytesLiteral 33 (List.range 33))) false,
   .popeq (.counter (.uint (2^64-1) 9)),
   .listReset 1 [], .merkleTreeReset 2 20, .historicMerkleTreeReset 3 20,
   .merkleTreeResetAt 4 20 true [.sized 1 (.native 9)] true,
   .claimShielded .receive (.bytesLiteral 32 (List.range 32)),
   .mapIsEmpty 5 [] "empty", .merkleTreeIsFull 6 20 "full",
   .mapRemove 7 [.sized 1 (.native 8)], .listPopFront 8 [],
   .mintShielded (.bytesLiteral 32 (List.range 32)) (.uint (2^64-1) (2^64-1)),
   .mintUnshielded (.bytesLiteral 32 (List.range 32)) (.uint (2^64-1) 1)]

def main : IO Unit := do
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let groups := operations.flatMap Op.fieldGroups
  let result := groups.mapM fun group => group.mapM fun value => do
    pure (toString (← value.eval ctx [("empty", .bool true), ("full", .bool false)]))
  match result with
  | .ok values => IO.println (Lean.toJson values).compress
  | .error message => throw (IO.userError message)

private def evaluatedGroups (ops : List Op) : Option (List (List Nat)) :=
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let plan : Plan := {operations := ops}
  let result := plan.fieldGroups.mapM fun fields => fields.mapM fun value => value.eval ctx []
  result.toOption

#guard evaluatedGroups [
    .index 7 true, .mapIndex 4 (.nativeFields [.native 6, .native 8]),
    .push (.field (.native 9)) true, .popeq (.bitExpr (.bool true)),
    .insert 3, .subImmediate (.uint (2^32-1) 17),
    .indexPath 3 false [.sized 2 (.native 259), .sized 1 (.native 7)]] ==
  some [[0x70, 1, 1, 7], [0x51, 1, 1, 4, 2, Field.modulus - 2, Field.modulus - 2, 6, 8],
    [0x11, 1, 1, Field.modulus - 2, 9], [0x0c, 1, 1, 1],
    [0x93], [0x0f, 17], [0x52, 1, 1, 3, 1, 2, 259, 1, 1, 7]]

private def splitBytes := [5, 2] ++ List.replicate 29 0 ++ [7]

#guard evaluatedGroups [
    .popeq (.bytes32 (.bytesLiteral 32 splitBytes)),
    .popeq (.bytes 32 (.bytesLiteral 32 splitBytes)),
    .push (.counter (.uint (2^64-1) 123)) true,
    .pushFields .null [.mk .bool (.bool false), .mk .native (.native 23)] true] ==
  some [[12, 1, 32, 7, 517], [12, 1, 32, 7, 517], [17, 1, 1, 8, 123],
    [17, 1, 2, 1, Field.modulus - 2, 0, 23]]

#guard match (Op.popeqFields .null [.mk .jubjubPoint (.ref "p"), .mk .bool (.bool true)]).fields with
  | .native 12 :: .native 3 :: .native x :: .native y :: .native 1 ::
      .jubjubCoordinate _ 0 :: .jubjubCoordinate _ 1 :: [_] =>
    x == Field.modulus - 2 && y == Field.modulus - 2
  | _ => false

private def encoded (value : Aligned) : Option Lean.Json :=
  (value.toJson {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"} []).toOption

#guard (encoded (.nativeFields [.native 0, .native 510])).map (·.getObjValD "value") ==
  some (Lean.toJson ([[], [254, 1]] : List (List Nat)))
#guard encoded (.bytes 3 (.bytesLiteral 3 [7, 0, 8])) ==
  (Lean.Json.parse "{\"value\":[[7,0,8]],\"alignment\":[{\"tag\":\"atom\",\"value\":{\"tag\":\"bytes\",\"length\":3}}]}").toOption

#guard evaluatedGroups [.checkpoint, .listReset 1 [], .mapRemove 7 [], .dup] ==
  some [[0xff], [0x10, 1, 1, 1, 1], [0x11, 51, 0, 0, 1, 1, 8, 0], [0x91], [0x30]]

#guard
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "hash"}
  let plan : Plan := {operations := [.checkpoint, .listReset 1 [], .mapRemove 7 [], .dup]}
  (plan.fields.mapM fun (field : Scalar) => field.eval ctx []).toOption ==
    some [0xff, 0x10, 1, 1, 1, 1, 0x11, 51, 0, 0, 1, 1, 8, 0, 0x91, 0x30]
