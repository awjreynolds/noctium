import Noctium.Helpers

open Noctium Noctium.Helpers Noctium.Helpers.Internal

private def refusedAs (value : Except Diagnostic α) (message : String) : Bool :=
  match value with | .error found => found.message == message | .ok _ => false

private def fields (count : Nat) : List Scalar :=
  (List.range count).map fun index => ⟨.native, .ref s!"field{index}"⟩

private def curveTypes : List Ty :=
  [.jubjubScalar, .jubjubPoint] ++ [Foreign.Curve.secp256k1, .secp256r1, .curve25519].flatMap fun curve =>
    [.foreign (.base curve), .foreign (.scalar curve), .foreign (.point curve)]

#guard curveTypes.map Ty.nativeCallFieldCount == [1, 2, 2, 2, 5, 2, 2, 5, 2, 2, 4]

#guard curveTypes.all fun type => (List.range 8).all fun count =>
  let restored := restoreLayoutScalar {} type (fields count)
  if count == type.nativeCallFieldCount then restored.isOk
  else refusedAs restored "qualified curve ABI field count mismatch"

#guard refusedAs (restoreLayoutScalar {} .jubjubScalar [⟨.bytes 32, .ref "bytes"⟩])
  "byte strings require separate native byte leaves"

#guard [Ty.native, .bool, .uint 7, .opaqueBytes, .opaqueString].all fun type => [0, 2].all fun count =>
  refusedAs (restoreLayoutScalar {} type (fields count)) "aggregate scalar projection field count mismatch"
#guard [Ty.native, .bool, .uint 7].all fun type => (restoreLayoutScalar {} type (fields 1)).isOk

#guard [Ty.opaqueBytes, .opaqueString].all fun type =>
  refusedAs (restoreLayoutScalar {} type (fields 1)) "aggregate opaque leaf requires a logical typed value"
#guard refusedAs (restoreLayoutScalar {} .opaqueBytes [⟨.opaqueString, .ref "text"⟩])
  "aggregate opaque leaf requires a logical typed value"
#guard (restoreLayoutScalar {} .opaqueBytes [⟨.opaqueBytes, .ref "blob"⟩]).isOk
#guard (restoreLayoutScalar {} .opaqueString [⟨.opaqueString, .ref "text"⟩]).isOk

#guard curveTypes.all fun type =>
  match lowerSourceLeaves {} [type] [⟨type, .ref "value"⟩] with
  | .ok leaves => leaves.length == type.nativeCallFieldCount
  | .error _ => false
#guard curveTypes.all fun type =>
  refusedAs (lowerSourceLeaves {} [type] (fields 1)) "aggregate source leaf type mismatch"
#guard [0, 1, 3].all fun count =>
  refusedAs (lowerSourceLeaves {} [.native, .bool] (fields count)) "aggregate source leaf count mismatch"
