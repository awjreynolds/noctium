import Noctium.Verification.SourceEffects

open Noctium

-- The source oracle reports the number of octets reaching Compress. Native
-- settlement has a smaller physical atom limit checked by the host.
private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
  opaqueBytesCompress := fun bytes =>
    if bytes.isEmpty then .error "empty values project directly to zero"
    else .ok bytes.length
}

private def checkPayload (bytes : List Nat) (admit : Bool) : Bool :=
  let projection := Expr.opaqueBytesProjection (.ref "payload")
  let result := projection.eval ctx [("payload", .opaqueBytes bytes)]
  canonical ctx .opaqueBytes bytes == admit &&
    ((Value.opaqueBytes bytes).as .opaqueBytes).isSome == admit &&
    match result with
    | .ok length => admit && length == (encodeOpaqueBytes bytes).length
    | .error _ => !admit

#guard checkPayload [] true
#guard checkPayload [0, 255, 0, 1] true
#guard checkPayload [0, 255, 0] true
#guard checkPayload [1, 0] true
#guard checkPayload [256] false
#guard checkPayload (List.replicate 1025 1) true
#guard checkPayload (List.replicate 1_048_576 1) true
#guard checkPayload (List.replicate 1_048_577 1) false
