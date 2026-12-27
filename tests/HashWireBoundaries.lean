import Noctium.Frontend

open scoped Noctium
open Noctium

namespace HashWireBoundaries

private def checkLayout : Except String Unit := do
  let flag : Helpers.Wire.Codec := {payload := .scalar .bool, frameBytes := 1}
  let count : Helpers.Wire.Codec := {payload := .scalar (.uint 65535), frameBytes := 2}
  let maybeCount := Helpers.Wire.maybe "MaybeCount" count
  let choice := Helpers.Wire.either "Choice" flag maybeCount
  unless maybeCount.frameBytes == 3 && choice.frameBytes == 5 do
    throw "sum frame lost a tag or an inactive payload"
  for codec in [maybeCount, choice] do
    discard (Helpers.Wire.attach {} [codec])
    match Helpers.Wire.attach {} [{codec with frameBytes := codec.frameBytes - 1}] with
    | .error message =>
      unless message.contains "aggregate wire layout requires at least" do throw message
    | .ok _ => throw "accepted a short frame"
  for ty in [Ty.opaqueBytes, Ty.opaqueString] do
    let root := Types.CompositeType.tuple [.scalar ty]
    let compiled ← (Types.compileType {} root).mapError (·.message)
    match Helpers.Wire.attach {} [{payload := root, frameBytes := 32}] with
    | .error "opaque Compress leaves are not supported by reversible wire codecs" => pure ()
    | _ => throw "expected reversible wire codec rejection"
    match Helpers.Wire.fabDigestOperands compiled (.ref "value") with
    | .error "opaque Compress leaves are not supported by generic FAB digest operands" => pure ()
    | _ => throw "expected generic FAB rejection"
  match fabHashLayoutFields (.scalar .nativeField) with
  | .error "mixed FAB hashing requires a structure, tuple or root vector" => pure ()
  | _ => throw "expected mixed FAB root rejection"

#guard checkLayout.isOk

#guard ((Expr.hashToCurve (List.replicate 1024 (.native 7))).validate
  Capabilities.source []).isOk
#guard ((Expr.sha512 (.bytesLiteral 1024 (List.replicate 1024 0))).validate
  Capabilities.source []).isOk
#guard ((Expr.keccak256 (.bytesLiteral 1024 (List.replicate 1024 0))).validate
  Capabilities.source []).isOk

/-- undisclosed private parameter 'payload' -/
#guard_msgs (substring := true) in
noctium_witness_circuit privateSha512 where
  private payload : Bytes 32
  output digest : Bytes 64 := sha512(payload)
end

end HashWireBoundaries
