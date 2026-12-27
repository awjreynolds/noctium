import examples.AggregateSerialization
import tests.FramedRecordVectorCodec
import tests.PaddedMaybeUInt8Codec
import tests.ZeroOnlyUintCodec

namespace WireFrames

open Noctium

private def readers : List (String × List Circuit) := [
  ("payment", [AggregateSerialization.transcode, AggregateSerialization.readPayment,
    AggregateSerialization.inspectPayment]),
  ("approval", [AggregateSerialization.authorize]),
  ("absentUInt8", [PaddedMaybeUInt8Codec.decodeMaybe, PaddedMaybeUInt8Codec.transcode]),
  ("presentUInt8", [PaddedMaybeUInt8Codec.decodeMaybe, PaddedMaybeUInt8Codec.transcode]),
  ("readings", [FramedRecordVectorCodec.decodeReadings, FramedRecordVectorCodec.transcode]),
  ("zeroUInt", [zeroOnlyPaddedDecode])
]

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by wire frames"
}

private def checkFrames : Except String Unit := do
  let document ← Lean.Json.parse (include_str "wire-frames.json")
  let named ← document.getObj?
  unless named.toList.map Prod.fst |>.all (readers.map Prod.fst).contains do
    throw "a wire frame has no reader"
  for (name, circuits) in readers do
    let row ← document.getObjVal? name
    let bytes ← row.getObjValAs? (List Nat) "bytes"
    let padding ← row.getObjValAs? Nat "padding"
    unless 0 < padding && padding < bytes.length do throw s!"{name}: wrong padding width"
    for circuit in circuits do
      let run := fun frame => circuit.run context [("frame", .bytes bytes.length frame)]
      if let .error message := run bytes then
        throw s!"{name}: the shared frame is refused: {message}"
      for offset in List.range padding do
        let changed := bytes.set (bytes.length - 1 - offset) 200
        match run changed with
        | .error "scalar conversion exceeds unsigned bound"
        | .error "helper assertion failed" => pure ()
        | .error message => throw s!"{name}: padding refused by: {message}"
        | .ok _ => throw s!"{name}: nonzero padding is accepted"

#eval show IO Unit from do
  match checkFrames with
  | .ok () => pure ()
  | .error message => throw (IO.userError message)

end WireFrames
