import tests.EitherKey.Attempt
import examples.EitherKey.Contract

open EitherKeyRules EitherKeyTest Lean
open Noctium.Verification.NativeRelation (one)

def main (args : List String) : IO Unit := do
  let [file, secrets, output] := args | throw (IO.userError "expected circuit, codes and output")
  let bytes ← IO.FS.readBinFile file
  let [call] := EitherKey.entrypoints | throw (IO.userError "expected stop")
  let digest := Noctium.EntryPointHash.sha256Hex bytes
  unless digest == "7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2" &&
      bytes.data.toList == (← IO.ofExcept (emitted EitherKey call)) &&
      Noctium.EffectCall.check EitherKey.state call bytes.data.toList do
    throw (IO.userError "unexpected stop circuit")
  let tape := (← IO.FS.readBinFile secrets).data.toList.map UInt8.toNat
  unless tape.length == 64 do throw (IO.userError "expected two 32-byte codes")
  let a := packed (tape.take 32)
  let b := packed (tape.drop 32)
  let state := Switch.first (sha256 a) (sha256 b)
  unless state.A.bytes != state.B.bytes do throw (IO.userError "expected distinct fingerprints")
  let mut views := []
  for code in [a, b] do
    let run ← IO.ofExcept (attempt bytes.data.toList sha256 (fun _ => one) state
      (assignment call sha256 state code false))
    unless run.secrets == secretTape code && run.returned == [one] do
      throw (IO.userError "unexpected assignment")
    views := views ++ [run.view]
  let [left, right] := views | throw (IO.userError "expected two views")
  unless left == right do throw (IO.userError "public views differ")
  IO.FS.writeFile output (Json.mkObj [("digest", toJson digest), ("A", toJson state.A.bytes),
    ("B", toJson state.B.bytes), ("fields", toJson (left.fields.map fun field =>
      String.ofList (Nat.toDigits 16 field.val)))]).compress
