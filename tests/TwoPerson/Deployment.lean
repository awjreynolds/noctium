import examples.TwoPersonBlind.Contract
import proofs.TwoPersonRules
import tests.EitherKey.Attempt

open EitherKeyRules (Bytes32 CodeHash Run context secretTape viewOf)
open EitherKeyTest (accepts emitted packed sha256)
open Lean
open Noctium.EffectCall (assign execute published returnRow unsharedRows)
open Noctium.Verification.NativeRelation (bit one)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open TwoPersonRules

def names : Names := ⟨"fingerprintA", "fingerprintB", "approvedA", "approvedB", "codeHashA",
  "codeHashB", "code"⟩

def attempt (circuit : Noctium.Verification.ArtifactBytes.Bytes) (call : Noctium.Entrypoint)
    (s : State) (code : Bytes32) : Except String Run := do
  let rows ← unsharedRows circuit
  let w := assign (context sha256) rows call.circuit.inputs (arguments names code)
    [⟨"expectedA", .bytes 32, s.A.bytes, true⟩, ⟨"expectedB", .bytes 32, s.B.bytes, true⟩,
      ⟨"earlierA", .bool, s.approvedA, true⟩, ⟨"earlierB", .bool, s.approvedB, true⟩]
  unless rows.all (accepts (context sha256) (fun _ => one) w) do
    throw "a row refuses the assignment"
  let some final := execute (published w rows) (machine s) | throw "the instructions do not run"
  return ⟨consumed w.native (inputNames .private rows), final,
    (returnRow rows).map (·.read w.native), viewOf rows w⟩

def approved (circuit : Noctium.Verification.ArtifactBytes.Bytes) (call : Noctium.Entrypoint)
    (s : State) (code : Bytes32) (who : Owner) : Except String (State × Json) := do
  let run ← attempt circuit call s code
  let after := mark s who
  unless run.secrets == secretTape code && run.returned == [bit (released after)] &&
      reprStr run.final == reprStr (machine after) do
    throw "the circuit gives another end state or answer than the rules"
  return (after, Json.mkObj [("approvedA", toJson after.approvedA),
    ("approvedB", toJson after.approvedB), ("released", toJson (released after)),
    ("fields", toJson (run.view.fields.map fun field =>
      String.ofList (Nat.toDigits 16 field.val)))])

def refuse (circuit : Noctium.Verification.ArtifactBytes.Bytes) (call : Noctium.Entrypoint)
    (s : State) (code : Bytes32) : Except String Unit :=
  match attempt circuit call s code with
  | .error message =>
    if message == "a row refuses the assignment" then return else throw message
  | .ok _ => throw "the circuit accepts a wrong or used code"

def main (args : List String) : IO Unit := do
  let [file, secrets, output] := args | throw (IO.userError "expected circuit, codes and output")
  let bytes ← IO.FS.readBinFile file
  let circuit := bytes.data.toList
  let [call] := TwoCodeRelease.entrypoints | throw (IO.userError "expected approve")
  let digest := Noctium.EntryPointHash.sha256Hex bytes
  unless digest == "846727d8bd91d9b7001d09ac8e0ce1b911a5060ae98a03faca55165fdb7499e1" &&
      circuit == (← IO.ofExcept (emitted TwoCodeRelease call)) &&
      Noctium.EffectCall.check TwoCodeRelease.state call circuit do
    throw (IO.userError "unexpected approve circuit")
  let tape := (← IO.FS.readBinFile secrets).data.toList.map UInt8.toNat
  unless tape.length == 96 do throw (IO.userError "expected three 32-byte codes")
  let [a, b, wrong] := [0, 32, 64].map fun place => packed ((tape.drop place).take 32)
    | throw (IO.userError "expected three codes")
  let first := start (sha256 a) (sha256 b)
  unless first.A.bytes != first.B.bytes do throw (IO.userError "expected distinct fingerprints")
  let order (codes : List (Bytes32 × Owner)) : IO (List Json) := do
    let mut state := first
    let mut calls := []
    for (code, who) in codes do
      IO.ofExcept (refuse circuit call state wrong)
      let (after, made) ← IO.ofExcept (approved circuit call state code who)
      for used in [code, wrong] do
        IO.ofExcept (refuse circuit call after used)
      state := after
      calls := calls ++ [made]
    return calls
  let forward ← order [(a, .a), (b, .b)]
  let backward ← order [(b, .b), (a, .a)]
  IO.FS.writeFile output (Json.mkObj [("digest", toJson digest), ("A", toJson first.A.bytes),
    ("B", toJson first.B.bytes), ("AB", toJson forward), ("BA", toJson backward)]).compress
