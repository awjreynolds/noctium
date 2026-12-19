import proofs.SDKScalarCompilerAgreement

open Noctium Noctium.Witness.Semantics
open Noctium.SDKScalarCompilerAgreement
open Noctium.SDKScalarVerification (Request ledger)

def main : IO Unit := do
  unless checked do
    throw (IO.userError "replay admission disagrees with the quoted claim circuit")
  let .ok admitted := admitNativeReplay {} TypedWitness.scalarProgram "scalar"
    | throw (IO.userError "ScalarWitness.claim failed replay admission")
  let c := admitted.host.circuit
  let [original] := c.outputs
    | throw (IO.userError "ScalarWitness.claim did not have one output")
  let changedInputs := c.inputs.map fun i =>
    if i.name == "seed" then { i with visibility := .public } else i
  let controls : List (String × Circuit) := [
    ("input order", { c with inputs := c.inputs.reverse }),
    ("seed visibility", { c with inputs := changedInputs }),
    ("unchecked result", { c with outputs := [{ original with value := .ref "expected" }] }),
    ("extra constraint", { c with constraints := [.bool Bool.false] }),
    ("private input origins", { c with privateOrigins := [] })]
  for (label, mutated) in controls do
    if agrees mutated then
      throw (IO.userError s!"ScalarWitness.claim accepted changed {label}")
  let good := SDKScalarRecording.request 14 7
  let .ok (out, after) := run SDKScalarRecording.ctx good 19
    | throw (IO.userError "the admitted circuit refused a valid frame")
  unless out == [("result", .uint 255 14)] && after.cells == (ledger 14).cells do
    throw (IO.userError "the admitted circuit returned a different result or total")
  let refused : List Request := [
    { good with staged := 2 },
    { good with firstRead := 2 },
    { good with firstLookup := 15 },
    { good with secondRead := 2 },
    { good with secondLookup := 15 }]
  for bad in refused do
    if (run SDKScalarRecording.ctx bad 19).isOk then
      throw (IO.userError "the admitted circuit accepted an invalid provider reply")
  IO.println "ScalarWitness.claim matched admission and quotation, rejected five circuit changes, and checked one valid and five invalid frames."
