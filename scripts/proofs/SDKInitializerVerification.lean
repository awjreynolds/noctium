import proofs.SDKInitializerVerification

open Lean Noctium Noctium.SDKInitializerVerification
open Noctium.SDKConstructorInspectVerification (subject inputs)

run_cmd do
  let env ← getEnv
  for root in [``declared, ``initialization, ``accepted, ``rejected, ``inspect_once, ``functional, ``privacy] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing initializer theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def sourceChecks : Except String Unit := do
  for seed in [0, 1, 32768, 65535] do
    let before ← evaluate context seed
    unless release seed == some seed &&
        before.cells == [("spent", .bool Bool.false), ("initialAmount", .uint 65535 seed)] do
      throw "wrong initializer release or state"
    let (out, after) ← subject.entry.run context (inputs Bool.true) before
    unless out == [("amountResult", .uint 65535 seed)] &&
        after.cells == [("spent", .bool Bool.true), ("initialAmount", .uint 65535 seed)] do
      throw "wrong handoff to inspect"
    let .error "state transition guard failed" :=
      subject.entry.run context (inputs Bool.true) after | throw "accepted repeat inspection"
  for seed in [65536, 65537, Field.modulus, Field.modulus + 1] do
    unless (release seed).isNone do throw "overflow released a value"
    let .error "noncanonical value 'seedValue'" := evaluate context seed |
      throw "wrong overflow result"

/-- The manifest carries the constructor alongside the single inspect entry.
Check its initializer order independently of agreement with the plan. -/
private def linked (manifest : Json) (bytes : ByteArray) (binding : String) : Except String Unit := do
  let plan ← Json.parse (String.fromUTF8! bytes)
  let #[contract] ← manifest.getObjValAs? (Array Json) "contracts" | throw "wrong contract count"
  let #[ep] ← contract.getObjValAs? (Array Json) "entrypoints" | throw "wrong entrypoint count"
  unless (← contract.getObjValAs? String "name") == "ConstructorPreflight" &&
      (← plan.getObjValAs? String "contractName") == "ConstructorPreflight" &&
      (← ep.getObjValAs? String "name") == "inspect" &&
      (← plan.getObjValAs? String "entrypoint") == "inspect" &&
      (← ep.getObjValAs? String "nativePlanFile") == "ConstructorPreflight.inspect.impact.json" &&
      (← ep.getObjValAs? String "nativePlanSha256") == EntryPointHash.sha256Hex bytes do
    throw "wrong initializer carrier or digest"
  let spec ← contract.getObjVal? "constructor"
  unless spec == (← plan.getObjVal? "constructor") &&
      (← contract.getObjVal? "state") == (← plan.getObjVal? "state") &&
      spec == (json% {
        "parameters":[{"name":"seedValue","type":"UIntRange<65536>"}],
        "initializers":[
          {"state":"initialAmount","type":"UIntRange<65536>",
           "value":{"kind":"scalarExpression","expression":{"name":"seedValue","tag":"reference"}}},
          {"state":"spent","type":"Bool",
           "value":{"kind":"scalarExpression","expression":{"tag":"bool","value":false}}}]}) do
    throw "wrong embedded initializer"
  let declarations := binding.splitOn "\n" |>.filter (·.trimAscii.startsWith "constructor:")
  unless declarations == ["  constructor: sdk.record({\"seedValue\": sdk.integer(65536n)}),"] do
    throw "wrong TypeScript constructor field"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected constructor artifact directory")
  let root := System.FilePath.mk dir
  let bytes ← IO.FS.readBinFile (root / "ConstructorPreflight.inspect.impact.json")
  let binding ← IO.FS.readFile (root / "bindings/typescript/ConstructorPreflight.inspect.ts")
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "noctium.json")))
  IO.ofExcept sourceChecks
  IO.ofExcept (linked manifest bytes binding)
  let plan ← IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  let spec ← IO.ofExcept (plan.getObjVal? "constructor")
  let rows ← IO.ofExcept (spec.getObjValAs? (Array Json) "initializers")
  let contracts ← IO.ofExcept (manifest.getObjValAs? (Array Json) "contracts")
  let entries ← IO.ofExcept (contracts[0]!.getObjValAs? (Array Json) "entrypoints")
  for changed in [spec.setObjVal! "initializers" (.arr (rows.swapIfInBounds 0 1)),
      spec.setObjVal! "initializers" (.arr (rows.eraseIdx! 1)),
      spec.setObjVal! "parameters" (json% [{"name":"seedValue","type":"Native"}]),
      spec.setObjVal! "witness" (json% {})] do
    let rewritten := ((plan.setObjVal! "constructor" changed).compress ++ "\n").toUTF8
    let carrier := entries[0]!.setObjVal! "nativePlanSha256" (.str (EntryPointHash.sha256Hex rewritten))
    let contract := (contracts[0]!.setObjVal! "constructor" changed).setObjVal! "entrypoints" (.arr #[carrier])
    let updated := manifest.setObjVal! "contracts" (.arr #[contract])
    let .error "wrong embedded initializer" := linked updated rewritten binding |
      throw (IO.userError "wrong refusal for a changed initializer")
  let .error "wrong initializer carrier or digest" := linked manifest (bytes ++ " ".toUTF8) binding |
    throw (IO.userError "wrong refusal for a changed carrier digest")
  let .error "wrong TypeScript constructor field" :=
      linked manifest bytes (binding.replace "65536n" "256n") |
    throw (IO.userError "wrong refusal for a changed constructor field")
  IO.println "ConstructorPreflight.constructor checked seven source theorems, four handoffs, four overflow errors and six artifact mutations."
