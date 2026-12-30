import Noctium.Semantics.Storage
import Noctium.Testing.Point
import Noctium.Compile.Witness

namespace Noctium.Testing.Wallet

structure Trace where
  inputs : EvalEnv
  calls : Array Lean.Json := #[]
  providers : List EvalEnv := []
  failure : Option String := none

def trace (ctx : EvalContext) (circuit : Circuit) (inputs : EvalEnv)
    (calls : Except String (List Helpers.WitnessStep))
    (encode : EvalEnv → Except String Lean.Json) : Except String Trace := do
  let mut result : Trace := { inputs }
  for step in ← calls do
    match step with
    | .check condition message =>
      if result.failure.isNone then
        unless ← condition.eval ctx result.inputs do
          result := {result with failure := some message}
    | .request binding arguments privateKey =>
      let active ← if result.failure.isSome then pure false
        else if binding.guarded then binding.guard.eval ctx result.inputs else pure true
      if active then
        let args ← arguments.mapM fun (name, value) => do
          pure (name, Value.pack value.ty (← value.value.eval ctx result.inputs))
        let mut encoded ← encode args
        if let some key := privateKey then
          encoded := encoded.setObjVal! "key" (.str key)
        else
          result := {result with providers := result.providers ++ [args]}
        let row := Lean.Json.mkObj [("ordinal", Lean.toJson binding.ordinal),
          ("name", .str binding.name), ("arguments", encoded)]
        result := {result with calls := result.calls.push row}
      else
        for slot in binding.inputs do
          let some input := circuit.inputs.find? (·.name == slot) | throw "missing private input"
          result := {result with inputs := updateAssoc slot (← defaultValue input.ty) result.inputs}
  return result

def Trace.record (trace : Trace) (expected : Option (List EvalEnv)) (json : Lean.Json) : Lean.Json := Id.run do
  let mut result := json
  unless trace.calls.isEmpty do result := result.setObjVal! "walletCalls" (.arr trace.calls)
  if let some rule := trace.failure then result := result.setObjVal! "walletRule" (.str rule)
  if expected.isNone && !trace.providers.isEmpty then
    result := result.setObjVal! "uncheckedWallet" (.bool Bool.true)
  return result

end Noctium.Testing.Wallet
