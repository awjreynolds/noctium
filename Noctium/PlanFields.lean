import Lean.Data.Json

namespace Noctium.PlanFields

def always : List String := ["schemaVersion", "target", "targetProfile", "contractName",
  "entrypoint", "nativeCircuitFile", "stateLayout", "state", "circuit", "operations", "reads",
  "guards"]

def optional : List String := ["continuations", "constructor", "callInputs",
  "callInputViews", "returns", "returnViews",
  "opaqueBytesCodec", "priorState"]

def listed (plan : Lean.Json) : Bool :=
  let fields := (plan.getObj?.toOption.map (·.toList.map Prod.fst)).getD []
  always.all fields.contains && fields.all (always ++ optional).contains

end Noctium.PlanFields
