import Noctium.Semantics

namespace Noctium.Testing.Metadata

def deploy (ctor : Constructor) (ctx : EvalContext) (args : EvalEnv)
    (fields : List StateDecl) (report : EvaluationIssue → String) : Except String LedgerState := do
  let strings := fields.filter (·.kind == .opaqueString)
  if strings.isEmpty then return ← ctor.run ctx args fields report
  if ctor.witness.isSome then throw "unsupported constructor witness"
  let mut total := 0
  for param in ctor.parameters do
    if param.type == .opaqueString then
      let some (.opaqueString text) := args.lookup param.name | throw "missing opaque text"
      total := total + text.utf8ByteSize
      unless total ≤ maxOpaqueStringBytes && canonical ctx .opaqueString text do
        throw "invalid opaque text"
  let mut state ← Constructor.defaults (fields.filter (·.kind != .opaqueString))
  for field in strings do
    state := {state with cells := (field.name, .opaqueString "") :: state.cells}
  for init in ctor.initializers do
    match init.value with
    | .scalar _ => state ← Constructor.initialize ctx args state init
    | .opaqueStringParameter name =>
      let some (.opaqueString text) := args.lookup name | throw "missing opaque text"
      state := {state with cells := updateAssoc init.state (.opaqueString text) state.cells}
    | .opaqueStringLiteral text =>
      unless canonical ctx .opaqueString text do throw "invalid opaque text"
      state := {state with cells := updateAssoc init.state (.opaqueString text) state.cells}
  ctor.runActions ctx args fields state report

end Noctium.Testing.Metadata
