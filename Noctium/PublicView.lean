import Noctium.Compile

namespace Noctium.PublicView
open Lean (Name Json toJson)

structure Line where
  label : String
  span : SourceSpan
  dependencies : List String := []

def Line.render (line : Line) (source : SourceSpan → String) : String :=
  let site := line.span
  let names := line.dependencies.map fun name => s!"  depends on private: {name}"
  s!"{site.file}:{site.line}:{site.column}  {line.label}  {source site}" ++ String.join names

structure View where
  lines : List Line
  report : Json

private def publication (out : Output) : Json :=
  Json.mkObj [("name", toJson out.name), ("expression", NativeExpression.reportJson out.value)]

private def publicOperand : Disclosure.LedgerOperand → Json
  | .selector name sink value | .payload name sink value =>
    Json.mkObj [("name", toJson name), ("sink", toJson sink), ("expression", NativeExpression.reportJson value)]
  | .path sink keys => Json.mkObj [("sink", toJson sink),
      ("path", toJson (keys.map fun | .mk _ value => NativeExpression.reportJson value))]

private abbrev Dependencies := List (String × List String)

private def dependencies (env : Dependencies) (value : Expr ty) : List String :=
  let used := Backend.Impact.expressionNames value
  (env.flatMap fun (name, names) => if used.contains name then names else []).eraseDups

private structure Result where
  names : List String
  checks : List (Json × List String) := []
  deriving Inhabited

private def traceResult (env : Dependencies) : Expr ty → Result
  | .letE name value body =>
    let bound := traceResult env value
    let result := traceResult ((name, bound.names) :: env) body
    {result with checks := bound.checks ++ result.checks}
  | .assertE condition body =>
    let result := traceResult env body
    {result with checks := (NativeExpression.reportJson condition, dependencies env condition) :: result.checks}
  | .disclose _ value | .copyValue value => traceResult env value
  | value => {names := dependencies env value}

private def fields (env : Dependencies) : Disclosure.LedgerOperand → List (String × List String)
  | .selector role _ value | .payload role _ value => [(role, dependencies env value)]
  | .path _ keys => keys.zipIdx.map fun (.mk _ value, index) => (s!"key[{index}]", dependencies env value)

def operation (name : Name) (ep : Entrypoint) (assertions : List SourceSpan := []) : View := Id.run do
  let exposed := fun (i : Input) => i.visibility == .«public»
  let inputs := ep.circuit.inputs
  let hidden := (inputs.filter (!exposed ·)).map (·.name)
  let mut env := hidden.map fun n => (n, [n])
  let mut lines : Array Line := #[]
  let mut ledger := #[]
  let mut conditions := #[]
  let mut success := []
  for arg in ep.callArguments do
    lines := lines.push ⟨s!"argument commitment {arg.name}", arg.span, [arg.name]⟩
  for input in inputs.filter exposed do
    lines := lines.push {label := s!"public input {input.name}", span := input.span}
  for (condition, i) in ep.circuit.constraints.zipIdx do
    let deps := dependencies env condition
    success := success ++ deps
    lines := lines.push ⟨"success requires", assertions[i]?.getD ep.circuit.span, deps⟩
    conditions := conditions.push (NativeExpression.reportJson condition)
  for out in ep.circuit.outputs do
    let result := traceResult env out.value
    for (predicate, names) in result.checks do
      let span := assertions[conditions.size]?.getD out.span
      lines := lines.push ⟨"success requires", span, names⟩
      conditions := conditions.push predicate
      success := success ++ names
    let deps := result.names
    lines := lines.push ⟨s!"public output {out.name}", out.span, deps⟩
    env := (out.name, deps) :: env
  for (effect, index) in ep.effects.zipIdx do
    let span := ep.effectSpans[index]?.getD ep.span
    let guard := ep.effectGuardAt index
    let control := guard.toList.flatMap (dependencies env)
    match Disclosure.describeEffect effect with
    | .proofConstraint _ predicate =>
      let deps := (control ++ dependencies env predicate).eraseDups
      success := success ++ deps
      lines := lines.push ⟨"success requires", span, deps⟩
      conditions := conditions.push (Json.mkObj [
        ("guard", toJson (guard.map NativeExpression.reportJson)),
        ("predicate", NativeExpression.reportJson predicate)])
    | .publicEffect kind _ _ sink operands reads =>
      if guard.isSome then lines := lines.push ⟨s!"guard {kind}", span, control⟩
      let parts := operands.flatMap (fields env)
      let deps := (control ++ parts.flatMap Prod.snd).eraseDups
      lines := lines.push ⟨kind, span, deps⟩
      for (role, origins) in parts do
        lines := lines.push ⟨s!"  {kind} {role}", span, origins⟩
      for read in reads do
        lines := lines.push ⟨s!"  {kind} read {read}", span, deps⟩
      env := reads.map (fun r => (r, deps)) ++ env
      ledger := ledger.push (Json.mkObj [("effect", toJson kind), ("sink", toJson sink),
        ("guard", toJson (guard.map NativeExpression.reportJson)),
        ("operands", toJson (operands.map publicOperand)), ("reads", toJson reads)])
  for out in ep.returns do
    lines := lines.push ⟨s!"return commitment {out.name}", out.span, dependencies env out.value⟩
  lines := lines.push ⟨"call succeeded", ep.span, success.eraseDups⟩
  let report := Json.mkObj [("name", toJson s!"{name}.{ep.name}"),
    ("publicInputs", toJson ((inputs.filter exposed).map (·.name))),
    ("committedArguments", toJson ep.callInputs),
    ("privateInputs", toJson (hidden.filter (!ep.callInputs.contains ·))),
    ("committedReturns", toJson (ep.returns.map publication)),
    ("publicValues", Json.mkObj [
      ("outputs", toJson (ep.circuit.outputs.map publication)),
      ("ledger", toJson ledger),
      ("successRequires", toJson conditions)])]
  return ⟨lines.toList, report⟩

end Noctium.PublicView
