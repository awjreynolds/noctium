import Noctium.Testing.Trials

namespace Noctium.Testing

open Lean in
elab "noctiumTestSite%" : term => do
  let pos := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
  return mkStrLit s!"{← getFileName}:{pos.line}:{pos.column + 1}"

private def hexBytes (bytes : List Nat) : String :=
  String.join (bytes.map fun byte => String.ofList (Nat.toDigits 16 (256 + byte)).tail)

private def shown : Value → String
  | .uint _ n | .native n | .jubjubScalar n => toString n
  | .bool b => toString b
  | .bytes _ bytes | .opaqueBytes bytes =>
    if bytes.length ≤ 32 then "0x" ++ hexBytes bytes
    else s!"0x{hexBytes (bytes.take 8)}…{hexBytes (bytes.drop (bytes.length - 8))} ({bytes.length} bytes)"
  | .opaqueString text => quoteText text
  | _ => "<value>"

private def operand (ctx : EvalContext) (env : EvalEnv) (expr : Expr ty) : String :=
  match expr.eval ctx env with
  | .ok value => shown (Value.pack ty value)
  | .error reason => match reason.splitOn "'" with
    | ["missing value ", name, ""] => s!"{name} (private)"
    | _ => "<unavailable>"

private def comparison (ctx : EvalContext) (env : EvalEnv) : Expr .bool → Option String
  | .ult left right => some s!"{operand ctx env left} < {operand ctx env right}"
  | .eq (.ult right left) (.bool false) => some s!"{operand ctx env left} <= {operand ctx env right}"
  | .eq left right => some s!"{operand ctx env left} == {operand ctx env right}"
  | .letE (source := ty) name value body =>
    let bound := (value.eval ctx env).toOption.map fun v => (name, Value.pack ty v)
    comparison ctx (bound.toList ++ env) body
  | _ => none

private def readKey (ctx : EvalContext) (env : EvalEnv) (failure : EvaluationFailure) (effect : Effect) :
    Option String := do
  let path := fun (keys : List PathKey) => String.join (keys.map fun
    | .mk _ expr => s!"[{operand ctx env expr}]")
  match effect with
  | .readMap name _ _ _ key =>
    guard (failure.code == .missingKey)
    return s!"{name}[{operand ctx env key}]"
  | .readPath name _ keys _ | .readCompositePath name _ keys .. =>
    guard (failure.detail == s!"missing or non-scalar nested map value '{name}'" ||
      failure.detail == s!"missing or non-composite nested map value '{name}'")
    return name ++ path keys
  | .readRecordMap name _ _ fields keys | .readRecordMapComposite name _ _ fields _ keys =>
    guard (failure.detail == s!"missing record Map key in '{name}'")
    let parts := fields.map fun | .mk _ expr => operand ctx env expr
    return s!"{name}{path keys}[fields({String.intercalate ", " parts})]"
  | _ => none

def Call.diagnostic (call : Call) (ctx : EvalContext) (before : LedgerState) (testSite message : String)
    (failure : EvaluationFailure) (rule : Option FailedRule) (span : SourceSpan) (index : Option Nat) :
    Option String := do
  guard (!testSite.isEmpty)
  let site := s!"{span.file}:{span.line}:{span.column}"
  let action := s!"{call.publicAction} at {testSite}"
  let headline := (message.splitOn "\n").headD ""
  let env := call.publicBefore ctx before (index.getD 0)
  let effect := index.bind (call.entry.effects[·]?)
  if let some key := effect.bind (readKey ctx env failure) then
    return s!"{headline}\n  {action}, read {key} at {site}\nhelp: Key absent. Check membership with 'member' and guard the read with 'when'."
  let condition ← match rule, effect with
    | some failed, _ => pure failed.condition
    | _, some (.require condition) => do
      guard (failure.code == .guardFailed)
      pure condition
    | _, _ => none
  if let some check := comparison ctx env condition then
    return s!"{headline}\n  {action}\n  expected {check} at {site}"
  let detail := match condition with
    | .ref _ => s!", check {operand ctx env condition}"
    | _ => ""
  return s!"{message}\n  {call.publicAction} at {site} (called from {testSite}{detail})"

end Noctium.Testing
