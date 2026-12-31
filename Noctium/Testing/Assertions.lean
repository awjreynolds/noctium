import Noctium.Testing.Trials
import Noctium.Testing.Metadata

namespace Noctium.Testing.Assertions

abbrev Labels := List (String × String × String × Nat × Nat)

open Lean in
initialize labels : EnvExtension Labels ← registerEnvExtension (pure [])

open Lean in
elab "noctiumAssertSites%" : term => do
  let term : Term := quote (labels.getState (← getEnv))
  Elab.Term.elabTerm term (some (mkConst ``Labels))

def register (operation : String) (sites : List RuleLocation) : Lean.Elab.Command.CommandElabM Unit := do
  let rows := sites.map fun (_, message, file, line, column) => (operation, message, file, line, column)
  Lean.modifyEnv fun env => labels.modifyState env (· ++ rows)

private def matchesSite (span : SourceSpan) (site : RuleLocation) : _root_.Bool :=
  let (_, _, file, line, column) := site
  span == ⟨file, line, column⟩

private def assertion : Effect → _root_.Bool
  | .require .. | .requireAbsent .. => Bool.true
  | _ => Bool.false

private def without (call : Call) (ctx : EvalContext) (before : LedgerState)
    (sites : List RuleLocation) : Option (SourceSpan × Call) := do
  let op := call.entry
  if let some rule := call.failedRule ctx sites then
    let removed := (sites.filter (matchesSite rule.span)).map Prod.fst
    let constraints := op.circuit.constraints.zipIdx.map fun (condition, i) =>
      if removed.contains i then Expr.bool Bool.true else condition
    return (rule.span, { call with entry := { op with circuit := { op.circuit with constraints } } })
  let (span, some i) := call.failureSite ctx before | none
  guard (op.effects[i]?.any assertion)
  let effects := op.effects.zipIdx.map fun (effect, j) =>
    if op.effectSpans[j]? == some span && assertion effect
    then Effect.require (.bool Bool.true) else effect
  return (span, { call with entry := { op with effects } })

private def replacement (code : FailureCode) : Option String :=
  match code with
  | .guardFailed | .constraint | .expressionAssertion | .duplicateKey => some "assert"
  | .missingKey => some "missing key"
  | .castRange => some "cast"
  | .subtraction => some "subtraction"
  | .invalidPoint => some "invalid point"
  | _ => code.preparation

private def record (span : SourceSpan) (result : Except String α) (wanted : Option String)
    (message : FailureCode → Option String) : Check Unit := do
  let outcome := match result with
    | .ok _ => Removal.accepted
    | .error reason => Id.run do
      let code := (classify reason).code
      let some why := replacement code | return Removal.unknown
      let actual := message code <|> code.preparation
      return Removal.refused why (wanted.isSome && wanted != actual)
  modify fun state => { state with removals := (span, outcome) :: state.removals }

def checkCall (call : Call) (ctx : EvalContext) (before : LedgerState) (sites : List RuleLocation)
    (wanted : Option String) (message : Call → FailureCode → Option String) : Check Unit := do
  let ctx := { ctx with reportUnsupported := encodeIssue }
  let some (span, changed) := without call ctx before sites | return
  let result ← liftM (Hash.capture (Entrypoint.evaluate changed.entry ctx changed.inputs before))
  record span result wanted (message changed)

def checkDeployment (contract : Contract) (ctx : EvalContext) (args : EvalEnv)
    (sites : List RuleLocation) : Check Unit := do
  let some ctor := contract.constructor | return
  let run := fun actions => Metadata.deploy { ctor with actions } ctx args contract.state encodeIssue
  for (i, _, file, line, column) in sites do
    if (run (ctor.actions.take i)).isOk then
      if let .error reason := run (ctor.actions.take (i + 1)) then
        if (classify reason).code == .guardFailed then
          let span : SourceSpan := ⟨file, line, column⟩
          let removed := (sites.filter (matchesSite span)).map Prod.fst
          let actions := ctor.actions.zipIdx.filterMap fun (action, j) =>
            if removed.contains j then none else some action
          record span (← liftM (Hash.capture (run actions))) none (fun _ => none)
          return

def report (all : Labels) (results : List (SourceSpan × Removal)) : IO Unit := do
  let mut seen := []
  for (operation, message, file, line, column) in all do
    let span : SourceSpan := ⟨file, line, column⟩
    if seen.contains span then continue
    seen := span :: seen
    let trials := (results.filter (·.1 == span)).map Prod.snd
    if trials.contains .accepted then continue
    let site := s!"{operation} {repr message} at {file}:{line}:{column}"
    if trials.contains .unknown then
      IO.println s!"Assert not judged: {site}. Removal stopped evaluation."
      continue
    let noticed := trials.any fun trial => trial matches .refused _ Bool.true
    let reasons := (trials.filterMap fun
      | .refused why _ => some why
      | _ => none).eraseDups
    let detail := if reasons.isEmpty then "No call failed here."
      else "Without this assert, still refused by " ++ String.intercalate ", " reasons ++ "."
    let verdict := if noticed then "noticed only by message" else "unnoticed"
    IO.println s!"Assert {verdict}: {site}. {detail}"

end Noctium.Testing.Assertions
