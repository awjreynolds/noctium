import Noctium.Semantics.PendingLedger
import Noctium.Testing.Changes
import Noctium.Testing.Check
import Noctium.Testing.Failure

namespace Noctium.Testing

private def inPair (ctx : EvalContext) : _root_.Bool := ctx.ownContractAddress.isSome

private def runEffect (ctx : EvalContext) (effect : Effect) (guards : List (Option (Expr .bool)))
    (env : EvalEnv) (state : LedgerState) : Except String (EvalEnv × LedgerState) := do
  if inPair ctx then
    let (env, state, _) ← runEffectsPendingLedger ctx [effect] guards env state
    return (env, state)
  runEffectsWithGuardsAndEnv ctx [effect] guards env state

def Entrypoint.evaluate (entry : Entrypoint) (ctx : EvalContext) (inputs : EvalEnv) (state : LedgerState) :
    Except String (EvalEnv × LedgerState × Array PendingCallClaim) := do
  if inPair ctx then
    let result ← entry.runPendingLedger ctx inputs state encodeIssue
    return (result.outputs, result.candidate, result.claims)
  let (outputs, after) ← entry.run ctx inputs state encodeIssue
  return (outputs, after, #[])

private def parentActive (ctx : EvalContext) (env : EvalEnv) : Expr .bool → _root_.Bool
  | .letE (source := .bool) _ parent _ => (parent.eval ctx env).toOption == some Bool.true
  | _ => Bool.false

/-- Returns the writes an explicit false `when` skipped along the path of an accepted call. -/
def Call.skippedWrites (call : Call) (ctx : EvalContext) (before : LedgerState) (outputs : EvalEnv)
    (sites : List (Nat × _root_.Bool)) : List String := Id.run do
  let some (last, _) := sites.getLast? | return []
  let mut env := outputs.take call.entry.circuit.outputs.length ++ call.inputs
  let mut state := before.resetCallEffects
  let mut notes := #[]
  for effect in call.entry.effects, span in call.entry.effectSpans, i in [:last + 1] do
    let condition := call.entry.effectGuardAt i
    if let (some nested, some target, some test) := (sites.lookup i, effect.writeTarget, condition) then
      if (!nested || parentActive ctx env test) && (test.eval ctx env).toOption == some Bool.false then
        notes := notes.push s!"Note: {call.entry.name}, line {span.line} skipped the write to {target} because 'when' was false. An 'assert' would refuse this call."
    if i == last then break
    let .ok (nextEnv, nextState) := runEffect ctx effect [condition] env state | break
    env := nextEnv
    state := nextState
  return notes.toList

def Call.failureSite (call : Call) (ctx : EvalContext) (before : LedgerState) :
    SourceSpan × Option Nat := Id.run do
  let «entry» := call.entry
  let .ok _ := Disclosure.entrypoint «entry» | return («entry».span, none)
  let .ok outputs := «entry».circuit.run ctx call.inputs | return («entry».circuit.span, none)
  if «entry».effects.length != «entry».effectSpans.length then return («entry».span, none)
  if !«entry».effectGuards.isEmpty && «entry».effectGuards.length != «entry».effects.length then
    return («entry».span, none)
  let mut env := outputs ++ call.inputs
  let mut state := before.resetCallEffects
  for effect in «entry».effects, span in «entry».effectSpans, i in [0:«entry».effects.length] do
    let guards := «entry».effectGuards[i]?.toList
    match runEffect ctx effect guards env state with
    | .error _ => return (span, some i)
    | .ok (nextEnv, nextState) =>
      env := nextEnv
      state := nextState
  return («entry».span, none)

/-- Evaluates only bindings available without a witness before the failing effect. -/
def Call.publicBefore (call : Call) (ctx : EvalContext) (before : LedgerState) (index : Nat) : EvalEnv := Id.run do
  let circuit := call.entry.circuit
  let .ok origins := Disclosure.inputEnvironment circuit | return []
  let inputs := call.inputs.filter fun (name, _) => origins.lookup name == some []
  let outputs := circuit.outputs.filterMap fun output => do
    let value ← (output.value.eval ctx inputs).toOption
    return (output.name, Value.pack output.ty value)
  let mut env := outputs ++ inputs
  let mut state := before.resetCallEffects
  for effect in call.entry.effects.take index, i in [:index] do
    if effect matches .require _ then continue
    let guards := call.entry.effectGuards[i]?.toList
    let .ok (nextEnv, nextState) := runEffect ctx effect guards env state | break
    env := nextEnv
    state := nextState
  return env

def Call.failureSpan (call : Call) (ctx : EvalContext) (before : LedgerState) : SourceSpan :=
  (call.failureSite ctx before).1

private def refusalField (kind : String) (effect : Effect) : Option String :=
  match kind, effect with
  | "duplicateKey", .requireAbsent name .. | "missingKey", .readMap name ..
  | "emptyList", .listHead name .. | "counterUnderflow", .counterAdjust name _ Bool.true _ => some name
  | "wrongCaller", .requireContractCaller _ => some "caller"
  | _, _ => none

def Call.refusalSite (call : Call) (ctx : EvalContext) (before : LedgerState)
    (kind : String) : Option Lean.Json := do
  let i ← (call.failureSite ctx before).2
  let field ← refusalField kind (← call.entry.effects[i]?)
  let number := ((call.entry.effects.take i).filterMap (refusalField kind)).length + 1
  return Lean.Json.mkObj [("field", .str field), ("number", Lean.toJson number)]

def Call.refusalFields (call : Call) (ctx : EvalContext) (before : LedgerState) (code : FailureCode) :
    Option (List (String × Lean.Json)) := do
  if code == .invalidPoint then return [("invalidPoint", .bool Bool.true)]
  let some kind := code.preparation | return []
  return [("preparationRefusal", .str kind), ("refusalSite", ← call.refusalSite ctx before kind)]

private def valueJson : Value → Except String Lean.Json
  | .native n | .uint _ n => pure (Lean.toJson (toString n))
  | .bool b => pure (Lean.toJson b)
  | .bytes _ bs => pure (Lean.Json.mkObj [("kind", .str "bytes"), ("values", Lean.toJson bs)])
  | .opaqueString text =>
    pure (Lean.Json.mkObj [("kind", .str "opaqueString"), ("value", .str text)])
  | value => Native.pointJson value

def valuesJson (values : EvalEnv) : Except String Lean.Json := do
  unless uniqueNames (values.map Prod.fst) do throw "duplicate replay field"
  return Lean.Json.mkObj (← values.mapM fun (name, value) => do pure (name, ← valueJson value))

/-- Returns the constructor arguments as the runner takes them, with every text as a plain string. -/
def argumentsJson (values : EvalEnv) : Except String Lean.Json := do
  let mut fields ← valuesJson values
  for (name, value) in values do
    if let .opaqueString text := value then fields := fields.setObjVal! name (.str text)
  return fields

mutual
private def treeJson : LedgerValue → Except String Lean.Json
  | .null => pure .null
  | .scalar value => valueJson value
  | .map entries => do
    return Lean.toJson (← entriesJson entries)
  | .composite _ fields => do return Lean.toJson (← fields.mapM valueJson)
  | .list items => do return Lean.toJson (← items.mapM (List.mapM valueJson))
  | _ => throw "unsupported native replay: MerkleTree"

termination_by value => sizeOf value

private def entriesJson : List (Value × LedgerValue) → Except String (List Lean.Json)
  | [] => pure []
  | (key, child) :: rest => do
    return Lean.Json.arr #[← valueJson key, ← treeJson child] :: (← entriesJson rest)
termination_by entries => sizeOf entries
decreasing_by all_goals simp_wf <;> omega
end

def stateJson (state : LedgerState) : Except String Lean.Json := do
  unless state == state.resetCallEffects do throw "unsupported native replay: call effects"
  let maps := state.maps.map fun (name, entries) =>
    (name, LedgerValue.map (entries.map fun (k, v) => (k, .scalar v)))
  let roots := maps ++ state.trees
  unless uniqueNames (state.cells.map Prod.fst ++ roots.map Prod.fst) do throw "duplicate state field"
  let mut result ← valuesJson state.cells
  for (name, root) in roots do
    result := result.setObjVal! name (← treeJson root)
  return result


private def Call.duplicateStates (call : Call) (ctx : EvalContext) (before : LedgerState)
    (fields : List StateDecl) : List (Nat × Option (String × LedgerState)) := Id.run do
  unless call.entry.effects.any (fun effect => effect matches .requireAbsent ..) do return []
  let .ok outputs := call.entry.circuit.run ctx call.inputs | return []
  let mut env := outputs ++ call.inputs
  let mut current := before.resetCallEffects
  let mut trials := []
  for effect in call.entry.effects, i in [:call.entry.effects.length] do
    if let .requireAbsent name keyTy key := effect then
      if let some guard := call.entry.effectGuards[i]?.join then
        if let .ok Bool.false := guard.eval ctx env then
          trials := (i, none) :: trials
          continue
      let some field := fields.find? (·.name == name) | continue
      let .map _ valueTy := field.kind | continue
      let .ok value := defaultValue valueTy | continue
      let .ok raw := key.eval ctx env | continue
      let some entries := before.maps.lookup name | continue
      let k := Value.pack keyTy raw
      if (entries.lookup k).isNone then
        let maps := updateAssoc name ((k, value) :: entries) before.maps
        let start := { before with maps }
        if (call.failureSite ctx start).2 == some i then
          trials := (i, some (name, start)) :: trials
    let guards := call.entry.effectGuards[i]?.toList
    let .ok (nextEnv, nextState) := runEffect ctx effect guards env current | break
    env := nextEnv
    current := nextState
  return trials.reverse

structure Trial where
  names : List String
  inputs : EvalEnv
  start : LedgerState
  field : Option String := none
  mark : Option String := none

def Call.asTrial (call : Call) (start : LedgerState) : Trial := { names := [], inputs := call.inputs, start }

def Call.trials (call : Call) (before : LedgerState) (duplicates : List (String × LedgerState) := [])
    (refusals : List LedgerState := []) : List Trial :=
  let given := (changedInputs call.inputs).map fun (names, inputs) => { names, inputs, start := before : Trial }
  let states := (changedStates before).filter (·.2 != before)
  let starts := ([], call.inputs) :: (call.inputs.map fun (changed, _) =>
    ([changed], call.inputs.map fun (name, value) =>
      (name, if name == changed then least value else value))).filter (·.2 != call.inputs)
  let stored := states.flatMap fun (field, start) =>
    starts.map fun (names, inputs) => { names, inputs, start, field := some field : Trial }
  let probe := fun (mark field : String) (start : LedgerState) =>
    { call.asTrial start with field := some field, mark := some mark }
  duplicates.map (fun (field, start) => probe "duplicate" field start) ++
    refusals.map (fun start => probe "refusalStart" (changedFields before start) start) ++ given ++ stored

abbrev Evaluated := EvalEnv × LedgerState × Array PendingCallClaim

def Trial.json (trial : Trial) (result : Except String Evaluated)
    (refusal : List (String × Lean.Json) := []) : Except String Lean.Json := do
  let (outputs, after, _) := result.toOption.getD ([], trial.start, #[])
  let refused : Lean.Json := match result with
    | .ok _ => .bool Bool.false
    | .error reason => (classify reason).code.changed
  return Lean.Json.mkObj ([
    ("names", Lean.toJson trial.names), ("state", Lean.toJson trial.field),
    ("inputs", ← valuesJson trial.inputs), ("before", ← stateJson trial.start),
    ("after", ← stateJson after), ("outputs", ← valuesJson outputs), ("refused", refused)] ++
    trial.mark.toList.map (fun mark => (mark, .bool Bool.true)) ++ refusal)

def Trial.judge (trial : Trial) («entry» : Entrypoint) (ctx : EvalContext) (session : Hash.Session) :
    IO (Lean.Json × Array PendingCallClaim) := do
  let (result, refusal) ← Hash.resolve session fun table => do
    let ctx := Hash.supply ctx table
    let result ← Hash.capture do
      Native.validatePoints ctx trial.inputs
      Entrypoint.evaluate «entry» ctx trial.inputs trial.start
    let refusal := match result with
      | .ok _ => none
      | .error reason => Call.refusalFields ⟨«entry», trial.inputs⟩ ctx trial.start (classify reason).code
    return (result, refusal.getD [])
  return (← IO.ofExcept (trial.json result refusal), (result.toOption.map (·.2.2)).getD #[])

def Call.changes (call : Call) (ctx : EvalContext) (before : LedgerState) (fields : List StateDecl)
    (sample : Option (List LedgerState)) (session : Hash.Session) : IO (DuplicateChecks × List Lean.Json) := do
  let isolated := call.duplicateStates ctx before fields
  let mut number := 0
  let mut checks := []
  for (effect, i) in call.entry.effects.zipIdx do
    if let .requireAbsent field .. := effect then
      number := number + 1
      match isolated.lookup i with
      | some none => pure ()
      | trial => checks := (number, field, trial.isSome) :: checks
  let some refusals := sample | return (checks.reverse, [])
  let trials := call.trials before (isolated.filterMap Prod.snd) refusals
  return (checks.reverse, ← trials.mapM fun trial => Prod.fst <$> trial.judge call.entry ctx session)

end Noctium.Testing
