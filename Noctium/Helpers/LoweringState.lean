import Noctium.Helpers.LoweredValues

namespace Noctium.Helpers

open Noctium.Helpers.Internal

abbrev Internal.LowerEnv := List (String × Lowered)
private structure LocalBinding where
  name : String
  value : Scalar
  creationGuard : Expr .bool
  deriving Repr

structure WitnessCallBinding where
  ordinal : Nat
  site : String
  name : String
  path : List DeclarationId
  result : ResultType
  inputs : List String
  effectCount : Nat := 0
  guard : Expr .bool := .bool true
  guarded : Bool := false
  deriving Repr

structure SourceCheck where
  span : SourceSpan
  predicate : Expr .bool
  assertion : Bool := true
  deriving Repr

inductive WitnessStep where
  | request (binding : WitnessCallBinding) (arguments : List (String × Scalar)) (key : Option String)
  | check (condition : Expr .bool) (message : String)
  deriving Repr

structure HostedCircuit where
  sourceChecks : List SourceCheck := []
  circuit : Circuit
  calls : List WitnessCallBinding
  steps : List WitnessStep := []
  rules : List (Nat × String × SourceSpan) := []
  deriving Repr

def Internal.unitConstraints : Expr .bool → List (Expr .bool)
  | .bool true => []
  | .assertE condition body => condition :: unitConstraints body
  | .letE name value body =>
    match unitConstraints body with
    | [] => [.letE name value (.bool true)]
    | checks => checks.map (.letE name value ·)
  | value => [.letE "$unit" value (.bool true)]

def Internal.assertBody (body condition : Lowered) (check : Expr .bool)
    (message : Option String) (source : Term) (direct : Bool) : Lowered := Id.run do
  if let .composite _ := body.ty then
    let rule := if direct then check else Expr.eq check (.bool true)
    let named := match message, source with
      | some text, .at span _ => [(body.constraints.length, text, span)]
      | _, _ => []
    return {body with
      ruleTails := named ++ body.ruleTails
      constraints := condition.constraints ++ [rule] ++ body.constraints}
  let mut rules := body.ruleTails
  if let (.unit, some text, .at span _, ⟨.bool, rest⟩) := (body.ty, message, source, body.scalar) then
    rules := ((unitConstraints rest).length, text, span) :: rules
  return {body with
    scalar := ⟨body.scalar.ty, .assertE check body.scalar.value⟩
    ruleTails := rules
    constraints := condition.constraints ++ body.constraints}

structure Internal.LowerState where
  sourceChecks : List SourceCheck := []
  next : Nat := 0
  reserved : List String := []
  types : TypeEnv := []
  witnessInputs : List Input := []
  privateOrigins : List (String × PrivateOriginKind) := []
  witnessCalls : List WitnessCallBinding := []
  recordSteps : Bool := false
  reversedSteps : List WitnessStep := []
  witnessConstraints : List (Expr .bool) := []
  scalarOutputs : List String := []
  ledgerMode : Bool := false
  ledgerEffects : List Effect := []
  ledgerGuards : List (Option (Expr .bool)) := []
  ledgerSpans : List SourceSpan := []
  allowGuardedWitnesses : Bool := false
  guard : Expr .bool := .bool true
  guardActive : Bool := false
  localBindings : List LocalBinding := []
  callPath : List DeclarationId := []
  remaining : Nat
  copied : Nat := 0
  copyLimit : Nat := 2048
  deriving Inhabited

abbrev Internal.LowerM := StateT LowerState (Except Diagnostic)

def Internal.spendLower (span : SourceSpan) : LowerM Unit := do
  let state ← get
  if state.remaining == 0 then liftM (resource span "lowering steps")
  set {state with remaining := state.remaining - 1}

/-- Returns the value of `name`, with its assertions while all such copies stay within the limit. -/
def Internal.readName (env : LowerEnv) (span : SourceSpan) (name : String) : LowerM Lowered := do
  let some value := env.lookup name | liftM (fail span s!"unbound helper value '{name}'")
  modify fun state => {state with copied := state.copied + value.constraints.length}
  let state ← get
  pure (if state.copied ≤ state.copyLimit then value else {value with constraints := []})

/-- Returns the result of `lower`, without any copied assertion when they pass the limit. -/
def Internal.lowerFitting {α : Type} (lower : LowerM α) (state : LowerState) :
    Except Diagnostic (α × LowerState) := do
  let result ← lower.run state
  if result.2.copied ≤ state.copyLimit then pure result
  else lower.run {state with copyLimit := 0}

def Internal.fresh : LowerM String := do
  let state ← get
  let start := state.next
  let reserved := state.reserved
  let some n := (List.range (reserved.length + 1)).map (· + start) |>.find?
    (fun n => !reserved.contains s!"$helper{n}")
    | liftM (fail {} "helper fresh binding exhaustion")
  set {state with next := n + 1}
  pure s!"$helper{n}"

def Internal.freshTyped (type : Ty) : LowerM String := do
  let name ← fresh
  modify fun state => {state with types := (name, type) :: state.types}
  pure name

def Internal.recordLocal (name : String) (value : Scalar) : LowerM Unit := do
  modify fun state => {state with localBindings := {
    name, value, creationGuard := state.guard} :: state.localBindings}

private def closeBindings (types : TypeEnv) (bindings : List LocalBinding)
    (value : Expr ty) : Expr ty :=
  bindings.foldl (fun body binding =>
    match binding.value with
    | ⟨_, source⟩ =>
      let unused := !expressionUsesName binding.name body
      if unused && expressionIsTotal types source &&
          expressionIsTotal types binding.creationGuard then body
      else Expr.letE binding.name
        (GuardedExpression.totalize binding.creationGuard source) body) value

def Internal.closeGuard (types : TypeEnv) (guard : Expr .bool)
    (bindings : List LocalBinding) : Expr .bool := closeBindings types bindings guard

def Internal.closedScalar (state : LowerState) (value : Scalar) : Scalar :=
  ⟨value.ty, closeBindings state.types state.localBindings value.value⟩

def Internal.recordRule (condition : Expr .bool) (message : String) : LowerM Unit := do
  let state ← get
  unless state.recordSteps do return
  let checked := closeGuard state.types (.select state.guard condition (.bool true)) state.localBindings
  modify fun s => {s with reversedSteps := .check checked message :: s.reversedSteps}

private def closeExpression (types : TypeEnv) (bindings : List LocalBinding)
    (value : Expr ty) : Expr ty := closeBindings types bindings value

private def closeLedgerEffect (types : TypeEnv) (bindings : List LocalBinding) : Effect → Effect
  | .require condition => .require (closeExpression types bindings condition)
  | .writeCell state ty value => .writeCell state ty (closeExpression types bindings value)
  | .emitEvent kind payload => .emitEvent kind (closeExpression types bindings payload)
  | .claimContractCall address entryPointHash commitment =>
      .claimContractCall (closeExpression types bindings address)
        (closeExpression types bindings entryPointHash) (closeExpression types bindings commitment)
  | .claimShielded kind digest => .claimShielded kind (closeExpression types bindings digest)
  | .readMap state destination keyTy valueTy key =>
      .readMap state destination keyTy valueTy (closeExpression types bindings key)
  | .readMember state destination keyTy valueTy key =>
      .readMember state destination keyTy valueTy (closeExpression types bindings key)
  | .writeMap state keyTy valueTy key value =>
      .writeMap state keyTy valueTy (closeExpression types bindings key) (closeExpression types bindings value)
  | effect => effect

def Internal.appendLedgerEffect (span : SourceSpan) (effect : Effect) : LowerM Unit := do
  let state ← get
  let guard := if state.guardActive then
    some (closeGuard state.types state.guard state.localBindings) else none
  modify fun state => {state with
    ledgerEffects := state.ledgerEffects ++ [closeLedgerEffect state.types state.localBindings effect]
    ledgerGuards := state.ledgerGuards ++ [guard]
    ledgerSpans := state.ledgerSpans ++ [span]}

def Internal.recordCheck (span : SourceSpan) (predicate : Expr .bool)
    (assertion : Bool := true) : LowerM Unit := do
  let state ← get
  if state.ledgerMode then
    appendLedgerEffect span (.require predicate)
  else
    let checked := if state.guardActive then Expr.select state.guard predicate (.bool true) else predicate
    let closed := state.localBindings.foldl (fun body binding =>
      if expressionUsesName binding.name body then
        Expr.letE binding.name binding.value.value body
      else body) checked
    modify fun s => {s with sourceChecks := {span, predicate := closed, assertion} :: s.sourceChecks}

def Internal.appendLedgerConstraints (span : SourceSpan) (conditions : List (Expr .bool)) : LowerM Unit := do
  for condition in conditions do
    appendLedgerEffect span (.require condition)

/-- Retain strict term evaluation even when a Unit result discards its value. -/
def Internal.evaluateLedgerTerm (span : SourceSpan) (value : Lowered) : LowerM Unit := do
  appendLedgerConstraints span value.constraints
  let types := (← get).types
  let values := if (components value).isEmpty then [value.scalar] else components value
  for component in values do
    unless expressionIsTotal types component.value do
      let name ← fresh
      appendLedgerEffect span (.require (.letE name component.value (.bool true)))

private def andGuard (left right : Expr .bool) : Expr .bool := .boolAnd left right

def Internal.guardedBranch (guard condition : Expr .bool) (active : Bool) : Expr .bool :=
  andGuard guard (if active then condition else .eq condition (.bool false))

structure Internal.ProjectionLowering where
  selectedType : Types.CompositeType
  values : List Scalar
  parentConstraints : List (Expr .bool)
  projectionConstraints : List (Expr .bool)

private instance : Nonempty ProjectionLowering := ⟨{
  selectedType := .scalar .bool,
  values := [],
  parentConstraints := [],
  projectionConstraints := []
}⟩

def Internal.liftD (value : Except Diagnostic α) : LowerM α := liftM value

def Internal.scalarEquality : {ty : Ty} → Expr ty → Expr ty → LowerM (Expr .bool)
  | .bytes length, left, right => do
    unless bytesChunkCount length ≤ nativeOperandLimit do
      liftD (resource {} "byte equality operand count")
    let equalities := (List.range (bytesChunkCount length)).map fun chunk =>
      Expr.eq (Expr.bytesField left chunk) (Expr.bytesField right chunk)
    match equalities with
    | [] => do
      let leftName ← fresh
      let rightName ← fresh
      pure (Expr.letE leftName left (Expr.letE rightName right (.bool true)))
    | first :: rest =>
      pure (rest.foldl (fun accumulated next =>
        Expr.select accumulated next (.bool false)) first)
  | _, left, right => pure (.eq left right)

def Internal.assertionSite (fallback : SourceSpan) : Term → SourceSpan
  | .at span _ => span
  | _ => fallback

def Internal.finishTerm (span : SourceSpan) (term : Term) (value : Lowered) : LowerM Lowered := do
    if (← get).ledgerMode then
      evaluateLedgerTerm span value
      pure {value with constraints := []}
    else
      match term with
      | .binary .sub .. | .cast .. | .castNominalUInt .. =>
        recordCheck span (.letE "$arithmetic" value.scalar.value (.bool true)) false
      | _ => pure ()
      pure value

end Noctium.Helpers
