import Noctium.Helpers.ProgramAnalysis
import Noctium.Helpers.Specialization.Session

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

def Internal.spendStep (span : SourceSpan) : SpecializeM Unit := do
  let state ← get
  if state.remainingSteps == 0 then liftM (resource span "specialization steps")
  set {state with remainingSteps := state.remainingSteps - 1}

def Internal.chargeExpanded (limits : Limits) (span : SourceSpan) (cost : Nat) : SpecializeM Unit := do
  let state ← get
  if cost > limits.maxExpandedNodes || state.expandedNodes > limits.maxExpandedNodes - cost then
    liftM (resource span "expanded nodes before substitution")
  set {state with expandedNodes := state.expandedNodes + cost}

def Internal.helperParameter (_span : SourceSpan) (name : String)
    (type : Types.CompositeType) : SpecializeM (Helpers.Parameter × Option (String × Types.CompositeType)) := do
  match type with
  | .scalar ty => pure (⟨name, ty⟩, none)
  | composite => pure (⟨name, .native⟩, some (name, composite))

def Internal.allocateHelper (scope : Nat) (span : SourceSpan) :
    SpecializeM (DeclarationId × String) := do
  let state ← get
  let mut ordinal := state.nextOrdinal
  let mut generatedName := s!"__noctium_generated_{scope}_{ordinal}"
  while state.usedNames.contains generatedName do
    ordinal := ordinal + 1
    generatedName := s!"__noctium_generated_{scope}_{ordinal}"
  if ordinal > 18446744073709551615 then
    liftM (resource span "generated declaration identity")
  let target : DeclarationId := ⟨scope, ordinal⟩
  if state.declarations.any (·.id == target) ||
      state.source.declarations.any (·.id == target) then
    liftM (fail span "Noctium generated helper identity collision")
  modify fun state => {state with nextOrdinal := ordinal + 1, usedNames := generatedName :: state.usedNames}
  pure (target, generatedName)

def Internal.State.compositeEnv (state : State) : Types.CompositeEnv :=
  {state.source.base.composites with structures := state.source.base.composites.structures ++ state.structures}

private def operandType (declaration : Declaration) (values : List (String × Helpers.ResultType))
    (value : Helpers.Term) : SpecializeM Helpers.ResultType := do
  let state ← get
  let program := {state.source.base with composites := state.compositeEnv, declarations := state.declarations}
  let info ← liftM (Helpers.infer program declaration.id.scope values declaration.span value)
  pure info.ty

/-- Remove only the outer alias chain for a primitive or explicit cast. Preserve
nominal element types inside the resulting vector, tuple or structure. -/
private def Internal.State.dealias (state : State) (type : Types.CompositeType) : Types.CompositeType × Nat :=
  go state.structures.length type 0
where
  go : Nat → Types.CompositeType → Nat → Types.CompositeType × Nat
    | 0, type, depth => (type, depth)
    | fuel + 1, type, depth =>
      match state.aliasValue? type with
      | none => (type, depth)
      | some next => go fuel next (depth + 1)

private def unwrap (depth : Nat) (value : Helpers.Term) : Helpers.Term :=
  depth.repeat (fun term => Helpers.Term.project term (.field "value")) value

def Internal.primitiveOperand (declaration : Declaration) (values : List (String × Helpers.ResultType))
    (value : Helpers.Term) : SpecializeM Helpers.Term := do
  let state ← get
  if state.source.nominalAliases.isEmpty then return value
  let .composite type ← operandType declaration values value | return value
  pure (unwrap (state.dealias type).2 value)

/-- Rebuild a checked aggregate in canonical order from a single bound operand.
Charge the expanded projection paths, including repeated vector elements. -/
private partial def castLeaves (limits : Limits) (span : SourceSpan) (value : Helpers.Term)
    (depth : Nat) (layout : Types.Layout) : SpecializeM (List Helpers.Term) := do
  let child (projection : Types.Projection) (layout : Types.Layout) :=
    castLeaves limits span (.project value projection) (depth + 1) layout
  match layout with
  | .unit => pure []
  | .tuple items => return (← items.zipIdx.mapM fun (item, i) => child (.tupleIndex i) item).flatten
  | .structure _ fields => return (← fields.mapM fun (name, item) => child (.field name) item).flatten
  | .vector length item => return (← (List.range length).mapM fun i => child (.vectorIndex i) item).flatten
  | .bytes length _ =>
    chargeExpanded limits span ((depth + 2) * length)
    pure ((List.range length).map fun i => .cast .native (.project value (.byteIndex i)))
  | .enumeration _ _ _ 0 _ _ =>
    chargeExpanded limits span (depth + 1)
    pure [.project value .enumTag]
  | .enumeration .. => liftM (fail span "nominal aggregate cast does not support enum payloads")
  | .scalar _ | .opaque _ | .curve _ =>
    chargeExpanded limits span depth
    pure [value]

/-- Compact treats tuples and vectors positionally. UInt widens only to UInt
here. Scalar conversion to Field is not an aggregate subtype conversion. -/
private partial def aggregateCastSubtype : Types.CompositeType → Types.CompositeType → Bool
  | .tuple left, .tuple right =>
    left.length == right.length && (left.zip right).all fun (a, b) => aggregateCastSubtype a b
  | .vector n left, .vector m right => n == m && aggregateCastSubtype left right
  | .vector n element, .tuple items => n == items.length && items.all (aggregateCastSubtype element)
  | .tuple items, .vector n element => n == items.length && items.all (aggregateCastSubtype · element)
  | .scalar (.uint left), .scalar (.uint right) => left ≤ right
  | left, right => left == right

def Internal.aggregateCast (limits : Limits) (declaration : Declaration)
    (values : List (String × Helpers.ResultType)) (target : Types.CompositeType)
    (value : Helpers.Term) : SpecializeM Helpers.Term := do
  let span := declaration.span
  let state ← get
  let .composite source ← operandType declaration values value
    | liftM (fail span "nominal aggregate cast requires an aggregate operand")
  if source == target then return value
  let (source, depth) := state.dealias source
  let value := unwrap depth value
  if source == target then return value
  let (underlying, _) := state.dealias target
  unless aggregateCastSubtype source underlying do
    liftM (fail span "nominal aggregate cast type mismatch")
  let scope := declaration.id.scope
  let key := (scope, source, target)
  if let some name := state.aliasConstructors.lookup key then return .call name [value]
  if state.declarations.length + state.activeDeclarations.length >= limits.maxSpecializations then
    liftM (resource span "specialization count")
  let checked ← liftM (Types.checkedLayout Types.defaultLimits state.compositeEnv source |>.mapError
    fun diagnostic => {span, message := diagnostic.message : Diagnostic})
  chargeExpanded limits span (2 + checked.expandedNodes)
  let leaves ← castLeaves limits span (.ref "source") 1 checked.value
  -- Bind even nontrivial arguments once, before any projection or reconstruction.
  let (id, name) ← allocateHelper scope span
  let constructor : Helpers.Declaration := {
    id, name, span, parameters := [⟨"source", .native⟩],
    compositeParameters := [("source", source)], result := .composite target,
    body := [.return (some (.composite target leaves))]}
  modify fun state => {state with
    declarations := constructor :: state.declarations,
    aliasConstructors := (key, name) :: state.aliasConstructors}
  pure (.call name [value])

end Noctium.Helpers.Specialization
