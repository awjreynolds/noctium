import Noctium.Helpers.ResultTypes

namespace Noctium.Helpers

open Noctium.Helpers.Internal

def Internal.checkedComposite (program : Program) (span : SourceSpan)
    (type : Types.CompositeType) : Except Diagnostic Types.CompiledType :=
  match Types.compileType program.composites type with
  | .ok compiled => pure compiled
  | .error diagnostic => fail (if diagnostic.span.file.isEmpty then span else diagnostic.span) diagnostic.message

/-- Select a child type using the same checked layout as projection lowering. -/
def projectedType (composites : Types.CompositeEnv) (span : SourceSpan)
    (parent : Types.CompositeType) (projection : Types.Projection) : Except Diagnostic Types.CompositeType := do
  discard (checkedComposite {composites} span parent)
  match parent, projection with
  | .tuple items, .tupleIndex index =>
    match items[index]? with
    | some type => pure type
    | none => fail span "aggregate tuple projection out of bounds"
  | .structure id, .field name =>
    match composites.structures.find? (·.id == id) with
    | none => fail span s!"unknown aggregate struct '{id}'"
    | some declaration =>
      match declaration.fields.find? (·.name == name) with
      | some field => pure field.type
      | none => fail span s!"unknown aggregate struct field '{name}'"
  | .vector length type, .vectorIndex index =>
    if index < length then pure type else fail span "aggregate vector projection out of bounds"
  | .bytes length, .byteIndex index =>
    if index < length then pure (.scalar (.uint 255)) else fail span "aggregate byte projection out of bounds"
  | .enumeration id, .enumField variant name =>
    match composites.enumerations.find? (·.id == id) with
    | none => fail span s!"unknown aggregate enum '{id}'"
    | some declaration =>
      match declaration.variants.find? (·.name == variant) with
      | none => fail span s!"unknown aggregate enum variant '{variant}'"
      | some selected =>
        match selected.fields.find? (·.name == name) with
        | some field => pure field.type
        | none => fail span s!"unknown aggregate enum field '{name}'"
  | .enumeration _, .enumTag => pure (.scalar .native)
  | _, _ => fail span "aggregate projection kind/type mismatch"

def Internal.validateResultType (program : Program) (span : SourceSpan) : ResultType → Except Diagnostic Unit
  | .unit => pure ()
  | .scalar type => do
    liftError span (type.validate Capabilities.crypto)
  | .composite type => discard (checkedComposite program span type)

partial def sourceLeafTypes : Types.Layout → List Ty
  | .unit => []
  | .scalar .nativeField => [.native]
  | .scalar .booleanField => [.bool]
  | .scalar (.boundedUnsignedField maximum) => [.uint maximum]
  | .scalar (.enumTagField _) => [.native]
  | .scalar .byteField => [.native]
  | .curve type | .opaque type => [type]
  | .tuple items => items.flatMap sourceLeafTypes
  | .structure _ fields => fields.flatMap (sourceLeafTypes ∘ Prod.snd)
  | .vector length element => (List.range length).flatMap fun _ => sourceLeafTypes element
  | .bytes length _ => List.replicate length .native
  | .enumeration _ _ _ payloadLeaves _ _ => .native :: List.replicate payloadLeaves .native

/-- The common checked layout preserves both operands' canonical leaf order. -/
def checkedAggregateEquality (program : Program) (span : SourceSpan)
    (left right : Types.CompositeType) : Except Diagnostic Types.CompiledType := do
  let some common := left.leastUpperBound? right
    | fail span "helper equality requires compatible checked aggregate types"
  checkedComposite program span common

partial def sourceLeafPaths : Types.Layout → String → List String
  | .unit, _ => []
  | .scalar _, path | .opaque _, path => [path]
  | .curve type, path => (List.range type.nativeCallFieldCount).map fun index =>
      path ++ s!".$curve{index}"
  | .tuple items, path => items.zipIdx.flatMap fun (item, index) =>
      sourceLeafPaths item (path ++ s!".{index}")
  | .structure _ fields, path => fields.flatMap fun (name, item) =>
      sourceLeafPaths item (path ++ s!".{name}")
  | .vector length element, path => (List.range length).flatMap fun index =>
      sourceLeafPaths element (path ++ s!".{index}")
  | .bytes length _, path => (List.range length).map fun index => path ++ s!".{index}"
  | .enumeration _ _ _ payloadLeaves _ _, path =>
      (path ++ ".$tag") :: ((List.range payloadLeaves).map fun index => path ++ s!".$payload{index}")

/-- Logical field types corresponding to the Native slots of a checked call
view. Bytes expand to UInt8 values, while curve values expand to Native limbs. -/
partial def callViewLeafTypes : Types.Layout → List Ty
  | .unit => []
  | .scalar .nativeField => [.native]
  | .scalar .booleanField => [.bool]
  | .scalar (.boundedUnsignedField maximum) | .scalar (.enumTagField maximum) => [.uint maximum]
  | .scalar .byteField => [.uint 255]
  | .curve type => List.replicate type.nativeCallFieldCount .native
  | .opaque type => [type]
  | .tuple items => items.flatMap callViewLeafTypes
  | .structure _ fields => fields.flatMap (callViewLeafTypes ∘ Prod.snd)
  | .vector length element => (List.replicate length (callViewLeafTypes element)).flatten
  | .bytes length _ => List.replicate length (.uint 255)
  | .enumeration _ _ maximum payloadLeaves _ _ => .uint maximum :: List.replicate payloadLeaves .native

def Internal.aggregateInputName (root component : String) : String :=
  if component.isEmpty then root else root ++ component

def Internal.aggregateInputs (program : Program) (entry : Export) : Except Diagnostic (List Input) := do
  let mut inputs := entry.inputs
  for input in entry.compositeInputs do
    let compiled ← checkedComposite program input.span input.type
    let names := sourceLeafPaths compiled.checked.value ""
    unless names.length == compiled.checked.expandedLeaves do
      fail input.span "aggregate source input path count mismatch"
    inputs := inputs ++ (names.map fun path => {
      name := aggregateInputName input.name path, ty := .native,
      visibility := input.visibility, span := input.span : Input})
  pure inputs

def projectionSlice (layout : Types.Layout) (projection : Types.Projection) :
    Except String (Nat × Nat) := do
  match layout, projection with
  | .tuple items, .tupleIndex index =>
    let some selected := items[index]? | throw "aggregate tuple projection out of bounds"
    pure ((items.take index).map Types.Layout.leafCount |>.sum, selected.leafCount)
  | .structure _ fields, .field name =>
    let some index := fields.findIdx? (·.1 == name) | throw "unknown aggregate field"
    let some selected := fields[index]? | throw "aggregate field layout mismatch"
    pure ((fields.take index).map (fun field => field.2.leafCount) |>.sum, selected.2.leafCount)
  | .vector length element, .vectorIndex index =>
    unless index < length do throw "aggregate vector projection out of bounds"
    pure (index * element.leafCount, element.leafCount)
  | .bytes length _, .byteIndex index =>
    unless index < length do throw "aggregate byte projection out of bounds"
    pure (index, 1)
  | .enumeration _ _ _ _ _ variants, .enumField variant name =>
    let some selected := variants.find? (·.1 == variant) | throw "unknown aggregate enum variant"
    let some index := selected.2.1.findIdx? (·.1 == name) | throw "unknown aggregate enum field"
    let some field := selected.2.1[index]? | throw "aggregate enum layout mismatch"
    pure (1 + ((selected.2.1.take index).map (fun item => item.2.leafCount)).sum,
      field.2.leafCount)
  | .enumeration .., .enumTag => pure (0, 1)
  | _, _ => throw "aggregate projection kind/type mismatch"

end Noctium.Helpers
