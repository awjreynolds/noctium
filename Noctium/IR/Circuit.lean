import Noctium.IR.Expression

namespace Noctium

structure Input where
  name : String
  ty : Ty
  visibility : Visibility
  span : SourceSpan := {}
  deriving Repr

/-- Public bytes use FAB chunks in high-to-low order. -/
def Input.byteProjectionIdentifiers (name : String) (length : Nat) : List String :=
  if length == 32 then
    [s!"_noctium_bytes32_{name}_high", s!"_noctium_bytes32_{name}_low31"]
  else
    (List.range ((length + 30) / 31)).map fun index => s!"_noctium_bytes_{name}_{index}"

def Input.packedBytes (input : Input) (length : Nat) : Bool :=
  input.visibility == .«public» || length > maxBytewiseInputLength

def Input.nativeIdentifiers (input : Input) : List String :=
  match input.ty with
  | .bytes length =>
    if input.packedBytes length then
      (Input.byteProjectionIdentifiers input.name length).map fun name => "%input_" ++ name
    else (List.range length).map fun index =>
      s!"%input_{input.name}_byte_{index}"
  | .jubjubPoint => [s!"%input_{input.name}_x", s!"%input_{input.name}_y"]
  | .foreign _ => ["%input_" ++ input.name]
  | .opaqueBytes => ["%input_" ++ input.name]
  | .opaqueString => ["%input_" ++ input.name]
  | _ => ["%input_" ++ input.name]

/-- Committed byte arguments use FAB high-to-low chunks, as returns do. -/
def Input.callArgumentIdentifiers (input : Input) : List String :=
  match input.ty with
  | .bytes length => (List.range ((length + 30) / 31)).map fun index =>
      s!"%input_{input.name}_call_chunk_{index}"
  | _ => input.nativeIdentifiers

/-- Reserved Native projections used by the public transcript prologue.
These names never replace the typed source alias. -/
def Input.publicProjectionIdentifiers (input : Input) : List String :=
  if input.visibility != .«public» then [] else
  match input.ty with
  | .bytes length => Input.byteProjectionIdentifiers input.name length
  | .jubjubScalar => [s!"_noctium_jubjub_scalar_{input.name}"]
  | .jubjubPoint => [s!"_noctium_jubjub_point_{input.name}_0",
      s!"_noctium_jubjub_point_{input.name}_1"]
  | .foreign kind => (List.range kind.encodedFieldCount).map fun index =>
      s!"_noctium_foreign_{input.name}_{index}"
  | _ => []

structure Output where
  name : String
  ty : Ty
  value : Expr ty
  span : SourceSpan := {}
  deriving Repr

/-- The scalar and fixed-byte layouts committed by the call ABI. -/
def Expr.nativeCallFields : Expr ty → List (Expr .native) :=
  match ty with
  | .native => fun value => [value]
  | .bool => fun value => [.cast .native value]
  | .uint _ => fun value => [.cast .native value]
  | .bytes length => fun value =>
    (List.range ((length + 30) / 31)).map fun index => .bytesField value index
  | .jubjubScalar => fun value => [.jubjubScalarToNative value]
  | .jubjubPoint => fun value => [.jubjubCoordinate value 0, .jubjubCoordinate value 1]
  | .foreign kind => fun value =>
    (List.range kind.encodedFieldCount).map fun index => .foreignEncodedField value index
  | .opaqueBytes => fun value => [.opaqueBytesProjection value]
  | .opaqueString => fun value => [.opaqueStringProjection value]

def Output.nativeReturnFields (output : Output) : Except String (List (Expr .native)) :=
  pure (output.value.nativeCallFields)

def Output.nativeReturnFieldCount (output : Output) : Nat := output.ty.nativeCallFieldCount

def maxEntrypointReturnFields : Nat := 256

/-- A nominal UInt identity attached to one checked leaf of a composite return view. -/
structure NominalUIntReturnField where
  path : List String
  nominalUInt : NominalUIntType
  deriving Repr, BEq, DecidableEq

/-- One logical fixed-byte field represented by checked FAB Native chunks in a
composite return. Chunk widths are ordered high chunk first, matching the
public Native return field order. -/
structure PackedBytesReturnField where
  leafOffset : Nat
  byteLength : Nat
  fields : List String
  chunkWidths : List Nat
  deriving Repr, BEq, DecidableEq

structure ReturnView where
  name : String
  environment : Types.CompositeEnv
  type : Types.CompositeType
  fields : List String
  /-- Source-only nominal UInt identities keyed by logical composite field path.
  The aggregate schema and Native return leaves keep their existing wire types. -/
  nominalUIntFields : List NominalUIntReturnField := []
  /-- Opt-in packed FAB byte fields. Unlisted logical leaves use one Native
  field each, preserving the original return-view encoding. -/
  packedBytesFields : List PackedBytesReturnField := []
  deriving Repr

def ReturnView.physicalFieldCount (view : ReturnView) (logicalLeaves : Nat) : Nat :=
  logicalLeaves - view.packedBytesFields.foldl
    (fun reduction field => reduction + field.byteLength - field.fields.length) 0

structure CallInputView where
  name : String
  fields : List (String × Ty)
  deriving Repr

structure Circuit where
  name : String
  inputs : List Input := []
  outputs : List Output := []
  constraints : List (Expr .bool) := []
  span : SourceSpan := {}
  /-- Private provenance labels for declared provider/private-state input fixtures.
  These strengthen visibility and never authorize disclosure. -/
  privateOrigins : List (String × PrivateOriginKind) := []
  deriving Repr

end Noctium
