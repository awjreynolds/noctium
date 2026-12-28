import Noctium.IR.Expression

namespace Noctium

private def fabHashFieldMatches (layout : Types.Layout) (value : Sigma Expr) : Bool :=
  match layout, value with
  | .bytes length .byteField, ⟨.bytes actualLength, _⟩ =>
      length == actualLength && length ≤ maxByteOperationLength
  | .scalar .nativeField, ⟨.native, _⟩ => true
  | .scalar .booleanField, ⟨.bool, _⟩ => true
  | .scalar (.boundedUnsignedField maximum), ⟨.uint actualMaximum, _⟩ => maximum == actualMaximum
  | .enumeration _id (.enumTagField maximum) _ 0 _ variants, ⟨.uint actualMaximum, _⟩ =>
      maximum == actualMaximum && !variants.isEmpty && variants.all (·.2.1.isEmpty)
  | .curve expected, ⟨actual, _⟩ => expected == actual
  | _, _ => false

private def flattenFabHashLayoutFields : Nat → String → Types.Layout →
    Except String (List (String × Types.Layout))
  | 0, _, _ => throw "mixed FAB layout traversal exhausted checked fuel"
  | fuel + 1, path, layout => do
    match layout with
    | .unit => pure []
    | .structure _ fields =>
      pure (← fields.mapM fun (name, item) =>
        flattenFabHashLayoutFields fuel (if path.isEmpty then name else path ++ "." ++ name) item).flatten
    | .tuple items =>
      pure (← items.zipIdx.mapM fun (item, index) =>
        flattenFabHashLayoutFields fuel (if path.isEmpty then toString index else path ++ "." ++ toString index) item).flatten
    | .vector length element =>
      pure (← (List.range length).mapM fun index =>
        flattenFabHashLayoutFields fuel s!"{path}[{index}]" element).flatten
    | _ => pure [(path, layout)]

/-- Preserve the checked root's logical order for mixed-FAB hashing. Named
structures use declaration order. Root tuples and vectors use item and index
order. Nested records, tuples and fixed vectors retain their recursive source
order. -/
def fabHashLayoutFields (layout : Types.Layout) : Except String (List (String × Types.Layout)) := do
  match layout with
  | .structure _ _ | .tuple _ | .vector _ _ => pure ()
  | _ => throw "mixed FAB hashing requires a structure, tuple or root vector"
  flattenFabHashLayoutFields (layout.nodeCount + 1) "" layout

/-- Commitments accept a single checked FAB leaf in addition to aggregates.
The ordinary hash root policy stays separate. -/
def fabCommitHashLayoutFields (layout : Types.Layout) : Except String (List (String × Types.Layout)) := do
  match layout with
  | .scalar .nativeField | .scalar .booleanField | .scalar (.boundedUnsignedField _)
  | .bytes _ .byteField | .curve _ | .enumeration .. => pure [("payload", layout)]
  | _ => fabHashLayoutFields layout

def fabHashEncodedFieldCount (fields : List (String × Types.Layout)) : Nat :=
  fields.foldl (fun count field => count + match field.2 with
    | .bytes length .byteField => (length + 30) / 31
    | .curve type => type.nativeCallFieldCount
    | _ => 1) 0

/-- The bytes of the largest value of a UInt, and at least one. Ledger state
and hash inputs both use this width. -/
def unsignedByteWidth (maximum : Nat) : Nat := Nat.log2 maximum / 8 + 1

/-- The byte width of a stored Bool or UInt. Other scalars keep the Field form. -/
def Ty.storedWidth : Ty → Option Nat
  | .bool => some 1
  | .uint maximum => some (unsignedByteWidth maximum)
  | _ => none

/-- Compact FAB atom descriptors for each checked logical leaf. Curve values
expand to their canonical Encode atoms while remaining one typed source value. -/
def fabHashLayoutAtoms : Types.Layout → Except String (List String)
  | .bytes length .byteField => do
    unless length ≤ maxByteOperationLength do throw "unsupported mixed FAB byte width"
    -- Compact keeps one logical alignment descriptor. Native encoding expands
    -- positive widths into canonical 31-byte chunks.
    pure [s!"bytes:{length}"]
  | .scalar .nativeField => pure ["field"]
  | .scalar .booleanField => pure ["bytes:1"]
  | .scalar (.boundedUnsignedField maximum) => do
    let width := unsignedByteWidth maximum
    unless width ≤ 32 do throw "unsupported mixed FAB unsigned width"
    pure [s!"bytes:{width}"]
  | .enumeration _ (.enumTagField maximum) _ 0 _ variants => do
    unless maximum < 256 && !variants.isEmpty && variants.all (fun variant => variant.2.1.isEmpty) do
      throw "unsupported mixed FAB enum layout"
    pure ["bytes:1"]
  | .curve .jubjubScalar => pure ["field"]
  | .curve .jubjubPoint => pure ["field", "field"]
  | .curve (.foreign kind) => pure (kind.fieldWidths.map fun
    | some width => s!"bytes:{width}"
    | none => "field")
  | _ => throw "unsupported mixed FAB field layout"

/-- Project leaves in declaration and index order. Fixed bytes remain a
single logical field so native packing preserves their chunk boundaries. -/
def transientFabHashLayoutFields (layout : Types.Layout) :
    Except String (List (String × Types.Layout)) :=
  visit (layout.nodeCount + 1) "payload" layout
where
  visit : Nat → String → Types.Layout → Except String (List (String × Types.Layout))
    | 0, _, _ => throw "transient FAB layout traversal exhausted checked fuel"
    | fuel + 1, path, layout => do
      match layout with
      | .unit => pure []
      | .structure _ fields =>
        pure (← fields.mapM fun (name, field) => visit fuel (path ++ "." ++ name) field).flatten
      | .tuple items =>
        pure (← items.zipIdx.mapM fun (item, index) => visit fuel s!"{path}.{index}" item).flatten
      | .vector 0 _ => pure []
      | .vector length element =>
        pure (List.replicate length (← visit fuel (path ++ "[]") element)).flatten
      | _ => pure [(path, layout)]

private def validateFabHashFields (fields : List (String × Types.Layout))
    (values : List (Sigma Expr)) : Except String Unit := do
  for (field, value) in fields.zip values do
    unless fabHashFieldMatches field.2 value do
      throw s!"unsupported or mismatched mixed FAB field '{field.1}'"
    match field.2 with
    | .enumeration _ (.enumTagField maximum) _ 0 _ _ =>
      unless maximum < 256 do
        throw s!"mixed FAB enum field '{field.1}' exceeds the supported one-byte tag width"
    | _ => pure ()

/-- Validate a checked FAB layout with the caller's root-field policy. -/
private def validateFabHashLayoutUsing (fieldLimit : Nat)
    (layoutFields : Types.Layout → Except String (List (String × Types.Layout)))
    (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  let fields ← layoutFields checked.value
  let emptyRootVector := match checked.value with
    | .vector 0 _ => true
    | _ => false
  unless (fields.length > 0 || emptyRootVector) &&
      fields.length ≤ fieldLimit && fields.length ≤ checked.expandedNodes &&
      values.length == fields.length do
    throw "mixed FAB field count is outside the source limit or differs from its layout"
  unless fabHashEncodedFieldCount fields ≤ fabHashNativeOperandLimit do
    throw "mixed FAB encoded operand count exceeds the native vector budget"
  validateFabHashFields fields values
  pure checked.value

/-- Check the flat mixed-FAB subset for the other hash and commitment operations. -/
def validateFabHashLayoutWithLimit (fieldLimit : Nat) (environment : Types.CompositeEnv)
    (type : Types.CompositeType) (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutUsing fieldLimit fabHashLayoutFields environment type values

/-- General checked FAB preimages use the checked layout-node budget. -/
def validateFabHashLayout (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutWithLimit Types.defaultLimits.maxExpandedNodes environment type values

/-- Validate the mixed-FAB subset accepted by persistent and transient
commitments, including single-leaf roots. -/
def validateFabCommitLayout (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String Types.Layout :=
  validateFabHashLayoutUsing Types.defaultLimits.maxExpandedNodes
    fabCommitHashLayoutFields environment type values

def validateTransientFabHashFields (environment : Types.CompositeEnv) (type : Types.CompositeType)
    (values : List (Sigma Expr)) : Except String (List (String × Types.Layout)) := do
  let checked ← (Types.checkedExpansion Types.defaultLimits environment type).mapError (·.message)
  let fields ← transientFabHashLayoutFields checked.value
  unless values.length == fields.length do
    throw "transient FAB value count differs from its layout"
  unless fabHashEncodedFieldCount fields ≤ Types.maxCryptoOperands do
    throw s!"transient_hash input count exceeds the maximum of {Types.maxCryptoOperands}"
  validateFabHashFields fields values
  pure fields

end Noctium
