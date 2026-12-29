import Noctium.IR.ValidationBasis
import Noctium.Types.Composite

namespace Noctium.Modules

open Lean

local instance : Inhabited Diagnostic := ⟨{span := {}, message := ""}⟩

def Internal.fail (span : SourceSpan) (message : String) : Except Diagnostic α :=
  .error {span, message}

def Internal.resource (span : SourceSpan) (kind : String) : Except Diagnostic α :=
  fail span s!"Noctium module resource limit exceeded: {kind}"

def Internal.validText (span : SourceSpan) (value : String) : Except Diagnostic Unit := do
  if value.isEmpty then fail span "empty module name"
  if value.utf8ByteSize > 1024 then resource span "module source text"

def Internal.uniqueStrings (values : List String) : Bool :=
  values.eraseDups.length == values.length

def Internal.natEncodingSize (value : Nat) : Nat := 2 + (toString value).length

partial def Internal.nameEncodingSize (span : SourceSpan) (fuel : Nat) (name : Name) :
    Except Diagnostic Nat := do
  match fuel with
  | 0 => resource span "module identity depth"
  | fuel + 1 => match name with
    | .anonymous => pure 2
    | .str parent component => do
      validText span component
      let parentSize ← nameEncodingSize span fuel parent
      let textSize := 1 + natEncodingSize component.utf8ByteSize + 1 + component.utf8ByteSize
      pure (1 + parentSize + textSize)
    | .num parent value => do
      let parentSize ← nameEncodingSize span fuel parent
      pure (1 + parentSize + natEncodingSize value)

partial def Internal.consumeTypeNodes (span : SourceSpan) (remaining : Nat)
    (value : Types.CompositeType) : Except Diagnostic Nat := do
  if remaining == 0 then resource span "normalized type nodes"
  let remaining := remaining - 1
  match value with
  | .tuple items => items.foldlM (consumeTypeNodes span) remaining
  | .vector length element => do
    if length > Types.defaultLimits.maxVectorLength then resource span "module vector length"
    consumeTypeNodes span remaining element
  | .bytes length => do
    if length > Types.defaultLimits.maxBytesLength then resource span "module byte length"
    pure remaining
  | .structure id | .enumeration id => do
    validText span id
    unless Types.validDeclId id do fail span s!"invalid module type identity '{id}'"
    pure remaining
  | .scalar (.uint maximum) => do
    if maximum > ScalarPolicy.maxUint then resource span "module unsigned type bound"
    pure remaining
  | .scalar (.bytes _) => fail span "module byte types require a composite bytes layout"
  | .scalar .opaqueBytes | .scalar .opaqueString => pure remaining
  | .scalar .jubjubScalar | .scalar .jubjubPoint => pure remaining
  | .scalar (.foreign _) => pure remaining
  | .scalar .native | .scalar .bool | .unit => pure remaining

def Internal.sourceSpanName (name : Name) : String := toString name

structure Limits where
  maxModules : Nat := 256
  maxModuleInstances : Nat := 256
  maxSourceNodes : Nat := 16384
  maxSourceDepth : Nat := 128
  maxExpansionDepth : Nat := 64
  maxExpandedNodes : Nat := 65536
  maxArguments : Nat := 64
  maxNaturalValue : Nat := ScalarPolicy.maxUint
  maxCanonicalKeyBytes : Nat := 1048576
  maxCanonicalBytes : Nat := 4194304
  deriving Repr, Inhabited

end Noctium.Modules
