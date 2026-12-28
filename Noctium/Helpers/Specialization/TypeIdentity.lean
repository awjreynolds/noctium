import Noctium.Helpers.Specialization.Session

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

attribute [local instance] instInhabitedDiagnostic

private def canonicalType : Types.CompositeType → String
  | .unit => "unit"
  | .scalar .native => "native"
  | .scalar .bool => "bool"
  | .scalar (.uint maximum) => s!"uint({maximum})"
  | .scalar (.bytes length) => s!"scalar-bytes({length})"
  | .scalar .opaqueBytes => "scalar-opaque-bytes"
  | .scalar .opaqueString => "scalar-opaque-string"
  | .scalar .jubjubScalar => "scalar-jubjub-scalar"
  | .scalar .jubjubPoint => "scalar-jubjub-point"
  | .scalar (.foreign kind) => s!"scalar-foreign({kind.sourceName})"
  | .tuple items => s!"tuple({String.intercalate "," (items.map canonicalType)})"
  | .structure id => s!"struct({id})"
  | .enumeration id => s!"enum({id})"
  | .vector length element => s!"vector({length},{canonicalType element})"
  | .bytes length => s!"bytes({length})"

private def canonicalTypeSize : Types.CompositeType → Nat
  | .unit => 4
  | .scalar .native => 6
  | .scalar .bool => 4
  | .scalar (.uint maximum) => 6 + (toString maximum).length
  | .scalar (.bytes length) => 14 + (toString length).length
  | .scalar .opaqueBytes => 19
  | .scalar .opaqueString => 20
  | .scalar .jubjubScalar => 20
  | .scalar .jubjubPoint => 19
  | .scalar (.foreign kind) => 16 + kind.sourceName.utf8ByteSize
  | .tuple items => 7 + (if items.isEmpty then 0 else items.length - 1) +
      items.foldl (fun size item => size + canonicalTypeSize item) 0
  | .structure id => 8 + id.utf8ByteSize
  | .enumeration id => 6 + id.utf8ByteSize
  | .vector length element => 9 + (toString length).length + canonicalTypeSize element
  | .bytes length => 7 + (toString length).length

private def canonicalArgumentSize : SpecializationArgument → Nat
  | .type value => 5 + canonicalTypeSize value
  | .natural value => 8 + (toString value).length

private def maxCanonicalKeyBytes := 1048576

private def canonicalArgument : SpecializationArgument → String
  | .type value => "type:" ++ canonicalType value
  | .natural value => "natural:" ++ toString value

private def canonicalKey (key : Key) : String :=
  s!"{key.declaration.scope}:{key.declaration.ordinal}[{String.intercalate ";" (key.arguments.map canonicalArgument)}]"

def Internal.generatedTypeId (span : SourceSpan) (source : Types.DeclId)
    (arguments : List SpecializationArgument) : SpecializeM Types.DeclId := do
  let fullKeySize := source.utf8ByteSize + 2 +
    (if arguments.isEmpty then 0 else arguments.length - 1) +
    arguments.foldl (fun size argument => size + canonicalArgumentSize argument) 0
  if fullKeySize > maxCanonicalKeyBytes then
    liftM (resource span "canonical generic identity key size")
  let fullKey := source ++ "[" ++ String.intercalate ";" (arguments.map canonicalArgument) ++ "]"
  pure s!"NoctiumSpecialized.T{hash fullKey}"

partial def Internal.consumeCompositeTypeNodes (span : SourceSpan) (remaining : Nat)
    (type : Types.CompositeType) : Except Diagnostic Nat := do
  if remaining == 0 then
    resource span "normalized type nodes"
  let remaining := remaining - 1
  match type with
  | .tuple items => items.foldlM (consumeCompositeTypeNodes span) remaining
  | .vector _ element => consumeCompositeTypeNodes span remaining element
  | _ => pure remaining

end Noctium.Helpers.Specialization
