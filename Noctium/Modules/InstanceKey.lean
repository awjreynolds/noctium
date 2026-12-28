import Noctium.Modules.Arguments
import Noctium.Modules.Instance

namespace Noctium.Modules

open Lean Noctium.Helpers.Specialization Noctium.Modules.Internal

private def encodeNat (value : Nat) : String := "n" ++ toString value ++ ";"

private def encodeText (value : String) : String :=
  "s" ++ encodeNat value.utf8ByteSize ++ ":" ++ value

private partial def encodeName : Name → String
  | .anonymous => "A;"
  | .str parent component => "S" ++ encodeName parent ++ encodeText component
  | .num parent value => "N" ++ encodeName parent ++ encodeNat value

private def encodeType : Types.CompositeType → String
  | .unit => "u;"
  | .scalar .native => "sn;"
  | .scalar .bool => "sb;"
  | .scalar (.uint maximum) => "su" ++ encodeNat maximum
  | .scalar (.bytes length) => "sx" ++ encodeNat length
  | .scalar .opaqueBytes => "so;"
  | .scalar .opaqueString => "ss;"
  | .scalar .jubjubScalar => "sj;"
  | .scalar .jubjubPoint => "sp;"
  | .scalar (.foreign kind) => "sf" ++ encodeText kind.sourceName
  | .tuple items => "t" ++ encodeNat items.length ++ "[" ++ String.join (items.map encodeType) ++ "]"
  | .structure id => "r" ++ encodeText id
  | .enumeration id => "e" ++ encodeText id
  | .vector length element => "v" ++ encodeNat length ++ "[" ++ encodeType element ++ "]"
  | .bytes length => "b" ++ encodeNat length

private def encodeArgument (environment : Option Types.CompositeEnv) :
    SpecializationArgument → String
  | .type value =>
    let layout := match environment with
      | none => ""
      | some environment => "C" ++ encodeText (Types.CompositeType.fingerprint environment value)
    "T" ++ encodeType value ++ layout
  | .natural value => "N" ++ encodeNat value

def Internal.encodeKey (key : ModuleKey) : String :=
  "K1" ++ encodeName key.sourceName ++ "L" ++ encodeNat key.arguments.length ++ "[" ++
    String.join (key.arguments.zipIdx.map fun (argument, index) =>
      encodeArgument (key.typeEnvironments[index]?.join) argument) ++ "]"

/-- Fixed, non-cryptographic digest. Exact structural keys remain authoritative
and every digest collision is rejected before emission. -/
def Internal.stableDigest (value : String) : Nat :=
  value.toList.foldl (fun state character =>
    (state * 1099511628211 + character.toNat + 1) % 18446744073709551557)
    14695981039346656037

def Internal.keyEncodingSize (limits : Limits) (span : SourceSpan) (key : ModuleKey) :
    Except Diagnostic Nat := do
  if key.arguments.length > limits.maxArguments then resource span "module argument count"
  let typeEnvironments ← normalizeTypeEnvironments limits span key.arguments key.typeEnvironments
  let sourceSize ← nameEncodingSize span limits.maxSourceDepth key.sourceName
  let mut remainingNodes := min limits.maxExpandedNodes Types.defaultLimits.maxLayoutNodes
  for (argument, environment) in key.arguments.zip typeEnvironments do
    match argument with
    | .type value => do
      remainingNodes ← consumeTypeNodes span remainingNodes value
      let _ ← normalizeModuleTypeValue limits span value environment
    | .natural value => do
      if value > limits.maxNaturalValue then resource span "module natural argument"
  let key := {key with typeEnvironments}
  let encodedArguments := String.join (key.arguments.zipIdx.map fun (argument, index) =>
    encodeArgument (key.typeEnvironments[index]?.join) argument)
  pure (2 + sourceSize + 3 + natEncodingSize key.arguments.length + encodedArguments.utf8ByteSize)

def Internal.checkDigestCollision (span : SourceSpan) (digest : Nat) (key : ModuleKey)
    (known : List (Nat × ModuleKey)) : Except Diagnostic Unit := do
  if let some (_, prior) := known.find? (·.1 == digest) then
    unless prior == key do fail span "Noctium canonical module identity digest collision"

end Noctium.Modules
