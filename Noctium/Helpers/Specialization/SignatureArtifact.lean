import Noctium.Helpers.Specialization.GenericProgram

namespace Noctium.Helpers.Specialization

open Noctium

/-- A versioned signature type stored by the standalone specialization sidecar.
Natural values and nominal identities use strings to avoid JSON number loss. -/
inductive SignatureType where
  | unit
  | native
  | bool
  | uint (maximum : String)
  | opaqueBytes
  | opaqueString
  | tuple (items : List SignatureType)
  | structure (id : String)
  | enumeration (id : String)
  | vector (length : String) (element : SignatureType)
  | bytes (length : String)
  | jubjubScalar
  | jubjubPoint
  | foreign (sourceName : String)
  deriving Repr, BEq, Inhabited, Lean.FromJson, Lean.ToJson

inductive SignatureArgument where
  | type (value : SignatureType)
  | natural (value : String)
  deriving Repr, BEq, Inhabited, Lean.FromJson, Lean.ToJson

structure SignatureValue where
  name : String
  type : SignatureType
  deriving Repr, BEq, Inhabited, Lean.FromJson, Lean.ToJson

structure SpecializedSignature where
  sourceScope : String
  sourceOrdinal : String
  generatedScope : String
  generatedOrdinal : String
  generatedName : String
  arguments : List SignatureArgument
  parameters : List SignatureValue
  result : SignatureType
  witnesses : List SignatureValue
  deriving Repr, BEq, Inhabited, Lean.FromJson, Lean.ToJson

structure SignatureArtifact where
  schemaVersion : Nat := 1
  sourceExport : String
  declarations : List SpecializedSignature
  deriving Repr, BEq, Inhabited, Lean.FromJson, Lean.ToJson

private def signatureType : Types.CompositeType → SignatureType
  | .unit => .unit
  | .scalar .native => .native
  | .scalar .bool => .bool
  | .scalar (.uint maximum) => .uint (toString maximum)
  | .scalar (.bytes length) => .bytes (toString length)
  | .scalar .opaqueBytes => .opaqueBytes
  | .scalar .opaqueString => .opaqueString
  | .scalar .jubjubScalar => .jubjubScalar
  | .scalar .jubjubPoint => .jubjubPoint
  | .scalar (.foreign kind) => .foreign kind.sourceName
  | .tuple items => .tuple (items.map signatureType)
  | .structure id => .structure id
  | .enumeration id => .enumeration id
  | .vector length element => .vector (toString length) (signatureType element)
  | .bytes length => .bytes (toString length)

private def signatureResult : Helpers.ResultType → SignatureType
  | .unit => .unit
  | .scalar .native => .native
  | .scalar .bool => .bool
  | .scalar (.uint maximum) => .uint (toString maximum)
  | .scalar (.bytes length) => .bytes (toString length)
  | .scalar .opaqueBytes => .opaqueBytes
  | .scalar .opaqueString => .opaqueString
  | .scalar .jubjubScalar => .jubjubScalar
  | .scalar .jubjubPoint => .jubjubPoint
  | .scalar (.foreign kind) => .foreign kind.sourceName
  | .composite value => signatureType value

private def signatureArgument : SpecializationArgument → SignatureArgument
  | .type value => .type (signatureType value)
  | .natural value => .natural (toString value)

private partial def collectWitnessTerms (providers : List Helpers.WitnessSignature)
    (term : Helpers.Term) (result : Array SignatureValue) : Array SignatureValue :=
  match term with
  | .witness name type => result.push {name, type := signatureType (.scalar type)}
  | .binary _ left right | .boolAnd left right | .boolOr left right
  | .boolXor left right | .ult left right | .eq left right | .poseidon2 _ left right
  | .andThen left right | .orElse left right | .index left right =>
    collectWitnessTerms providers right (collectWitnessTerms providers left result)
  | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value
  | .at _ value | .project value _ | .bytesAt value _ => collectWitnessTerms providers value result
  | .select condition yes no | .ite condition yes no =>
    collectWitnessTerms providers no
      (collectWitnessTerms providers yes (collectWitnessTerms providers condition result))
  | .witnessCall _ name values =>
    let result := values.foldl (fun acc value => collectWitnessTerms providers value acc) result
    match providers.find? (·.name == name) with
    | some provider => result.push {name, type := signatureResult provider.result}
    | none => result
  | .call _ values | .composite _ values | .curve _ values | .bytes _ values =>
    values.foldl (fun acc value => collectWitnessTerms providers value acc) result
  | .unit | .native _ | .bool _ | .uint _ _ | .ref _ | .bytes32Literal _
  | .foreignConstant .. | .opaqueBytesEmpty | .opaqueStringEmpty => result

private partial def collectWitnessStatements (providers : List Helpers.WitnessSignature) :
    List Helpers.Statement → Array SignatureValue → Array SignatureValue
  | [], result => result
  | statement :: rest, result =>
    let result := match statement with
      | .bind _ _ value | .evaluate value | .assert value _ | .stage _ _ _ value =>
        collectWitnessTerms providers value result
      | .return value => value.toList.foldl (fun acc item => collectWitnessTerms providers item acc) result
      | .branch condition yes no =>
        let result := collectWitnessTerms providers condition result
        let result := collectWitnessStatements providers yes result
        collectWitnessStatements providers no result
      | .forRange _ _ _ body => collectWitnessStatements providers body result
      | .readCell .. => result
      | .writeCell _ _ value => collectWitnessTerms providers value result
      | .readMap _ _ _ _ key | .readMember _ _ _ _ key =>
        collectWitnessTerms providers key result
      | .writeMap _ _ _ key value =>
        collectWitnessTerms providers value (collectWitnessTerms providers key result)
      | .emitEvent _ payload => collectWitnessTerms providers payload result
      | .claimShielded _ digest => collectWitnessTerms providers digest result
      | .claimContractCall address entryPointHash commitment =>
        collectWitnessTerms providers commitment
          (collectWitnessTerms providers entryPointHash
            (collectWitnessTerms providers address result))
    collectWitnessStatements providers rest result

private def witnessStatements (providers : List Helpers.WitnessSignature)
    (body : List Helpers.Statement) : List SignatureValue :=
  (collectWitnessStatements providers body #[]).toList.eraseDups

private def sourceIdParts (id : DeclarationId) : String × String :=
  (toString id.scope, toString id.ordinal)

def Result.signatureArtifact (result : Result) : SignatureArtifact :=
  let declarations := result.instances.reverse.filterMap fun item => do
    let declaration ← result.program.declarations.find? (·.id == item.target)
    let params := declaration.parameters.map fun parameter => {
      name := parameter.name
      type := signatureResult (declaration.parameterType parameter) : SignatureValue}
    let (sourceScope, sourceOrdinal) := sourceIdParts item.key.declaration
    let (generatedScope, generatedOrdinal) := sourceIdParts item.target
    some {
      sourceScope, sourceOrdinal, generatedScope, generatedOrdinal
      generatedName := item.name
      arguments := item.key.arguments.map signatureArgument
      parameters := params
      result := signatureResult declaration.result
      witnesses := witnessStatements result.program.witnesses declaration.body}
  {sourceExport := result.exportName, declarations}

/-- Sidecar for one output in a shared batch. The declaration list records the
full monomorphic program compiled by the batch, so shared helper instances
appear in each related output artifact without being specialized twice. -/
def BatchResult.signatureArtifactFor (result : BatchResult) (outputName : String) :
    Option SignatureArtifact := do
  let sourceExport ← (result.sourceExports.find? (·.1 == outputName)).map (·.2)
  let single : Result := {
    program := result.program
    exportName := sourceExport
    instances := result.instances}
  pure single.signatureArtifact

private def canonicalDecimal (text : String) : Except String Nat := do
  if text.length > (toString ScalarPolicy.maxUint).length then
    throw "decimal string exceeds the canonical integer limit"
  let some value := text.toNat?
    | throw "expected a canonical decimal string"
  unless toString value == text do throw "decimal string has a leading zero or invalid form"
  pure value

private partial def validateSignatureType (fuel : Nat) (allowOpaque : Bool)
    (value : SignatureType) : Except String Unit := do
  match fuel with
  | 0 => throw "signature type nesting exceeds the parser limit"
  | fuel + 1 => match value with
    | .unit | .native | .bool => pure ()
    | .jubjubScalar | .jubjubPoint => pure ()
    | .opaqueBytes | .opaqueString =>
      unless allowOpaque do
        throw "opaque types are unsupported in specialization witness signatures"
    | .foreign sourceName => do
      unless Foreign.kinds.any (fun kind => kind.sourceName == sourceName) do
        throw "unsupported foreign helper signature type"
    | .uint maximum => do
      let maximum ← canonicalDecimal maximum
      unless maximum ≤ ScalarPolicy.maxUint do throw "unsigned signature exceeds target maximum"
    | .tuple items => do
      if items.length > Types.defaultLimits.maxLayoutNodes then throw "signature tuple exceeds the parser limit"
      for item in items do validateSignatureType fuel allowOpaque item
    | .structure id | .enumeration id =>
      unless Types.validDeclId id do throw "invalid nominal signature identity"
    | .vector length element => do
      let length ← canonicalDecimal length
      unless length ≤ Types.defaultLimits.maxVectorLength do throw "signature vector exceeds target maximum"
      validateSignatureType fuel allowOpaque element
    | .bytes length => do
      let length ← canonicalDecimal length
      unless length ≤ Types.defaultLimits.maxBytesLength do throw "signature byte array exceeds target maximum"

private def validateSignatureArgument (argument : SignatureArgument) : Except String Unit := do
  match argument with
  | .type value => validateSignatureType 128 true value
  | .natural value =>
    let value ← canonicalDecimal value
    unless value ≤ ScalarPolicy.maxUint do throw "natural signature argument exceeds target maximum"

private def validateSignatureValue (allowOpaque : Bool) (value : SignatureValue) : Except String Unit := do
  if value.name.utf8ByteSize > 1024 then throw "signature value name exceeds parser limit"
  validateSignatureType 128 allowOpaque value.type

private def validateArtifact (artifact : SignatureArtifact) : Except String Unit := do
  unless artifact.schemaVersion == 1 do throw "unsupported specialization signature schema version"
  if artifact.sourceExport.utf8ByteSize > 1024 then throw "source export name exceeds parser limit"
  if artifact.declarations.length > 256 then throw "specialized declaration count exceeds parser limit"
  for declaration in artifact.declarations do
    if declaration.generatedName.utf8ByteSize > 1024 then throw "generated declaration name exceeds parser limit"
    for idPart in [declaration.sourceScope, declaration.sourceOrdinal,
        declaration.generatedScope, declaration.generatedOrdinal] do
      let idValue ← canonicalDecimal idPart
      unless idValue ≤ 18446744073709551615 do throw "declaration identity exceeds target maximum"
    if declaration.arguments.length > 64 || declaration.parameters.length > 64 ||
        declaration.witnesses.length > 16384 then
      throw "specialized signature list exceeds parser limit"
    for argument in declaration.arguments do validateSignatureArgument argument
    for parameter in declaration.parameters do validateSignatureValue true parameter
    validateSignatureType 128 true declaration.result
    for witness in declaration.witnesses do validateSignatureValue false witness

/-- Parse and validate the additive standalone `.specialization.json` artifact. -/
def parseSignatureArtifact (json : Lean.Json) : Except String SignatureArtifact := do
  let artifact ← Lean.fromJson? json
  validateArtifact artifact
  pure artifact

private def validateJsonNesting (source : String) : Except String Unit := do
  let (depth, inString, escaped, malformed) := source.foldl (fun state character =>
    let (depth, inString, escaped, malformed) := state
    if malformed then state
    else if inString then
      if escaped then (depth, true, false, false)
      else if character == '\\' then (depth, true, true, false)
      else if character == '"' then (depth, false, false, false)
      else state
    else if character == '"' then (depth, true, false, false)
    else if character == '{' || character == '[' then
      if depth >= 512 then (depth, false, false, true)
      else (depth + 1, false, false, false)
    else if character == '}' || character == ']' then
      if depth == 0 then (depth, false, false, true)
      else (depth - 1, false, false, false)
    else state) (0, false, false, false)
  if malformed || inString || escaped || depth != 0 then
    throw "malformed or deeply nested specialization signature JSON"

def parseSignatureArtifactText (source : String) : Except String SignatureArtifact := do
  if source.utf8ByteSize > 134217728 then throw "specialization signature artifact exceeds parser limit"
  validateJsonNesting source
  parseSignatureArtifact (← Lean.Json.parse source)

end Noctium.Helpers.Specialization
