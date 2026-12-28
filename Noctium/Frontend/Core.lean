import Noctium.AddressRole
import Noctium.CallContinuations
import Noctium.Disclosure
import Noctium.Evaluation
import Noctium.Helpers
import Noctium.Helpers.Specialization
import Noctium.ComponentDisclosure
import Noctium.Control
import Noctium.Witness
import Noctium.Modules
import Noctium.Crypto.Signatures
import Noctium.Backend.Impact
import Noctium.Types.Maybe
import Noctium.Types.Either
import Noctium.EntryPointHash
import Noctium.Authoring.QuoteCircuit
import Noctium.Authoring.QuoteModule
import Noctium.Wire
import Noctium.Migration
import Noctium.ShieldedBurn
import Noctium.Midnight.ShieldedSendResult
import Lean
import Lean.Data.EditDistance

namespace Noctium
open Lean Elab Command

initialize noctiumNominalUIntTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.NominalUIntType) (Array (String × Noctium.NominalUIntType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

/-- Source-only labels for ordinary Field values represented by Native. -/
structure NominalFieldType where
  name : String
  deriving Repr, BEq, DecidableEq

/-- Source-only identity and declaration order for fieldless enum tags. -/
structure NominalEnumType where
  declaration : Types.EnumDecl
  deriving Repr, BEq, DecidableEq

def NominalEnumType.name (type : NominalEnumType) : String := type.declaration.id

def NominalEnumType.maximum (type : NominalEnumType) : Nat :=
  type.declaration.variants.length - 1

def NominalEnumType.valueType (type : NominalEnumType) : Ty := .uint type.maximum

private def NominalEnumType.ordinalType (type : NominalEnumType) : NominalUIntType :=
  {name := type.name, maximum := type.maximum}

initialize noctiumNominalFieldTypeRegistry : SimplePersistentEnvExtension
    (String × NominalFieldType) (Array (String × NominalFieldType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumNominalEnumTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.NominalEnumType) (Array (String × Noctium.NominalEnumType)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize noctiumImportedModuleTypeRegistry : SimplePersistentEnvExtension
    (String × Noctium.Modules.TypeInfo) (Array (String × Noctium.Modules.TypeInfo)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private def offeredCoinInputs (name : String) : List (String × Ty) := [
  (s!"{name}_nonce", .bytes 32), (s!"{name}_color", .bytes 32), (s!"{name}_value", .uint (2 ^ 128 - 1))]

/-- Declarations registered through the supported Noctium circuit surface. -/
structure CircuitInfo where
  declName : Name
  inputs : List (String × Ty)
  publicInputs : List (String × Ty)
  outputs : List (String × Ty)
  /-- Source-only nominal UInt identities for circuit inputs and outputs. -/
  nominalUIntInputs : List (String × NominalUIntType) := []
  nominalUIntOutputs : List (String × NominalUIntType) := []
  /-- Source-only nominal enum identities for circuit inputs and outputs. -/
  nominalEnumInputs : List (String × NominalEnumType) := []
  nominalEnumOutputs : List (String × NominalEnumType) := []
  /-- Source-only nominal Field identities on ordinary circuit parameters/results. -/
  nominalFieldInputs : List (String × NominalFieldType) := []
  nominalFieldOutputs : List (String × NominalFieldType) := []
  /-- Interface identities on byte-encoded contract addresses. -/
  contractRefBindings : List (String × Name) := []
  /-- Logical witness-circuit results retained when a grouped helper result is
  expanded into native leaves. The names point to typed Expr constants. -/
  logicalOutputs : List (String × Ty × Name) := []
  outputTraces : List (String × LeafTrace) := []
  /-- The declared aggregate label and its checked return schema. -/
  aggregateOutputs : List (String × Name × List String) := []
  /-- Hosted call arguments are selected from source parameters, never callback slots. -/
  witnessCallArguments? : Option (List String) := none
  aggregateInputs : List CallInputView := []
  offeredCoins : List String := []
  sourceProgram? : Option (Name × String) := none
  /-- Structured ledger bodies are rebuilt from their typed source at export. -/
  stateProgram? : Option (Name × String) := none
  /-- Source nominal identities for scalar cells in the owning structured
  contract. These tags are reapplied when the helper source is rebuilt. -/
  stateNominalUIntCells : List (String × NominalUIntType) := []
  /-- Source nominal Field identities for scalar Cells in the owning
  structured contract. -/
  stateNominalFieldCells : List (String × NominalFieldType) := []
  /-- Source nominal identities for direct Map keys and values in the owning
  structured contract. These tags are reapplied when the helper source is rebuilt. -/
  stateNominalUIntMaps : List (String × NominalUIntMap) := []
  stateNominalFieldMapKeys : List (String × String) := []
  stateNominalFieldMapValues : List (String × String) := []
  specializationArtifact? : Option String := none
  deriving Inhabited

initialize circuitRegistry : SimplePersistentEnvExtension CircuitInfo (Array CircuitInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }
initialize contractRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }
initialize migrationRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private structure CallInterface where
  contract : Name
  operation : String
  sourceExport? : Option (Name × String) := none
  argumentFields : List (String × Ty)
  argumentContractRefs : List (String × Name) := []
  argumentNominalUInts : List (String × NominalUIntType) := []
  argumentNominalFields : List (String × NominalFieldType) := []
  argumentViews : List (String × List (String × Ty))
  resultFields : List (String × Ty)
  resultContractRefs : List (String × Name) := []
  resultNominalUInts : List (String × NominalUIntType) := []
  resultNominalFields : List (String × NominalFieldType) := []
  resultViews : List (String × List (String × Ty))
  resultMembers : List String := []
  deriving Inhabited

private structure CallInterfaceSourceRefs where
  contract : Name
  operation : String
  sourceExport? : Option (Name × String) := none
  argumentContractRefs : List (String × Name) := []
  resultContractRefs : List (String × Name) := []
  argumentNominalUInts : List (String × NominalUIntType) := []
  resultNominalUInts : List (String × NominalUIntType) := []
  argumentNominalFields : List (String × NominalFieldType) := []
  resultNominalFields : List (String × NominalFieldType) := []
  deriving Inhabited

/-- A named Lean declaration whose source metadata defines a checked contract ABI. -/
inductive ContractInterface where
  | declared

initialize callInterfaceRegistry : SimplePersistentEnvExtension CallInterface (Array CallInterface) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private inductive CallAbiPart where
  | scalar (type : Ty)
  | view (fields : List (Nat × Ty))
  | viewField
  deriving BEq

-- Keep physical field positions in the ABI shape independently of source labels.
private def callAbiShape (fields : List (String × Ty))
    (views : List (String × List (String × Ty))) : List CallAbiPart :=
  let fieldNames := fields.map Prod.fst
  fields.map fun (name, type) =>
    match views.find? (fun (_, members) => members.any (·.1 == name)) with
    | none => .scalar type
    | some (_, members) =>
      if members.head?.map Prod.fst == some name then
        .view (members.map fun (member, type) => (fieldNames.idxOf member, type))
      else .viewField

private def CallInterface.singleGroup? (method : CallInterface) : Option String := do
  let [(name, members)] := method.resultViews | none
  guard (members == method.resultFields)
  guard (members.all fun (_, ty) => match ty with
    | .native | .bool | .uint _ | .opaqueBytes | .opaqueString => _root_.Bool.true
    | _ => _root_.Bool.false)
  pure name

private def sameCallInterfaceShape (expected actual : CallInterface) : Bool :=
  expected.argumentViews.length == actual.argumentViews.length &&
  expected.resultViews.length == actual.resultViews.length &&
  callAbiShape expected.argumentFields expected.argumentViews ==
    callAbiShape actual.argumentFields actual.argumentViews &&
  callAbiShape expected.resultFields expected.resultViews ==
    callAbiShape actual.resultFields actual.resultViews &&
  expected.argumentFields.map (fun (name, _) => expected.argumentContractRefs.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentContractRefs.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultContractRefs.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultContractRefs.lookup name) &&
  expected.argumentFields.map (fun (name, _) => expected.argumentNominalUInts.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentNominalUInts.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultNominalUInts.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultNominalUInts.lookup name) &&
  expected.argumentFields.map (fun (name, _) => expected.argumentNominalFields.lookup name) ==
    actual.argumentFields.map (fun (name, _) => actual.argumentNominalFields.lookup name) &&
  expected.resultFields.map (fun (name, _) => expected.resultNominalFields.lookup name) ==
    actual.resultFields.map (fun (name, _) => actual.resultNominalFields.lookup name)

private def interfaceMethods (name : Name) : CommandElabM (Array CallInterface) := do
  pure ((callInterfaceRegistry.getState (← getEnv)).filter (·.contract == name))

private structure InterfaceImplementation where
  contract : Name
  interface : Name
  deriving Inhabited

initialize interfaceImplementationRegistry : SimplePersistentEnvExtension
    InterfaceImplementation (Array InterfaceImplementation) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize controlRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

structure WitnessInfo where
  circuitName : Name
  sourceName : Name
  exportName : String
  outputName : String := ""
  observationArtifact? : Option String := none
  deriving Inhabited

/-- Exact source constants registered as Noctium module definitions. -/
structure ModuleSourceInfo where
  sourceName : Name
  definitionName : Name
  deriving Inhabited

/-- A module contract declaration retains only source roots. Compiler checks
re-expand these roots and rebuild their concrete circuits for each invocation. -/
structure ModuleBuildInfo where
  contractName : Name
  requestName : Name
  deriving Inhabited

structure ModuleCircuitBuildInfo where
  source : Modules.ModuleCircuitSource
  declarationName : Name
  programName : Name
  program : Helpers.Program
  circuit : Circuit
  signatureArtifact : Helpers.Specialization.SignatureArtifact

structure ModuleBuildOutput where
  specialized : Modules.SpecializedModule
  contract : Contract
  programs : List (Name × Name × Helpers.Program)
  circuits : List ModuleCircuitBuildInfo

initialize witnessRegistry : SimplePersistentEnvExtension WitnessInfo (Array WitnessInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

/-- Reuse checked witness compilations within this elaboration environment. -/
initialize checkedWitnesses : EnvExtension (NameMap Witness.Compiled) ←
  registerEnvExtension (pure {})

initialize moduleSourceRegistry : SimplePersistentEnvExtension ModuleSourceInfo (Array ModuleSourceInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize moduleBuildRegistry : SimplePersistentEnvExtension ModuleBuildInfo (Array ModuleBuildInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

declare_syntax_cat nltype
scoped syntax (name := nominalUIntTypeName) (priority := low) ident : nltype
scoped syntax (name := unknownSizedType) (priority := low) ident num : nltype
scoped syntax "Native" : nltype
scoped syntax "Bool" : nltype
scoped syntax "UInt" num : nltype
scoped syntax "UIntRange" num : nltype
scoped syntax "Bytes32" : nltype
scoped syntax "ContractRef" ident : nltype
scoped syntax "Bytes" num : nltype
scoped syntax "OpaqueBytes" : nltype
scoped syntax "OpaqueString" : nltype
scoped syntax "JubjubScalar" : nltype
scoped syntax "JubjubPoint" : nltype
scoped syntax "Secp256k1Base" : nltype
scoped syntax "Secp256k1Scalar" : nltype
scoped syntax "Secp256k1Point" : nltype
scoped syntax "Secp256r1Base" : nltype
scoped syntax "Secp256r1Scalar" : nltype
scoped syntax "Secp256r1Point" : nltype
scoped syntax "Curve25519Base" : nltype
scoped syntax "Curve25519Scalar" : nltype
scoped syntax "Curve25519Point" : nltype
scoped syntax "[" nltype,* "]" : nltype
scoped syntax "Vector(" num "," nltype ")" : nltype
scoped syntax "Maybe(" nltype ")" : nltype
scoped syntax "Either(" nltype "," nltype ")" : nltype
scoped syntax (name := noctiumEnumTypeCommand) "noctium_enum" ident "where" ident* "end" : command
scoped syntax (name := noctiumUIntTypeCommand) "noctium_uint_type" ident ":="
  "UInt" num : command

declare_syntax_cat nlexpr
scoped syntax ident : nlexpr
scoped syntax num : nlexpr
scoped syntax "true" : nlexpr
scoped syntax "false" : nlexpr
scoped syntax "let" ident ":=" nlexpr "in" nlexpr : nlexpr
scoped syntax (name := ordinaryTupleProjectionSyntax) "tupleAt(" ident "," num ")" : nlexpr
scoped syntax "assert(" nlexpr "," str "," nlexpr ")" : nlexpr
scoped syntax "assert(" nlexpr "," str ")" : nlexpr
scoped syntax "add(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "mul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "sub(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "inv(" nlexpr ")" : nlexpr
scoped syntax "copyValue(" nlexpr ")" : nlexpr
scoped syntax "uint(" num ")" : nlexpr
scoped syntax "cast(" nltype "," nlexpr ")" : nlexpr
scoped syntax "default(" nltype ")" : nlexpr
scoped syntax "disclose(" nlexpr ")" : nlexpr
scoped syntax "assumeFreshOpening(" nlexpr ")" : nlexpr
scoped syntax "boolAnd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolOr(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolNot(" nlexpr ")" : nlexpr
scoped syntax "andThen(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "orElse(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "boolXor(" nlexpr "," nlexpr ")" : nlexpr
declare_syntax_cat nlorder
scoped syntax "<" : nlorder
scoped syntax "<=" : nlorder
scoped syntax ">" : nlorder
scoped syntax ">=" : nlorder
scoped syntax:65 (name := infixSubtraction) nlexpr:66 "-" nlexpr:66 : nlexpr
scoped syntax:50 (name := solidityEquality) nlexpr:51 "==" nlexpr:51 : nlexpr
scoped syntax:50 nlexpr:51 nlorder nlexpr:51 : nlexpr

def orderFlags (op : TSyntax `nlorder) : _root_.Bool × _root_.Bool :=
  match op with
  | `(nlorder| <) => (Bool.false, Bool.false)
  | `(nlorder| <=) => (Bool.true, Bool.true)
  | `(nlorder| >) => (Bool.true, Bool.false)
  | _ => (Bool.false, Bool.true)

scoped syntax "eq(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "ite(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "select(" nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "poseidon2(" num "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "persistentHash32(" nlexpr ")" : nlexpr
scoped syntax "sha256(" nlexpr ")" : nlexpr
scoped syntax "sha512(" nlexpr ")" : nlexpr
scoped syntax "keccak256(" nlexpr ")" : nlexpr
scoped syntax "secp256k1EcdsaVerify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256r1EcdsaVerify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubSchnorrVerify(" "[" nlexpr,* "]" "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "ed25519Verify(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256k1EthereumAddress(" nlexpr ")" : nlexpr
scoped syntax "reverseBytes32(" nlexpr ")" : nlexpr
scoped syntax "bytes(" num "," str ")" : nlexpr
scoped syntax "reverseBytes(" nlexpr ")" : nlexpr
scoped syntax "sliceBytes(" nlexpr "," num "," num ")" : nlexpr
scoped syntax "concatBytes(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "bytes32(" str ")" : nlexpr
scoped syntax "nativeToken()" : nlexpr
scoped syntax "tokenType(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "publicAddressContract(" nlexpr ")" : nlexpr
scoped syntax "publicAddressUser(" nlexpr ")" : nlexpr
scoped syntax "persistentHashVector32(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentHashNative(" nlexpr ")" : nlexpr
scoped syntax "persistentHashNativeVector(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentHashFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "hashToCurveFab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "sha512Fab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "keccak256Fab(" ident "," ident "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "persistentCommitFab(" ident "," ident "," nlexpr "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientCommitFab(" ident "," ident "," nlexpr "," "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashNativeVector(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "transientHashValue(" nlexpr ")" : nlexpr
scoped syntax "shieldedOutputNonce(" nlexpr ")" : nlexpr
scoped syntax "shieldedBurnKey(" ")" : nlexpr
scoped syntax "shieldedIndexedNonce(" nlexpr "," nlexpr ")" : nlexpr
declare_syntax_cat nlcallvalue
scoped syntax nlexpr : nlcallvalue
scoped syntax ident ":=" "fields(" nlexpr,* ")" : nlcallvalue
scoped syntax "callCommitment(" ident "," str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "callCommitment(" str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "callCommitment(" ident "," ident "," str "," nlexpr ","
  "[" nlcallvalue,* "]" "," "[" nlcallvalue,* "]" ")" : nlexpr
scoped syntax "persistentHashPoint(" nlexpr ")" : nlexpr
scoped syntax "hashToCurve(" "[" nlexpr,* "]" ")" : nlexpr
scoped syntax "toBytes32(" nlexpr ")" : nlexpr
/-- Decode little-endian bytes. A value at or above the field order, or above the UInt maximum, is
refused, and so is a point encoding that is not canonical. -/
scoped syntax "fromBytes(" nltype "," nlexpr ")" : nlexpr
/-- Decode little-endian bytes modulo the field order, as a signature or hash-to-scalar standard
prescribes. Several inputs have the same result, so neither may be used as an identity. -/
scoped syntax "reduceBytes(" nltype "," nlexpr ")" : nlexpr
scoped syntax "serialize(" nlexpr "," num ")" : nlexpr
scoped syntax "toBytes(" nlexpr "," num ")" : nlexpr
scoped syntax "deserialize(" nltype "," nlexpr ")" : nlexpr
scoped syntax "byteAt(" nlexpr "," num ")" : nlexpr
/-- The low 31 bytes of a Bytes32 as a Native value. The last byte is dropped, so 256 inputs have
the same result: it is not injective, and its input must not be used as an identity. -/
scoped syntax "degradeToNative(" nlexpr ")" : nlexpr
scoped syntax "upgradeFromNative(" nlexpr ")" : nlexpr
/-- A Native value modulo the Jubjub subgroup order. Up to nine inputs have the same result, so its
input must not be used as an identity. -/
scoped syntax "reduceToJubjubScalar(" nlexpr ")" : nlexpr
scoped syntax "jubjubScalarToNative(" nlexpr ")" : nlexpr
scoped syntax "jubjubMulGenerator(" nlexpr ")" : nlexpr
scoped syntax "jubjubMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubAdd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "jubjubNeg(" nlexpr ")" : nlexpr
scoped syntax "jubjubX(" nlexpr ")" : nlexpr
scoped syntax "jubjubY(" nlexpr ")" : nlexpr
scoped syntax "jubjubFromCoordinates(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "secp256k1Base(" num ")" : nlexpr
scoped syntax "secp256k1Scalar(" num ")" : nlexpr
scoped syntax "secp256k1Point(" num "," num ")" : nlexpr
scoped syntax "secp256k1Identity()" : nlexpr
scoped syntax "secp256r1Base(" num ")" : nlexpr
scoped syntax "secp256r1Scalar(" num ")" : nlexpr
scoped syntax "secp256r1Point(" num "," num ")" : nlexpr
scoped syntax "secp256r1Identity()" : nlexpr
scoped syntax "curve25519Base(" num ")" : nlexpr
scoped syntax "curve25519Scalar(" num ")" : nlexpr
scoped syntax "curve25519Point(" num "," num ")" : nlexpr
scoped syntax "curve25519Identity()" : nlexpr
scoped syntax "foreignAdd(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignSub(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignNeg(" nlexpr ")" : nlexpr
scoped syntax "foreignInv(" nlexpr ")" : nlexpr
scoped syntax "curveMul(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "curveMulGenerator(" nlexpr ")" : nlexpr
scoped syntax "curveX(" nlexpr ")" : nlexpr
scoped syntax "curveY(" nlexpr ")" : nlexpr
scoped syntax "curveFromCoordinates(" nlexpr "," nlexpr ")" : nlexpr
scoped syntax "foreignToBytes(" nlexpr ")" : nlexpr

/-- Expand token-color helpers through the ordinary Bytes32 literal and hash
surface so every frontend path shares the same padding and hashing rules. -/
def expandTokenHelperSyntax (stx : TSyntax `nlexpr) : CommandElabM (Option (TSyntax `nlexpr)) := do
  match stx with
  | `(nlexpr| nativeToken()) =>
    return some (← `(nlexpr| bytes32("")))
  | `(nlexpr| tokenType($domain, $contractAddress)) =>
    return some (← `(nlexpr| persistentHashVector32([bytes32("midnight:derive_token"), $domain, $contractAddress])))
  | _ => return none

private def isNamedType (name : Name) : TSyntax `nltype → _root_.Bool
  | `(nltype| $id:ident) => id.getId == name
  | _ => _root_.Bool.false

declare_syntax_cat nlcstmt
scoped syntax "public" ident ":" nltype : nlcstmt
scoped syntax "private" ident ":" nltype : nlcstmt
scoped syntax "let" ident ":" nltype ":=" nlexpr : nlcstmt
scoped syntax (name := circuitCallWithMessage) ident "(" nlexpr "," str ")" : nlcstmt
scoped syntax "assert" nlexpr "," str : nlcstmt
scoped syntax "output" ident ":" nltype ":=" nlexpr : nlcstmt
scoped syntax (name := circuitCommand) "noctium_circuit" ident "where" nlcstmt* "end" : command

declare_syntax_cat nlstate
scoped syntax "cell" ident ":" nltype : nlstate
scoped syntax "sealed" "cell" ident ":" nltype : nlstate
scoped syntax "sealed" "map" ident ":" nltype "=>" nltype : nlstate
scoped syntax "sealed" "set" ident ":" nltype : nlstate
declare_syntax_cat nlconstructorparam
scoped syntax ident ":" nltype : nlconstructorparam
scoped syntax ident ":" nltype "as" "[" (ident <|> "_"),* "]" : nlconstructorparam
declare_syntax_cat noctium_bind_pattern
declare_syntax_cat noctium_bind_field
scoped syntax ident : noctium_bind_pattern
scoped syntax "_" : noctium_bind_pattern
scoped syntax "[" noctium_bind_pattern,* "]" : noctium_bind_pattern
scoped syntax "{" noctium_bind_field,* "}" : noctium_bind_pattern
scoped syntax ident (":=" noctium_bind_pattern)? : noctium_bind_field
scoped syntax ident ":" "Payload" ident "as" noctium_bind_pattern : nlconstructorparam
declare_syntax_cat nlconstructorinit
scoped syntax "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nlconstructorinit
scoped syntax "let" ident ":" nltype ":=" "witness" ident : nlconstructorinit
scoped syntax "initialize" ident ":=" nlexpr : nlconstructorinit
scoped syntax "initialize" ident ":=" str : nlconstructorinit
scoped syntax "initializeCounter" ident "from" ident : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" "emptyMap" : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "initializeMember" ident "from" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" : nlconstructorinit
scoped syntax "increment" ident "by" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "increment" ident "by" nlexpr : nlconstructorinit
scoped syntax "pushFront" ident ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "pushFront" ident ":=" nlexpr : nlconstructorinit
scoped syntax "constructor" "(" nlconstructorparam,* ")" "where" nlconstructorinit* "end" : nlstate
scoped syntax (name := unclosedConstructor) (priority := low)
  "constructor" "(" nlconstructorparam,* ")" "where" nlconstructorinit* : nlstate
scoped syntax "constructor" "from" ident "entry" str : nlstate
scoped syntax "map" ident ":" nltype "=>" nltype : nlstate
scoped syntax "counter" ident : nlstate
scoped syntax "sealed" "counter" ident : nlstate
scoped syntax "sealed" ident ident ":" nltype : nlstate
declare_syntax_cat nlcompositefield
scoped syntax ident ":" nltype : nlcompositefield
scoped syntax ident ":" "struct" ident "{" nlcompositefield* "}" : nlcompositefield
declare_syntax_cat nlmerkleafield
scoped syntax ident ":" nltype : nlmerkleafield
scoped syntax ident ":" "struct" ident "{" nlmerkleafield* "}" : nlmerkleafield
declare_syntax_cat nlmaprecordtail
scoped syntax "struct" ident "{" nlcompositefield* "}" : nlmaprecordtail
scoped syntax ident "struct" ident "{" nlcompositefield* "}" : nlmaprecordtail
scoped syntax ident : nlmaprecordtail
scoped syntax withPosition(ident lineEq ident) : nlmaprecordtail
scoped syntax nltype "=>" nlmaprecordtail : nlmaprecordtail
declare_syntax_cat nlrecordmaptail
scoped syntax "struct" ident "{" nlcompositefield* "}" "=>" nltype : nlrecordmaptail
scoped syntax "struct" ident "{" nlcompositefield* "}" "=>" "struct" ident "{" nlcompositefield* "}" : nlrecordmaptail
scoped syntax nltype "=>" nlrecordmaptail : nlrecordmaptail
scoped syntax "map" ident ":" nltype "=>"
  "struct" ident "{" nlcompositefield* "}" : nlstate
declare_syntax_cat nlmapsettail
scoped syntax "Set" "struct" ident "{" nlcompositefield* "}" : nlmapsettail
scoped syntax "Set" ident : nlmapsettail
scoped syntax nltype "=>" nlmapsettail : nlmapsettail
scoped syntax "cell" ident ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "sealed" "cell" ident ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "set" ident ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "sealed" "set" ident ":" "struct" ident "{" nlcompositefield* "}" : nlstate
declare_syntax_cat nlmerklespec
scoped syntax num ("of" nltype)? : nlmerklespec
scoped syntax num "of" "struct" ident "{" nlmerkleafield* "}" : nlmerklespec
scoped syntax "merkleTree" ident ":" nlmerklespec : nlstate
scoped syntax "historicMerkleTree" ident ":" nlmerklespec : nlstate
scoped syntax "tree" ident ":" nltype "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" ident ":" nltype "=>" nlrecordmaptail : nlstate
scoped syntax "tree" ident ":" nltype "=>" "Set" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" ident ":" "struct" ident "{" nlcompositefield* "}" "=>" nltype : nlstate
scoped syntax "tree" ident ":" "struct" ident "{" nlcompositefield* "}" "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax (priority := low) "tree" ident ":" nltype "=>" nltype "=>" nltype "=>" nlmaprecordtail : nlstate
scoped syntax (priority := low) "tree" ident ":" nltype "=>" nltype "=>" nlmapsettail : nlstate
scoped syntax ident ident ":" "struct" ident "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" ident ":" nltype "=>" withPosition(ident lineEq "struct" ident) "{" nlcompositefield* "}" : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" withPosition(ident lineEq "struct" ident) "{" nlcompositefield* "}" : nlstate
scoped syntax ident ident ":" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" withPosition(ident lineEq nltype) : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" withPosition(ident lineEq nltype) : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" "Counter" : nlstate
scoped syntax "tree" ident ":" nltype "=>" "Counter" : nlstate
scoped syntax "numberedSet" ident ":" nltype : nlstate
scoped syntax "set" ident ":" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" "Set" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" "Set" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" "MerkleTree" nlmerklespec : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" "HistoricMerkleTree" nlmerklespec : nlstate
scoped syntax "tree" ident ":" nltype "=>" "MerkleTree" nlmerklespec : nlstate
scoped syntax "tree" ident ":" nltype "=>" "HistoricMerkleTree" nlmerklespec : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" nltype "=>" nltype : nlstate
scoped syntax "tree" ident ":" nltype "=>" nltype "=>" nltype : nlstate
scoped syntax "sealed" "tree" ident ":" nltype "=>" nltype "=>" nltype : nlstate

declare_syntax_cat nlleaves
scoped syntax "fields(" nlexpr,* ")" : nlleaves
scoped syntax "initialize" ident ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlexpr : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlexpr : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlleaves : nlconstructorinit
scoped syntax "insert" ident "[" nlleaves "]" : nlconstructorinit
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" : nlconstructorinit
scoped syntax "pushFront" ident ":=" nlleaves : nlconstructorinit
scoped syntax "when" nlexpr "pushFront" ident ":=" nlleaves : nlconstructorinit

declare_syntax_cat nlledgervalue
scoped syntax nlexpr : nlledgervalue
scoped syntax nlleaves : nlledgervalue

declare_syntax_cat nlpath
scoped syntax ident : nlpath
scoped syntax nlpath "[" nlexpr "]" : nlpath

declare_syntax_cat nlrecordmapkeysteps
scoped syntax "[" nlleaves "]" : nlrecordmapkeysteps
scoped syntax "[" nlexpr "]" nlrecordmapkeysteps : nlrecordmapkeysteps
declare_syntax_cat nlrecordmapkeypath
scoped syntax ident "[" nlexpr "]" "[" nlexpr "]" nlrecordmapkeysteps : nlrecordmapkeypath

declare_syntax_cat nlupdate
scoped syntax "claimContractCall" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimContractCall" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimShielded" "(" ident "," nlexpr ")" : nlupdate
scoped syntax "mintShielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "mintUnshielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "receiveUnshielded" "(" nlexpr "," nlexpr ")" : nlupdate
scoped syntax "incUnshieldedInputs" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "incUnshieldedOutputs" "(" nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimUnshieldedCoinSpendTo" "(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "claimUnshieldedCoinSpend" "(" nlexpr "," nlexpr "," nlexpr "," nlexpr "," nlexpr ")" : nlupdate
scoped syntax "requireContractCaller" "(" nlexpr ")" : nlupdate
scoped syntax "checkpoint" : nlupdate
declare_syntax_cat nleventfield
scoped syntax ident ":=" nlexpr : nleventfield
scoped syntax "emitEvent" "(" ident ")" : nlupdate
scoped syntax "emitEvent" "(" ident "," nleventfield,+ ")" : nlupdate

declare_syntax_cat nleffect
scoped syntax nlupdate : nleffect
scoped syntax "when" nlexpr nlupdate : nleffect
scoped syntax "read" nlpath "as" ident : nleffect
scoped syntax "readSelf" "as" ident : nleffect
scoped syntax "member" nlpath "as" ident : nleffect
scoped syntax "member" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "member" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "read" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "read" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "checkRoot" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "tokenBalance(" nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "tokenBalanceLt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "tokenBalanceGt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "headOrDefault" nlpath "as" "(" ident "," ident ")" : nleffect
scoped syntax "when" nlexpr "headOrDefault" nlpath "as" "(" ident "," ident ")" : nleffect
scoped syntax ident nlpath "as" ident : nleffect
scoped syntax "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nleffect
scoped syntax "when" nlexpr "readCaller" "as" "(" ident "," ident "," ident "," ident ")" : nleffect
scoped syntax "mintUnshieldedTo(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "mintUnshieldedTo(" nlexpr "," nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "increment" nlpath "by" nlexpr : nleffect
scoped syntax "decrement" nlpath "by" nlexpr : nleffect
scoped syntax ident nlpath &"to" nlexpr : nleffect
scoped syntax "reset" nlpath : nleffect
scoped syntax "insertDefault" nlpath : nleffect
scoped syntax "insertDefault" ident "[" nlleaves "]" : nleffect
scoped syntax "insertDefault" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "resetHistory" nlpath : nleffect
scoped syntax "insertHash" nlpath ":=" nlexpr : nleffect
scoped syntax "insertField" nlpath ":=" nlexpr : nleffect
scoped syntax "assert" nlexpr "," str : nleffect
scoped syntax "assert" "missing(" ident "[" nlexpr "]" ")" "," str : nleffect
scoped syntax "write" ident ":=" nlexpr : nleffect
scoped syntax "write" ident ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" "emptyMap" : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "write" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "insert" ident "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "write" ident "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "write" ident "[" nlexpr "]" "[" nlexpr "]" ":=" nlleaves : nleffect
scoped syntax "pushFront" nlpath ":=" nlledgervalue : nleffect
scoped syntax "popFront" nlpath : nleffect
scoped syntax "remove" nlpath : nleffect
scoped syntax "remove" ident "[" nlleaves "]" : nleffect
scoped syntax "remove" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "remove" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "remove" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "blockTimeBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAtOrAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "blockTimeAtOrBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "counterLessThan" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "insert" nlpath "keepingNumber" : nleffect
scoped syntax "when" nlexpr "insert" nlpath "keepingNumber" : nleffect
scoped syntax "insert" nlpath : nleffect
scoped syntax "insert" ident "[" nlleaves "]" : nleffect
scoped syntax "insert" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "write" ident ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "assert" nlexpr "," str : nleffect
scoped syntax "when" nlexpr "read" nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "readSelf" "as" ident : nleffect
scoped syntax "when" nlexpr "member" nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "member" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "member" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "read" ident "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "read" ident "[" nlexpr "]" "[" nlleaves "]" "as" ident : nleffect
scoped syntax "when" nlexpr "checkRoot" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalance(" nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalanceLt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "tokenBalanceGt(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "counterLessThan" nlpath "against" nlexpr "as" ident : nleffect
scoped syntax "when" nlexpr ident nlpath "as" ident : nleffect
scoped syntax "when" nlexpr "increment" nlpath "by" nlexpr : nleffect
scoped syntax "when" nlexpr "decrement" nlpath "by" nlexpr : nleffect
scoped syntax "when" nlexpr ident nlpath &"to" nlexpr : nleffect
scoped syntax "when" nlexpr "reset" nlpath : nleffect
scoped syntax "when" nlexpr "insertDefault" nlpath : nleffect
scoped syntax "when" nlexpr "insertDefault" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "insertDefault" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "resetHistory" nlpath : nleffect
scoped syntax "when" nlexpr "insertHash" nlpath ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertField" nlpath ":=" nlexpr : nleffect
scoped syntax "insertHashIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "insertFieldIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertHashIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insertFieldIndex" nlpath "at" nlexpr ":=" nlexpr : nleffect
scoped syntax "insertHash" ident ":=" nlexpr : nlconstructorinit
scoped syntax "insertHashIndex" ident "at" nlexpr ":=" nlexpr : nlconstructorinit
scoped syntax "insertField" ident ":=" nlexpr : nlconstructorinit
scoped syntax "insertFieldIndex" ident "at" nlexpr ":=" nlexpr : nlconstructorinit
scoped syntax "insertLeaf" ident ":=" nlledgervalue : nlconstructorinit
scoped syntax "insertLeafIndex" ident "at" nlexpr ":=" nlledgervalue : nlconstructorinit
scoped syntax "insertLeafDefault" ident "at" nlexpr : nlconstructorinit
scoped syntax "insertLeaf" nlpath ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "insertLeaf" nlpath ":=" nlledgervalue : nleffect
scoped syntax "insertLeafIndex" nlpath "at" nlexpr ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "insertLeafIndex" nlpath "at" nlexpr ":=" nlledgervalue : nleffect
scoped syntax "insertLeafDefault" nlpath "at" nlexpr : nleffect
scoped syntax "when" nlexpr "insertLeafDefault" nlpath "at" nlexpr : nleffect
scoped syntax "when" nlexpr "pushFront" nlpath ":=" nlledgervalue : nleffect
scoped syntax "when" nlexpr "popFront" nlpath : nleffect
scoped syntax "when" nlexpr "remove" nlpath : nleffect
scoped syntax "when" nlexpr "blockTimeBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAtOrAfter(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "blockTimeAtOrBefore(" nlexpr ")" "as" ident : nleffect
scoped syntax "when" nlexpr "insert" nlpath : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlleaves "]" : nleffect
scoped syntax "when" nlexpr "insert" ident "[" nlexpr "]" "[" nlleaves "]" : nleffect

scoped syntax "read" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "when" nlexpr "read" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "member" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "when" nlexpr "member" nlrecordmapkeypath "as" ident : nleffect
scoped syntax "insert" nlrecordmapkeypath ":=" nlexpr : nleffect
scoped syntax "when" nlexpr "insert" nlrecordmapkeypath ":=" nlexpr : nleffect
scoped syntax "insert" nlrecordmapkeypath ":=" nlleaves : nleffect
scoped syntax "when" nlexpr "insert" nlrecordmapkeypath ":=" nlleaves : nleffect
scoped syntax "remove" nlrecordmapkeypath : nleffect
scoped syntax "when" nlexpr "remove" nlrecordmapkeypath : nleffect
scoped syntax "insertDefault" nlrecordmapkeypath : nleffect
scoped syntax "when" nlexpr "insertDefault" nlrecordmapkeypath : nleffect

declare_syntax_cat nlcoinrecipient
scoped syntax nlexpr : nlcoinrecipient
scoped syntax "contractOrUser(" nlexpr "," nlexpr ")" : nlcoinrecipient
scoped syntax "receiveCoin(" nlledgervalue "," nlexpr ")" "as" ident : nleffect
scoped syntax "sendCoin(" ident "," nlcoinrecipient "," nlexpr ")" "as" "(" ident "," ident ")" : nleffect
scoped syntax "mergeCoins(" ident "," ident ")" "as" ident : nleffect
scoped syntax "mintCoin(" nlexpr "," nlexpr "," nlexpr ")" "as" ident : nleffect
scoped syntax "mintCoinTo(" nlexpr "," nlexpr "," nlexpr "," nlcoinrecipient ")" "as" ident : nleffect
scoped syntax "knownCoin(" nlleaves ")" "as" ident : nleffect
scoped syntax ident ident : nleffect
scoped syntax (priority := low) "insert" nlpath ":=" nlledgervalue : nleffect

declare_syntax_cat nlstatement
scoped syntax "for" ident "in" num "..<" num "do" nlstatement* "end" : nlstatement
scoped syntax "for" ident "in" ident "do" nlstatement* "end" : nlstatement
scoped syntax "let" ident ":=" &"call" ident "(" nlexpr,* ")" : nlstatement
scoped syntax ident ident "(" nlexpr,* ")" : nlstatement
scoped syntax "let" ident ":=" nlexpr : nlstatement
scoped syntax (name := entryCallWithMessage) ident "(" nlexpr "," str ")" : nlstatement
scoped syntax ident "(" ident,* ")" : nlstatement
scoped syntax nleffect : nlstatement
scoped syntax "if" nlexpr "then" "{" nlstatement* "}" "else" "{" nlstatement* "}" : nlstatement

scoped syntax "read" nlpath "as" ident : nlconstructorinit
scoped syntax "member" nlpath "as" ident : nlconstructorinit
scoped syntax (name := constructorCallWithMessage) ident "(" nlexpr "," str ")" : nlconstructorinit
scoped syntax "assert" nlexpr "," str : nlconstructorinit
scoped syntax "remove" nlpath : nlconstructorinit
scoped syntax "reset" nlpath : nlconstructorinit
scoped syntax "decrement" nlpath "by" nlexpr : nlconstructorinit
scoped syntax "for" ident "in" num "..<" num "do" nlstatement* "end" : nlconstructorinit
scoped syntax "let" ident ":=" nlexpr : nlconstructorinit
scoped syntax ident "(" ident,* ")" : nlconstructorinit
scoped syntax "if" nlexpr "then" "{" nlstatement* "}" "else" "{" nlstatement* "}" : nlconstructorinit

declare_syntax_cat nlreturn
scoped syntax "return" ident ":" nltype ":=" nlexpr : nlreturn
scoped syntax "returnMaybe" ident "as" "(" ident "," ident ")" : nlreturn
scoped syntax "returnEither" ident "as" "(" ident "," ident "," ident ")" : nlreturn
scoped syntax "return" ident : nlreturn

declare_syntax_cat nlfunctionparam
scoped syntax ident ":" nltype : nlfunctionparam
declare_syntax_cat nlentry
scoped syntax "noctium_function" ident "(" nlfunctionparam,* ")" ":" &"Unit" "where" nlstatement* "end" : nlentry
scoped syntax "entry" ident "uses" ident "where" nlstatement* nlreturn* "end" : nlentry
scoped syntax "entry" ident "uses" ident ident "[" ident,* "]" "where" nlstatement* nlreturn* "end" : nlentry
scoped syntax "entry" ident "from" ident "entry" str "end" : nlentry
scoped syntax (name := contractCommand) "noctium_contract" ident "where" nlstate* nlentry* "end" : command

declare_syntax_cat nlmigrationcell (behavior := both)
scoped syntax &"prior" ident ":" nltype : nlmigrationcell
scoped syntax &"next" ident ":" nltype ":=" nlexpr : nlmigrationcell
/-- The one-time step from the stored cells of one contract version to those of the next one. The
order of the lines is the order of the slots. -/
scoped syntax (name := migrationCommand) "noctium_migration" ident "where" nlmigrationcell* "end" :
  command

declare_syntax_cat nlinterfacefield
scoped syntax ident ":" nltype : nlinterfacefield
declare_syntax_cat nlinterfacevalue
scoped syntax nlinterfacefield : nlinterfacevalue
scoped syntax ident ":=" "fields(" nlinterfacefield,* ")" : nlinterfacevalue
declare_syntax_cat nlinterfaceentry
scoped syntax "entry" ident "accepts" "[" nlinterfacevalue,* "]"
  "yields" "[" nlinterfacevalue,* "]" : nlinterfaceentry
scoped syntax (name := interfaceCommand) "noctium_interface" ident "where"
  nlinterfaceentry* "end" : command
scoped syntax (name := implementsCommand) "noctium_implements" ident "implements" ident : command

open scoped Noctium

def nominalUIntTypeIdentifier (stx : TSyntax `nltype) : Option Syntax := do
  let `(nltype| $name:ident) := stx | none
  pure name.raw

private def spellingHint (name : String) (choices : List String) : String := Id.run do
  let mut best := min 3 ((name.length + 2) / 3)
  let mut suggestion := ""
  for choice in choices do
    if let some distance := EditDistance.levenshtein name choice best then
      if distance ≤ best && (suggestion.isEmpty || distance < best) then
        best := distance
        suggestion := choice
  if suggestion.isEmpty || suggestion == name then return ""
  return s!"\nhelp: Did you mean '{suggestion}'?"

private def typeHint (name : String) : CommandElabM String := do
  let env ← getEnv
  return spellingHint name <| ["Native", "Bool", "UInt", "UIntRange", "Bytes32", "Bytes",
    "OpaqueBytes", "OpaqueString", "JubjubScalar", "JubjubPoint", "Secp256k1Base",
    "Secp256k1Scalar", "Secp256k1Point", "Secp256r1Base", "Secp256r1Scalar",
    "Secp256r1Point", "Curve25519Base", "Curve25519Scalar", "Curve25519Point"] ++
    (noctiumNominalUIntTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumNominalEnumTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumNominalFieldTypeRegistry.getState env).toList.map Prod.fst ++
    (noctiumImportedModuleTypeRegistry.getState env).toList.map Prod.fst

def resolveNominalUIntType (name : Name) (site : Syntax) : CommandElabM NominalUIntType := do
  let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
  let current := ((← getCurrNamespace) ++ name).toString
  match registry.find? (·.1 == current) <|> registry.find? (·.1 == name.toString) with
  | some (_, declaration) => pure declaration
  | none =>
    let width := (name.toString.drop 4).toString
    if name.toString.toLower.startsWith "uint" && width.toNat?.isSome then
      throwErrorAt site s!"Unknown type '{name}'.\nhelp: Write UInt {width}."
    throwErrorAt site s!"unknown nominal UInt type '{name}'{← typeHint name.toString}"

def sourceTypeDeclared (env : Environment) (name : String) : _root_.Bool :=
  (noctiumNominalEnumTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumNominalUIntTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumNominalFieldTypeRegistry.getState env).any (·.1 == name) ||
  (noctiumImportedModuleTypeRegistry.getState env).any (·.1 == name)

@[command_elab noctiumEnumTypeCommand] unsafe def elabNoctiumEnumType : CommandElab := fun stx => do
  match stx with
  | `(noctium_enum $name:ident where $members:ident* end) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    unless Types.validDeclId fullName do
      throwErrorAt name s!"invalid fieldless enum identity '{fullName}'"
    if sourceTypeDeclared (← getEnv) fullName then
      throwErrorAt name s!"duplicate Noctium source type '{name.getId}'"
    let variants := members.toList.map fun variant =>
      ({name := variant.getId.toString} : Types.VariantDecl)
    unless !variants.isEmpty do
      throwErrorAt name "a fieldless enum must declare at least one variant"
    let declaration : Types.EnumDecl := {id := fullName, variants}
    let environment : Types.CompositeEnv := {enumerations := [declaration]}
    match environment.validate Types.defaultLimits with
    | .error diagnostic => throwErrorAt stx diagnostic.message
    | .ok _ => pure ()
    modifyEnv fun env => noctiumNominalEnumTypeRegistry.addEntry env
      (fullName, {declaration})
  | _ => throwUnsupportedSyntax

@[command_elab noctiumUIntTypeCommand] unsafe def elabNoctiumUIntType : CommandElab := fun stx => do
  match stx with
  | `(noctium_uint_type $name:ident := UInt $bits:num) => do
    let fullName := ((← getCurrNamespace) ++ name.getId).toString
    unless Helpers.validWitnessIdentifier fullName do
      throwErrorAt name s!"nominal UInt identity is invalid or too long: {fullName}"
    let registry := noctiumNominalUIntTypeRegistry.getState (← getEnv)
    if registry.any (·.1 == fullName) then
      throwErrorAt name s!"duplicate nominal UInt type '{name.getId}'"
    if sourceTypeDeclared (← getEnv) fullName then
      throwErrorAt name s!"duplicate Noctium source type '{name.getId}'"
    let maximum ← match ScalarPolicy.sized bits.getNat with
      | .ok (.uint maximum) => pure maximum
      | .error message => throwErrorAt bits message
      | _ => throwErrorAt bits "invalid nominal UInt width"
    let declaration : NominalUIntType := {name := fullName, maximum}
    let typeIdent := mkIdent (name.getId ++ `nominalType)
    let bound : TSyntax `term := ⟨Syntax.mkNumLit (toString maximum)⟩
    elabCommand (← `(def $typeIdent : Noctium.NominalUIntType :=
      {name := $(⟨Syntax.mkStrLit fullName⟩), maximum := $bound}))
    modifyEnv fun env => noctiumNominalUIntTypeRegistry.addEntry env (fullName, declaration)
  | _ => throwUnsupportedSyntax

def readTy (stx : TSyntax `nltype) : CommandElabM Ty :=
  match stx with
  | `(nltype| Native) => pure .native
  | `(nltype| Bool) => pure .bool
  | `(nltype| UInt $bits:num) =>
    match ScalarPolicy.sized bits.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned width"
  | `(nltype| UIntRange $exclusive:num) =>
    match ScalarPolicy.bounded exclusive.getNat with
    | .ok (.uint maximum) => pure (.uint maximum)
    | .error message => throwErrorAt stx message
    | _ => throwErrorAt stx "invalid unsigned range"
  | `(nltype| Bytes32) => pure (.bytes 32)
  | `(nltype| Bytes $length:num) => do
    if length.getNat > Noctium.maxPublicBytesLength then
      throwErrorAt length s!"byte string length exceeds the maximum of {Noctium.maxPublicBytesLength}"
    pure (.bytes length.getNat)
  | `(nltype| OpaqueBytes) => pure .opaqueBytes
  | `(nltype| OpaqueString) => pure .opaqueString
  | `(nltype| JubjubScalar) => pure .jubjubScalar
  | `(nltype| JubjubPoint) => pure .jubjubPoint
  | `(nltype| Secp256k1Base) => pure (.foreign (.base .secp256k1))
  | `(nltype| Secp256k1Scalar) => pure (.foreign (.scalar .secp256k1))
  | `(nltype| Secp256k1Point) => pure (.foreign (.point .secp256k1))
  | `(nltype| Secp256r1Base) => pure (.foreign (.base .secp256r1))
  | `(nltype| Secp256r1Scalar) => pure (.foreign (.scalar .secp256r1))
  | `(nltype| Secp256r1Point) => pure (.foreign (.point .secp256r1))
  | `(nltype| Curve25519Base) => pure (.foreign (.base .curve25519))
  | `(nltype| Curve25519Scalar) => pure (.foreign (.scalar .curve25519))
  | `(nltype| Curve25519Point) => pure (.foreign (.point .curve25519))
  | `(nltype| $name:ident) => do
    throwErrorAt name s!"unsupported Noctium type '{name.getId}'{← typeHint name.getId.toString}"
  | _ => throwErrorAt stx "unsupported Noctium type"

structure CircuitSourceType where
  type : Ty
  nominalUInt : Option NominalUIntType := none
  nominalField : Option NominalFieldType := none
  nominalEnum : Option NominalEnumType := none
  contractRef : Option Name := none

def CircuitSourceType.nominalFieldName (source : CircuitSourceType) : Option String :=
  source.nominalField.map (·.name)

private structure CircuitTupleInput where
  name : String
  aliases : List String

private def circuitTupleInputFields? (stx : TSyntax `nltype) :
    Option (List (TSyntax `nltype)) := do
  let `(nltype| [$fields:nltype,*]) := stx | none
  pure fields.getElems.toList

private partial def resolveCircuitTupleProjections
    (tupleInputs : List CircuitTupleInput) (stx : TSyntax `nlexpr) :
    CommandElabM (TSyntax `nlexpr) := do
  let rec go (visible : List CircuitTupleInput) (raw : Syntax) : CommandElabM Syntax := do
    let expression : TSyntax `nlexpr := ⟨raw⟩
    match expression with
    | `(nlexpr| tupleAt($name:ident, $index:num)) => do
      let some input := visible.find? (·.name == name.getId.toString)
        | throwErrorAt name s!"unknown Noctium tuple input '{name.getId}'"
      let some alias := input.aliases[index.getNat]?
        | throwErrorAt index s!"tuple index {index.getNat} is out of bounds for '{name.getId}'"
      let identifier : TSyntax `ident := ⟨mkIdent (Name.mkSimple alias)⟩
      return (← `(nlexpr| $identifier:ident)).raw
    | `(nlexpr| let $name:ident := $value:nlexpr in $body:nlexpr) => do
      let value : TSyntax `nlexpr := ⟨← go visible value.raw⟩
      let body : TSyntax `nlexpr := ⟨← go (visible.filter (·.name != name.getId.toString)) body.raw⟩
      return (← `(nlexpr| let $name:ident := $value in $body)).raw
    | `(nlexpr| $name:ident) => do
      if visible.any (·.name == name.getId.toString) then
        throwErrorAt name s!"tuple input '{name.getId}' requires an index"
      else
        pure raw
    | _ =>
      match raw with
      | .node info kind args =>
        return .node info kind (← args.mapM (go visible))
      | _ => pure raw
  if tupleInputs.isEmpty then pure stx else return ⟨← go tupleInputs stx.raw⟩

def readCircuitSourceType (stx : TSyntax `nltype)
    (allowNominalField : _root_.Bool := _root_.Bool.false)
    (allowNominalEnum : _root_.Bool := _root_.Bool.false) : CommandElabM CircuitSourceType := do
  if let `(nltype| ContractRef $interface:ident) := stx then
    let name ← liftCoreM <| resolveGlobalConstNoOverload interface
    let declaration ← getConstInfo name
    unless declaration.type.isConstOf ``ContractInterface do
      throwErrorAt interface s!"'{name}' is not a declared contract interface"
    if (← interfaceMethods name).isEmpty then
      throwErrorAt interface s!"'{name}' is not a declared contract interface"
    return {type := .bytes 32, contractRef := some name}
  if let `(nltype| $name:ident) := stx then
    let registry := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    let current := ((← getCurrNamespace) ++ name.getId).toString
    if let some (_, declaration) := registry.find? (·.1 == current) <|>
        registry.find? (·.1 == name.getId.toString) then
      if allowNominalField then
        return {type := .native, nominalField := some declaration}
      throwErrorAt name s!"nominal Field alias '{name.getId}' is not supported here; use Native"
    if allowNominalEnum then
      let enumRegistry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
      if let some (_, declaration) := enumRegistry.find? (·.1 == current) <|>
          enumRegistry.find? (·.1 == name.getId.toString) then
        return {
          type := declaration.valueType, nominalEnum := some declaration
          nominalUInt := some declaration.ordinalType}
  if let some name := nominalUIntTypeIdentifier stx then
    let declaration ← resolveNominalUIntType name.getId name
    return {type := .uint declaration.maximum, nominalUInt := some declaration}
  return {type := ← readTy stx}

def tyTerm : Ty → CommandElabM (TSyntax `term)
  | .native => `(Noctium.Ty.native)
  | .bool => `(Noctium.Ty.bool)
  | .uint maximum => `(Noctium.Ty.uint $(⟨Syntax.mkNumLit (toString maximum)⟩))
  | .bytes len => `(Noctium.Ty.bytes $(⟨Syntax.mkNumLit (toString len)⟩))
  | .opaqueBytes => `(Noctium.Ty.opaqueBytes)
  | .opaqueString => `(Noctium.Ty.opaqueString)
  | .jubjubScalar => `(Noctium.Ty.jubjubScalar)
  | .jubjubPoint => `(Noctium.Ty.jubjubPoint)
  | .foreign (.base .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256k1))
  | .foreign (.scalar .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256k1))
  | .foreign (.point .secp256k1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256k1))
  | .foreign (.base .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.secp256r1))
  | .foreign (.scalar .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.secp256r1))
  | .foreign (.point .secp256r1) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.secp256r1))
  | .foreign (.base .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.base Noctium.Foreign.Curve.curve25519))
  | .foreign (.scalar .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.scalar Noctium.Foreign.Curve.curve25519))
  | .foreign (.point .curve25519) => `(Noctium.Ty.foreign (Noctium.Foreign.Kind.point Noctium.Foreign.Curve.curve25519))

private def elaborateInterfaceValues (values : Array (TSyntax `nlinterfacevalue)) :
    CommandElabM (List (String × Ty) × List (String × Name) ×
      List (String × NominalUIntType) ×
      List (String × List (String × Ty))) := do
  let mut fields : List (String × Ty) := []
  let mut contractRefs : List (String × Name) := []
  let mut nominalUInts : List (String × NominalUIntType) := []
  let mut views : List (String × List (String × Ty)) := []
  let mut labels : List String := []
  for value in values do
    let (label, members, refs, memberNominals, isView) ← match value with
      | `(nlinterfacevalue| $field:nlinterfacefield) =>
        match field with
        | `(nlinterfacefield| $name:ident : $type:nltype) => do
          let sourceType ← readCircuitSourceType type
          let refs := (sourceType.contractRef.map fun interface =>
            (name.getId.toString, interface)).toList
          let memberNominals := (sourceType.nominalUInt.map fun nominalUInt =>
            (name.getId.toString, nominalUInt)).toList
          pure (name.getId.toString, [(name.getId.toString, sourceType.type)], refs,
            memberNominals, Bool.false)
        | _ => throwErrorAt field "invalid contract interface field"
      | `(nlinterfacevalue| $label:ident := fields($items:nlinterfacefield,*)) => do
        unless items.getElems.size > 0 do
          throwErrorAt value "contract interface views must contain at least one field"
        let memberValues ← items.getElems.toList.mapM fun
            (item : TSyntax `nlinterfacefield) => do
          let `(nlinterfacefield| $name:ident : $type:nltype) := item
            | throwErrorAt item "invalid contract interface view field"
          let sourceType ← readCircuitSourceType type
          let ref := sourceType.contractRef.map fun interface =>
            (name.getId.toString, interface)
          pure ((name.getId.toString, sourceType.type), ref,
            sourceType.nominalUInt.map fun nominalUInt => (name.getId.toString, nominalUInt))
        pure (label.getId.toString, memberValues.map fun (field, _, _) => field,
          memberValues.flatMap fun (_, ref, _) => ref.toList,
          memberValues.flatMap fun (_, _, nominalUInt) => nominalUInt.toList, Bool.true)
      | _ => throwErrorAt value "invalid contract interface value"
    if labels.contains label then
      throwErrorAt value s!"duplicate contract interface value '{label}'"
    let memberNames := members.map Prod.fst
    unless uniqueNames memberNames do
      throwErrorAt value "duplicate contract interface field"
    if memberNames.any (fun name => fields.any (·.1 == name)) then
      throwErrorAt value "contract interface fields must have unique names"
    labels := label :: labels
    fields := fields ++ members
    contractRefs := contractRefs ++ refs
    nominalUInts := nominalUInts ++ memberNominals
    if isView then views := views ++ [(label, members)]
  pure (fields, contractRefs, nominalUInts, views)

private def foreignCurveTerm : Foreign.Curve → CommandElabM (TSyntax `term)
  | .secp256k1 => `(Noctium.Foreign.Curve.secp256k1)
  | .secp256r1 => `(Noctium.Foreign.Curve.secp256r1)
  | .curve25519 => `(Noctium.Foreign.Curve.curve25519)

def foreignKindTerm : Foreign.Kind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.base $curve)
  | .scalar curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.scalar $curve)
  | .point curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.Kind.point $curve)

private def foreignFieldKindTerm : Foreign.FieldKind → CommandElabM (TSyntax `term)
  | .base curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.FieldKind.base $curve)
  | .scalar curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.FieldKind.scalar $curve)

def foreignUnaryOpTerm : Foreign.UnaryOp → CommandElabM (TSyntax `term)
  | .neg kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.UnaryOp.neg $kind)
  | .inv kind => do
    let kind ← foreignFieldKindTerm kind
    `(Noctium.Foreign.UnaryOp.inv $kind)
  | .mulGenerator curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.mulGenerator $curve)
  | .x curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.x $curve)
  | .y curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.UnaryOp.y $curve)

def foreignBinaryOpTerm : Foreign.BinaryOp → CommandElabM (TSyntax `term)
  | .add kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.BinaryOp.add $kind)
  | .sub kind => do
    let kind ← foreignKindTerm kind
    `(Noctium.Foreign.BinaryOp.sub $kind)
  | .mul kind => do
    let kind ← foreignFieldKindTerm kind
    `(Noctium.Foreign.BinaryOp.mul $kind)
  | .ecMul curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.ecMul $curve)
  | .fromCoordinates curve => do
    let curve ← foreignCurveTerm curve
    `(Noctium.Foreign.BinaryOp.fromCoordinates $curve)

private def stringTerm (value : String) : TSyntax `term := ⟨Syntax.mkStrLit value⟩
private def natTerm (value : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString value)⟩

private def foreignPointExprTerm (stx : Syntax) (curve : Foreign.Curve)
    (x y : Nat) : CommandElabM (TSyntax `term) := do
  match Foreign.encodePoint curve (.affine x y) with
  | .ok _ => pure ()
  | .error message => throwErrorAt stx message
  let curve ← foreignCurveTerm curve
  let x := natTerm x
  let y := natTerm y
  `(Noctium.Expr.foreignPoint $curve (Noctium.Foreign.Point.affine $x $y))

private partial def natListTerm : List Nat → CommandElabM (TSyntax `term)
  | [] => `(([] : List Nat))
  | value :: rest => do
    let tail ← natListTerm rest
    `($(natTerm value) :: $tail)

private partial def exprListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Noctium.Expr (Noctium.Ty.bytes 32))))
  | value :: rest => do
    let tail ← exprListTerm rest
    `($value :: $tail)

private partial def sigmaExprListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Sigma Noctium.Expr)))
  | value :: rest => do
    let tail ← sigmaExprListTerm rest
    `($value :: $tail)

private partial def pathKeyListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List Noctium.PathKey))
  | value :: rest => do
    let tail ← pathKeyListTerm rest
    `($value :: $tail)

private partial def stringListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List String))
  | value :: rest => do
    let tail ← stringListTerm rest
    `($value :: $tail)

private partial def nativeExprListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Noctium.Expr Noctium.Ty.native)))
  | value :: rest => do
    let tail ← nativeExprListTerm rest
    `($value :: $tail)

private def spanTerm (stx : Syntax) : CommandElabM (TSyntax `term) := do
  let fileMap ← getFileMap
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  let file ← getFileName
  `({ file := $(stringTerm file), line := $(natTerm pos.line),
      column := $(natTerm (pos.column + 1)) : Noctium.SourceSpan })

private abbrev Bindings := List (String × Ty × TSyntax `term)

private partial def syntaxIdentifiers : Syntax → List String
  | .ident _ _ name _ => [name.toString]
  | .node _ _ children => children.toList.flatMap syntaxIdentifiers
  | _ => []

/-- Whether an expression constant contains a name as a string, or refers to one that does. -/
private partial def constantMentions (environment : Environment) (name : String)
    (constant : Name) : _root_.Bool :=
  (environment.find? constant).any fun info =>
    info.type.isAppOf ``Noctium.Expr &&
      info.value?.any fun value =>
        (value.find? (· == .lit (.strVal name))).isSome ||
          value.getUsedConstants.any (constantMentions environment name)

/-- Whether a term contains a name as a string, in the term or in an expression that it refers to. -/
partial def termMentions (environment : Environment) (name : String) : Syntax → _root_.Bool
  | .ident _ _ written resolved =>
    let constants := written.eraseMacroScopes :: resolved.filterMap fun
      | .decl constant _ => some constant
      | .namespace _ => none
    constants.any (constantMentions environment name)
  | stx@(.node _ _ children) =>
    stx.isStrLit? == some name || children.any (termMentions environment name)
  | .atom .. | .missing => _root_.Bool.false

/-- A name for a new binder that no value in scope binds or reads. It stays as written if it can.

Values are lowered before the binder around them exists. If such a value reads the name, the binder
captures it. If it binds the name, it captures the new reference under it. `Disclosure.origins`
refuses a binder whose name is already in scope. -/
private def freshBinderName (written : String) (values : List (TSyntax `term)) :
    CommandElabM String := do
  let environment ← getEnv
  let mut candidate := written
  let mut suffix := 0
  while values.any (termMentions environment candidate ·.raw) do
    candidate := s!"{written}_local{suffix}"
    suffix := suffix + 1
  return candidate

/-- Bind a value in an expression. The body gets the reference to it. Every binder of this frontend
goes through here. `values` holds the values that the body reads apart from the environment. -/
private def bindExpression (env : Bindings) (written : String) (type : Ty)
    (value : TSyntax `term) (values : List (TSyntax `term))
    (body : TSyntax `term → CommandElabM (α × TSyntax `term)) :
    CommandElabM (α × TSyntax `term) := do
  let name := stringTerm (← freshBinderName written (env.map (·.2.2) ++ values))
  let (result, body) ← body (← `(Noctium.Expr.ref (ty := $(← tyTerm type)) $name))
  return (result, ← `(Noctium.Expr.letE $name $value $body))

private def callExpressions (role : String) (ordered : List (String × Ty))
    (groups : List (String × List (String × Ty)))
    (values : Array (TSyntax `nlcallvalue)) (site : Syntax) :
    CommandElabM (List (String × TSyntax `nlexpr × Ty)) := do
  let mut views := groups
  let grouped := views.flatMap fun (_, fields) => fields.map Prod.fst
  let mut scalars := ordered.filter fun (name, _) => !grouped.contains name
  let mut supplied := []
  for result in values do
    match result with
    | `(nlcallvalue| $label:ident := fields($values,*)) =>
      let labelName := label.getId.toString
      let some fields := views.lookup labelName
        | throwErrorAt label "unknown or repeated aggregate call {role} '{labelName}'"
      if fields.length != values.getElems.size then
        throwErrorAt result "callCommitment field count does not match aggregate {role} '{labelName}'"
      supplied := supplied ++ ((fields.zip values.getElems.toList).map fun ((name, ty), expr) =>
        (name, expr, ty))
      views := views.filter (·.1 != labelName)
    | `(nlcallvalue| $value:nlexpr) =>
      let (name, ty) :: rest := scalars
        | throwErrorAt site "callCommitment {role} count does not match the callee"
      supplied := (name, value, ty) :: supplied
      scalars := rest
    | _ => throwErrorAt result "unsupported call value"
  unless views.isEmpty && scalars.isEmpty do
    throwErrorAt site "callCommitment {role} count does not match the callee"
  ordered.mapM fun (name, _) => do
    let some (value, ty) := supplied.lookup name
      | throwErrorAt site "missing committed {role} field '{name}'"
    pure (name, value, ty)

private def commitmentHashWith (env : Bindings)
    (expected : TSyntax `nlexpr → Ty → Option Name → Option NominalUIntType →
      CommandElabM (TSyntax `term))
    (interface : CallInterface) (opening : TSyntax `nlexpr)
    (inputs outputs : Array (TSyntax `nlcallvalue)) (stx : TSyntax `nlexpr) :
    CommandElabM (Ty × TSyntax `term) := do
  unless interface.argumentNominalFields.isEmpty && interface.resultNominalFields.isEmpty do
    throwErrorAt stx "nominal Field interface values are unsupported in callCommitment"
  let arguments ← callExpressions "argument" interface.argumentFields interface.argumentViews inputs stx
  let results ← callExpressions "result" interface.resultFields interface.resultViews outputs stx
  let argumentPayload := arguments.map fun (name, value, ty) =>
    (value, ty, interface.argumentContractRefs.lookup name,
      interface.argumentNominalUInts.lookup name)
  let resultPayload := results.map fun (name, value, ty) =>
    (value, ty, interface.resultContractRefs.lookup name,
      interface.resultNominalUInts.lookup name)
  let payload := [(opening, Ty.native, none, none)] ++ argumentPayload ++ resultPayload
  let values ← payload.mapM fun (part, ty, contractRef, nominalUInt) =>
    return (← expected part ty contractRef nominalUInt, ty)
  let rec bindFields (index : Nat) (fields : List (TSyntax `term)) :
      List (TSyntax `term × Ty) → CommandElabM (Unit × TSyntax `term)
    | [] => return ((), ← `(Noctium.Expr.transientHash (List.flatten [$(fields.toArray),*])))
    | (value, ty) :: rest =>
      bindExpression env s!"_noctium_call_{index}_0" ty value (fields ++ rest.map (·.1))
        fun reference => do
          bindFields (index + 1) (fields ++ [← `(Noctium.Expr.nativeCallFields $reference)]) rest
  return (.native, (← bindFields 0 [] values).2)

private def diagnosticType : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum =>
    let bits := (maximum + 1).log2
    if 2 ^ bits == maximum + 1 then s!"UInt {bits}" else s!"UIntRange {maximum + 1}"
  | .bytes 32 => "Bytes32"
  | .bytes length => s!"Bytes {length}"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind => kind.sourceName

private def coerceExpression (stx : Syntax) (found target : Ty) (value : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  if found == target then return value
  match found, target with
  | .uint m, .uint n =>
    unless m ≤ n do throwErrorAt stx
      s!"Noctium expression type mismatch; use an explicit narrowing cast. Expected {diagnosticType target}, found {diagnosticType found}.\nhelp: Widen the destination or check the range with cast({diagnosticType target}, value)."
    `(Noctium.Expr.cast $(← tyTerm target) $value)
  | .uint _, .native => `(Noctium.Expr.cast Noctium.Ty.native $value)
  | _, _ =>
    let help := match target with
      | .bool => "Use a Bool condition, for example eq(value, 0) for a number."
      | .bytes 32 => "Supply a Bytes32 value. For a map key, match the type before =>."
      | _ => s!"Supply a {diagnosticType target} expression here."
    throwErrorAt stx s!"Noctium expression type mismatch. Expected {diagnosticType target}, found {diagnosticType found}.\nhelp: {help}"

/-- Check a number literal against a scalar type and give its canonical value. -/
def checkedNumeral (site : TSyntax `num) (type : Ty) : CommandElabM Nat := do
  let value := site.getNat
  match type with
  | .native =>
    unless value < Field.modulus do throwErrorAt site "Native literal is not canonical"
  | .uint maximum =>
    if value > ScalarPolicy.maxUint then
      throwErrorAt site s!"the literal {value} exceeds every UInt; use cast(Native, {value})"
    unless value ≤ maximum do throwErrorAt site "unsigned constant exceeds its type"
  | _ => throwErrorAt site "a number literal needs a UInt or Native type"
  pure value

def takesNumeral : Ty → _root_.Bool
  | .native | .uint _ => _root_.Bool.true
  | _ => _root_.Bool.false

/-- A number literal has type UInt with its own value as the maximum. Beside an operand that it
joins, it takes the operand's type if its value fits. -/
def numeralTypeBeside (value : Nat) : Ty → Ty
  | .native => .native
  | .uint maximum => .uint (max value maximum)
  | _ => .uint value

/-- Both source frontends use the checked scalar join. Compact equality and
lazy conditionals require related operands, unlike eager selection. -/
def sourceScalarJoin (mismatch : String) (stx : TSyntax `nlexpr)
    (left right : Ty) : CommandElabM Ty := do
  match left, right with
  | .native, .uint _ | .uint _, .native =>
    match stx with
    | `(nlexpr| eq($_, $_)) =>
      throwErrorAt stx "mixed Field and UInt equality requires an explicit Field cast"
    | `(nlexpr| ite($_, $_, $_)) =>
      throwErrorAt stx "mixed Field and UInt conditional arms require an explicit Field cast"
    | _ => pure ()
  | _, _ => pure ()
  let some type := Types.scalarLeastUpperBound? left right
    | throwErrorAt stx mismatch
  pure type

private def commonType (stx : TSyntax `nlexpr) (left right : Ty) : CommandElabM Ty :=
  sourceScalarJoin s!"Noctium expression type mismatch. Cannot combine {diagnosticType left} and {diagnosticType right}." stx left right

private def numeralTerm (site : TSyntax `num) (type : Ty) : CommandElabM (TSyntax `term) := do
  let value ← checkedNumeral site type
  match type with
  | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) $(natTerm value))
  | _ => `(Noctium.Expr.native $(natTerm value))

/-- Give a literal operand the type it takes beside the type of the other operand. -/
private def besideType (source : TSyntax `nlexpr) (operand : Ty × TSyntax `term) (other : Ty) :
    CommandElabM (Ty × TSyntax `term) := do
  let `(nlexpr| $number:num) := source | return operand
  let type := numeralTypeBeside number.getNat other
  pure (type, ← numeralTerm number type)

/-- Convert two operands to their common type. -/
private def joinOperands (stx left right : TSyntax `nlexpr)
    (leftOperand rightOperand : Ty × TSyntax `term) :
    CommandElabM (Ty × TSyntax `term × TSyntax `term) := do
  let (leftType, leftTerm) ← besideType left leftOperand rightOperand.1
  let (rightType, rightTerm) ← besideType right rightOperand leftOperand.1
  let type ← commonType stx leftType rightType
  pure (type, ← coerceExpression stx leftType type leftTerm,
    ← coerceExpression stx rightType type rightTerm)

private def wireCodecTerm (type : Ty) : CommandElabM (TSyntax `term) := do
  `((Noctium.Wire.scalarCodec $(← tyTerm type)).get (by decide))

private def scalarSerializeTerm (span : Syntax) (type : Ty) (value : TSyntax `term)
    (length : Nat) : CommandElabM (TSyntax `term) := do
  let some rawWidth := Wire.scalarWidth type
    | throwErrorAt span "serialize requires a scalar or fixed bytes"
  let width := Wire.versionWidth + rawWidth
  unless width ≤ length && length ≤ maxByteOperationLength do
    throwErrorAt span s!"serialize requires a byte length from {width} through {maxByteOperationLength}"
  let codec ← wireCodecTerm type
  `(Noctium.Wire.ScalarCodec.serialize $codec $value $(natTerm length) (by decide))

private def scalarDeserializeTerm (span : Syntax) (type source : Ty)
    (value : TSyntax `term) : CommandElabM (TSyntax `term) := do
  let some rawWidth := Wire.scalarWidth type
    | throwErrorAt span "deserialize requires a scalar or fixed bytes"
  let width := Wire.versionWidth + rawWidth
  let .bytes length := source
    | throwErrorAt span "deserialize requires a Bytes expression"
  unless width ≤ length do
    throwErrorAt span s!"deserialize requires at least {width} bytes"
  `(Noctium.Wire.ScalarCodec.deserialize $(← wireCodecTerm type) $value)

/-- A new partial scalar operation must execute even beneath a total wrapper.
Mark every subtraction conservatively, including total native-field subtraction. -/
private partial def hasPartialScalar (stx : TSyntax `nlexpr) : _root_.Bool :=
  match stx with
  | `(nlexpr| cast($_:nltype, $_:nlexpr)) => Bool.true
  | `(nlexpr| sub($_:nlexpr, $_:nlexpr)) => Bool.true
  | `(nlexpr| inv($_:nlexpr)) => Bool.true
  | `(nlexpr| fromBytes($_:nltype, $_:nlexpr))
  | `(nlexpr| deserialize($_:nltype, $_:nlexpr)) => Bool.true
  | `(nlexpr| serialize($value, $_:num)) => hasPartialScalar value
  | `(nlexpr| toBytes($value, $width:num)) => width.getNat < 32 || hasPartialScalar value
  | `(nlexpr| reduceBytes($_:nltype, $value:nlexpr)) => hasPartialScalar value
  | `(nlexpr| assert($_:nlexpr, $_:str, $_:nlexpr)) => Bool.true
  | `(nlexpr| let $_:ident := $value:nlexpr in $body:nlexpr) =>
    hasPartialScalar value || hasPartialScalar body
  | `(nlexpr| disclose($value)) => hasPartialScalar value
  | `(nlexpr| boolNot($value)) => hasPartialScalar value
  | `(nlexpr| add($a, $b)) | `(nlexpr| mul($a, $b))
  | `(nlexpr| $a:nlexpr $_:nlorder $b:nlexpr)
  | `(nlexpr| eq($a, $b)) | `(nlexpr| boolAnd($a, $b))
  | `(nlexpr| boolOr($a, $b)) | `(nlexpr| andThen($a, $b))
  | `(nlexpr| orElse($a, $b)) | `(nlexpr| boolXor($a, $b))
  | `(nlexpr| poseidon2($_:num, $a, $b)) =>
    hasPartialScalar a || hasPartialScalar b
  | `(nlexpr| persistentHash32($value)) => hasPartialScalar value
  | `(nlexpr| shieldedOutputNonce($value)) => hasPartialScalar value
  | `(nlexpr| shieldedIndexedNonce($index, $nonce)) =>
    hasPartialScalar index || hasPartialScalar nonce
  | `(nlexpr| sha256($value))
  | `(nlexpr| sha512($value)) | `(nlexpr| keccak256($value)) => hasPartialScalar value
  | `(nlexpr| bytes($_:num, $_:str)) => Bool.false
  | `(nlexpr| copyValue($value)) | `(nlexpr| reverseBytes($value)) => hasPartialScalar value
  | `(nlexpr| sliceBytes($_, $_:num, $_:num)) => Bool.true
  | `(nlexpr| concatBytes($left, $right)) =>
    hasPartialScalar left || hasPartialScalar right
  | `(nlexpr| reverseBytes32($value)) => hasPartialScalar value
  | `(nlexpr| persistentHashVector32([$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| tokenType($domain, $contractAddress)) =>
    hasPartialScalar domain || hasPartialScalar contractAddress
  | `(nlexpr| persistentHashNative($value)) => hasPartialScalar value
  | `(nlexpr| persistentHashFab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| transientHashFab($_:ident, $_:ident, [$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| hashToCurveFab($_:ident, $_:ident, [$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| keccak256Fab($_:ident, $_:ident, [$values,*]))
  | `(nlexpr| sha512Fab($_:ident, $_:ident, [$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
    hasPartialScalar opening || values.getElems.toList.any hasPartialScalar
  | `(nlexpr| transientCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
    hasPartialScalar opening || values.getElems.toList.any hasPartialScalar
  | `(nlexpr| persistentHashNativeVector([$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| callCommitment($_:ident, $_:str, $opening, [$inputs,*], [$outputs,*]))
  | `(nlexpr| callCommitment($_:ident, $_:ident, $_:str, $opening, [$inputs,*], [$outputs,*])) =>
    let partialValue (value : TSyntax `nlcallvalue) :=
      match value with
      | `(nlcallvalue| $value:nlexpr) => hasPartialScalar value
      | `(nlcallvalue| $_:ident := fields($values,*)) => values.getElems.any hasPartialScalar
      | _ => Bool.true
    hasPartialScalar opening || inputs.getElems.any partialValue || outputs.getElems.any partialValue
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    values.getElems.toList.any hasPartialScalar
  | `(nlexpr| transientHashValue($value)) => hasPartialScalar value
  | `(nlexpr| persistentHashPoint($point)) => hasPartialScalar point
  | `(nlexpr| hashToCurve([$_,*])) => Bool.true
  | `(nlexpr| toBytes32($value)) => hasPartialScalar value
  | `(nlexpr| byteAt($value, $_:num)) => hasPartialScalar value
  | `(nlexpr| degradeToNative($value)) => hasPartialScalar value
  | `(nlexpr| upgradeFromNative($value)) => hasPartialScalar value
  | `(nlexpr| reduceToJubjubScalar($value))
  | `(nlexpr| jubjubScalarToNative($value))
  | `(nlexpr| jubjubMulGenerator($value))
  | `(nlexpr| jubjubNeg($value))
  | `(nlexpr| jubjubX($value))
  | `(nlexpr| jubjubY($value)) => hasPartialScalar value
  | `(nlexpr| jubjubMul($point, $scalar))
  | `(nlexpr| jubjubAdd($point, $scalar)) =>
    hasPartialScalar point || hasPartialScalar scalar
  | `(nlexpr| jubjubFromCoordinates($_:nlexpr, $_:nlexpr)) => Bool.true
  | `(nlexpr| foreignAdd($_:nlexpr, $_:nlexpr))
  | `(nlexpr| foreignSub($_:nlexpr, $_:nlexpr))
  | `(nlexpr| foreignMul($_:nlexpr, $_:nlexpr))
  | `(nlexpr| foreignNeg($_:nlexpr))
  | `(nlexpr| foreignInv($_:nlexpr))
  | `(nlexpr| curveMul($_:nlexpr, $_:nlexpr))
  | `(nlexpr| curveMulGenerator($_:nlexpr))
  | `(nlexpr| curveX($_:nlexpr))
  | `(nlexpr| curveY($_:nlexpr))
  | `(nlexpr| curveFromCoordinates($_:nlexpr, $_:nlexpr))
  | `(nlexpr| foreignToBytes($_:nlexpr))
  | `(nlexpr| secp256k1EcdsaVerify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
  | `(nlexpr| secp256r1EcdsaVerify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
  | `(nlexpr| ed25519Verify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
  | `(nlexpr| secp256k1EthereumAddress($_:nlexpr)) => Bool.true
  | `(nlexpr| jubjubSchnorrVerify([$_,*], $_:nlexpr, $_:nlexpr, $_:nlexpr)) => Bool.true
  | `(nlexpr| select($c, $a, $b)) | `(nlexpr| ite($c, $a, $b)) =>
    hasPartialScalar c || hasPartialScalar a || hasPartialScalar b
  | _ => Bool.false

private def orderExpression (op : TSyntax `nlorder) (leftType rightType : Ty)
    (left right : TSyntax `term) : CommandElabM (TSyntax `term) := do
  let (.uint _, .uint _) := (leftType, rightType)
    | throwErrorAt op "order comparison requires UInt operands"
  let (reverse, negate) := orderFlags op
  let test ← if reverse then `(Noctium.Expr.ult $right $left) else `(Noctium.Expr.ult $left $right)
  if negate then `(Noctium.Expr.eq $test (Noctium.Expr.bool Bool.false)) else pure test

private partial def expression (env : Bindings) (stx : TSyntax `nlexpr) :
    CommandElabM (Ty × TSyntax `term) := do
  match stx with
  | `(nlexpr| $id:ident) =>
    match env.find? (fun p => p.1 == id.getId.toString) with
    | some (_, ty, value) => pure (ty, value)
    | none =>
      if let .str (.str .anonymous root) _ := id.getId then
        unless env.any (fun p => p.1.startsWith (root ++ ".")) do
          throwErrorAt id s!"unknown Noctium value '{id.getId}'. Use the projection inside the branch where '{root}' is bound"
      throwErrorAt id s!"unknown Noctium value '{id.getId}'{spellingHint id.getId.toString (env.map Prod.fst)}"
  | `(nlexpr| $n:num) => do
    let type := Ty.uint n.getNat
    pure (type, ← numeralTerm n type)
  | `(nlexpr| true) => pure (.bool, ← `(Noctium.Expr.bool Bool.true))
  | `(nlexpr| false) => pure (.bool, ← `(Noctium.Expr.bool Bool.false))
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) => do
    let (valueTy, value) ← expression env value
    let sourceName := id.getId.toString
    bindExpression env sourceName valueTy value [] fun reference =>
      expression ((sourceName, valueTy, reference) :: env) body
  | `(nlexpr| assert($condition, $_:str, $body)) => do
    let condition ← expected env condition .bool
    let (bodyTy, body) ← expression env body
    pure (bodyTy, ← `(Noctium.Expr.assertE $condition $body))
  | `(nlexpr| uint($n:num)) =>
    match ScalarPolicy.validate (.uint n.getNat) with
    | .error message => throwErrorAt stx message
    | .ok _ => pure (.uint n.getNat, ← `(Noctium.Expr.uint $n $n))
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) =>
    let target ← readTy target
    if let `(nlexpr| $n:num) := value then
      if takesNumeral target then return (target, ← numeralTerm n target)
    let (source, value) ← expression env value
    if target.isOpaqueBytes || source.isOpaqueBytes then
      throwErrorAt stx "OpaqueBytes do not support scalar casts"
    if target.isOpaqueString || source.isOpaqueString then
      throwErrorAt stx "OpaqueString does not support scalar casts"
    if target.isJubjub || source.isJubjub || target.isForeign || source.isForeign then
      throwErrorAt stx "curve values require explicit typed conversions"
    if target.isBytes || source.isBytes then
      throwErrorAt stx "byte strings do not support scalar casts"
    pure (target, ← `(Noctium.Expr.cast $(← tyTerm target) $value))
  | `(nlexpr| default($target:nltype)) =>
    let target ← readTy target
    if let .bytes length := target then
      if length > maxByteLiteralLength then
        throwErrorAt stx "byte default exceeds the materialization budget"
    pure (target, ← `(Noctium.GuardedExpression.zeroValue $(← tyTerm target)))
  | `(nlexpr| disclose($value)) =>
    let (ty, value) ← expression env value
    pure (ty, ← `(Noctium.Expr.disclose $(← spanTerm stx) $value))
  | `(nlexpr| add($a, $b)) =>
    arithmetic env stx .add a b
  | `(nlexpr| mul($a, $b)) =>
    arithmetic env stx .mul a b
  | `(nlexpr| sub($a, $b)) =>
    arithmetic env stx .sub a b
  | `(nlexpr| inv($value)) => do
    let (ty, value) ← nativeOperand env value
    unless ty == .native || ty == .jubjubScalar do
      throwErrorAt stx "inv accepts only Native and JubjubScalar values"
    pure (ty, ← `(Noctium.Expr.inv $value))
  | `(nlexpr| toBytes32($value)) => do
    let (source, value) ← expression env value
    unless source == .native || source == .jubjubScalar || source == .jubjubPoint do
      throwErrorAt stx "toBytes32 accepts only Native, JubjubScalar or JubjubPoint"
    pure (.bytes 32, ← `(Noctium.Expr.toBytes32 $value))
  | `(nlexpr| fromBytes($target:nltype, $value)) => do
    let target ← readTy target
    let (length, value) ← byteOperand env stx value
    if let .error message := Wire.canonicalDecoder target length then throwErrorAt stx message
    pure (target, ← `(Noctium.Wire.decodeWith
      (Noctium.Wire.canonicalDecoder $(← tyTerm target) $(natTerm length)) (by decide) $value))
  | `(nlexpr| reduceBytes($target:nltype, $value)) => do
    let target ← readTy target
    let (length, value) ← byteOperand env stx value
    if let .error message := Wire.reducingDecoder target length then throwErrorAt stx message
    pure (target, ← `(Noctium.Wire.decodeWith
      (Noctium.Wire.reducingDecoder $(← tyTerm target) $(natTerm length)) (by decide) $value))
  | `(nlexpr| serialize($value, $size:num)) => do
    let (ty, value) ← expression env value
    let length := size.getNat
    pure (.bytes length, ← scalarSerializeTerm size ty value length)
  | `(nlexpr| toBytes($value, $size:num)) => do
    let (source, value) ← expression env value
    let length := size.getNat
    let target ← match Wire.numericBytesTarget source length with
      | .ok target => pure target
      | .error message => throwErrorAt stx message
    let value ← if target == source then pure value
      else `(Noctium.Expr.cast $(← tyTerm target) $value)
    let codec ← wireCodecTerm target
    pure (.bytes length, ← `(Noctium.Wire.ScalarCodec.encodeFrame $codec $value
      $(natTerm length) (by decide)))
  | `(nlexpr| deserialize($target:nltype, $value)) => do
    let ty ← readTy target
    let (sourceTy, value) ← expression env value
    pure (ty, ← scalarDeserializeTerm target ty sourceTy value)
  | `(nlexpr| byteAt($value, $index:num)) => do
    let (valueTy, value) ← expression env value
    let .bytes length := valueTy
      | throwErrorAt stx "byteAt requires a Bytes expression"
    unless length ≤ Noctium.maxBytesLength do
      throwErrorAt stx s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
    unless index.getNat < length do
      throwErrorAt index s!"byte index must be less than the byte string length {length}"
    pure (.uint 255, ← `(Noctium.Expr.bytesAt $value $(natTerm index.getNat)))
  | `(nlexpr| $left:nlexpr $op:nlorder $right:nlexpr) => do
    let (ta, a) ← expression env left
    let (tb, b) ← expression env right
    pure (.bool, ← orderExpression op ta tb a b)
  | `(nlexpr| eq($left, $right)) =>
    let (ta, a) ← expression env left
    let (tb, b) ← expression env right
    if ta.isBytes || tb.isBytes then do
      if ta == .bytes 32 || tb == .bytes 32 then do
        unless ta == .bytes 32 && tb == .bytes 32 do
          let mismatch := if ta == .bytes 32 then right else left
          throwErrorAt mismatch s!"eq compares {diagnosticType ta} with {diagnosticType tb}.\nhelp: Compare two Bytes32 values, for example a hash and a stored hash."
        let aHigh ← `(Noctium.Expr.bytesField $a 0)
        let bHigh ← `(Noctium.Expr.bytesField $b 0)
        let aLow ← `(Noctium.Expr.bytesField $a 1)
        let bLow ← `(Noctium.Expr.bytesField $b 1)
        let highEqual ← `(Noctium.Expr.eq $aHigh $bHigh)
        let lowEqual ← `(Noctium.Expr.eq $aLow $bLow)
        let falseValue ← `(Noctium.Expr.bool Bool.false)
        pure (.bool, ← `(Noctium.Expr.select $highEqual $lowEqual $falseValue))
      else do
        let .bytes length := ta
          | throwErrorAt stx "byte equality requires two same-length Bytes expressions"
        unless tb == .bytes length do
          throwErrorAt stx "byte equality requires two same-length Bytes expressions"
        if length == 0 then do
          bindExpression env "$byteEq0" ta a [b] fun _ =>
            bindExpression env "$byteEq1" tb b [] fun _ =>
              return (.bool, ← `(Noctium.Expr.bool Bool.true))
        else do
          unless bytesChunkCount length ≤ nativeOperandLimit do
            throwErrorAt stx "byte equality exceeds the native operand budget"
          let mut equal ← `(Noctium.Expr.bool Bool.true)
          for chunk in List.range (bytesChunkCount length) do
            let aField ← `(Noctium.Expr.bytesField $a $(natTerm chunk))
            let bField ← `(Noctium.Expr.bytesField $b $(natTerm chunk))
            let chunkEqual ← `(Noctium.Expr.eq $aField $bField)
            equal ← `(Noctium.Expr.select $chunkEqual $equal (Noctium.Expr.bool Bool.false))
          pure (.bool, equal)
    else do
      let (_, a, b) ← joinOperands stx left right (ta, a) (tb, b)
      pure (.bool, ← `(Noctium.Expr.eq $a $b))
  | `(nlexpr| boolAnd($left, $right)) => do
    let left ← expected env left .bool
    let right ← expected env right .bool
    pure (.bool, ← `(Noctium.Expr.boolAnd $left $right))
  | `(nlexpr| boolOr($left, $right)) => do
    let left ← expected env left .bool
    let right ← expected env right .bool
    pure (.bool, ← `(Noctium.Expr.boolOr $left $right))
  | `(nlexpr| boolNot($value)) => do
    let value ← expected env value .bool
    pure (.bool, ← `(Noctium.Expr.boolXor $value (Noctium.Expr.bool Bool.true)))
  | `(nlexpr| andThen($left, $right)) => do
    let left ← expected env left .bool
    let (rightTy, right) ← expression env right
    unless rightTy == .bool do throwErrorAt stx "andThen requires a Bool right operand"
    bindExpression env "$lazyBool" .bool left [right] fun leftRef => do
      let safeRight ← `(Noctium.GuardedExpression.totalize $leftRef $right)
      let falseValue ← `(Noctium.Expr.bool Bool.false)
      return (.bool, ← `(Noctium.Expr.select $leftRef $safeRight $falseValue))
  | `(nlexpr| orElse($left, $right)) => do
    let left ← expected env left .bool
    let (rightTy, right) ← expression env right
    unless rightTy == .bool do throwErrorAt stx "orElse requires a Bool right operand"
    bindExpression env "$lazyBool" .bool left [right] fun leftRef => do
      let inactiveRightGuard ← `(Noctium.Expr.eq $leftRef (Noctium.Expr.bool Bool.false))
      let safeRight ← `(Noctium.GuardedExpression.totalize $inactiveRightGuard $right)
      let trueValue ← `(Noctium.Expr.bool Bool.true)
      return (.bool, ← `(Noctium.Expr.select $leftRef $trueValue $safeRight))
  | `(nlexpr| boolXor($left, $right)) => do
    let left ← expected env left .bool
    let right ← expected env right .bool
    pure (.bool, ← `(Noctium.Expr.boolXor $left $right))
  | `(nlexpr| select($c, $a, $b)) =>
    let c ← expected env c .bool
    let (ty, a, b) ← joinOperands stx a b (← expression env a) (← expression env b)
    pure (ty, ← `(Noctium.Expr.select $c $a $b))
  | `(nlexpr| ite($condition, $thenValue, $elseValue)) => do
    let condition ← expected env condition .bool
    let (ty, thenValue, elseValue) ← joinOperands stx thenValue elseValue
      (← expression env thenValue) (← expression env elseValue)
    bindExpression env "$lazyBool" .bool condition [thenValue, elseValue]
      fun conditionRef => do
        let inactiveGuard ← `(Noctium.Expr.eq $conditionRef (Noctium.Expr.bool Bool.false))
        let safeThen ← `(Noctium.GuardedExpression.totalize $conditionRef $thenValue)
        let safeElse ← `(Noctium.GuardedExpression.totalize $inactiveGuard $elseValue)
        return (ty, ← `(Noctium.Expr.select $conditionRef $safeThen $safeElse))
  | `(nlexpr| poseidon2($domain:num, $a, $b)) =>
    let a ← expected env a .native
    let b ← expected env b .native
    pure (.native, ← `(Noctium.Expr.poseidon2 $domain $a $b))
  | `(nlexpr| persistentHash32($value)) => do
    let (valueTy, term) ← expression env value
    unless valueTy == .bytes 32 do
      throwErrorAt value s!"persistentHash32 expects Bytes32, found {diagnosticType valueTy}.\nhelp: Pass the 32-byte value you want to hash."
    pure (.bytes 32, ← `(Noctium.Expr.persistentHash32 $term))
  | `(nlexpr| sha256($value)) => do
    let (valueTy, value) ← expression env value
    let .bytes _ := valueTy
      | throwErrorAt stx "sha256 requires a Bytes expression"
    pure (.bytes 32, ← `(Noctium.Expr.sha256 $value))
  | `(nlexpr| sha512($value)) => do
    let (valueTy, value) ← expression env value
    let .bytes _ := valueTy
      | throwErrorAt stx "sha512 requires a Bytes expression"
    pure (.bytes 64, ← `(Noctium.Expr.sha512 $value))
  | `(nlexpr| sha512Fab($environment:ident, $type:ident, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let sourceValues := values.getElems.toList
    unless !sourceValues.isEmpty && sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"sha512Fab requires 1 to {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.bytes 64, ← `(Noctium.Expr.sha512Fab $environmentTerm $typeTerm $valueList))
  | `(nlexpr| keccak256Fab($environment:ident, $type:ident, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let sourceValues := values.getElems.toList
    unless !sourceValues.isEmpty && sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"keccak256Fab requires 1 to {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.bytes 32, ← `(Noctium.Expr.keccak256Fab $environmentTerm $typeTerm $valueList))
  | `(nlexpr| keccak256($value)) => do
    let (valueTy, value) ← expression env value
    match valueTy with
    | .bytes _ => pure (.bytes 32, ← `(Noctium.Expr.keccak256 $value))
    | .native => do
      let environment ← `(({} : Noctium.Types.CompositeEnv))
      let nativeType ← tyTerm .native
      let payloadType ← `(Noctium.Types.CompositeType.tuple
        [Noctium.Types.CompositeType.scalar $nativeType])
      let payloadValue ← `(Sigma.mk $nativeType $value)
      let payloadValues ← sigmaExprListTerm [payloadValue]
      pure (.bytes 32, ← `(Noctium.Expr.keccak256Fab $environment $payloadType $payloadValues))
    | .foreign (.point .secp256k1) =>
      pure (.bytes 32, ← `(Noctium.Expr.keccak256Secp256k1Point $value))
    | .foreign (.point _) => throwErrorAt stx "keccak256 point overload supports Secp256k1Point"
    | _ => throwErrorAt stx "keccak256 requires a Bytes, Native, or Secp256k1Point expression"
  | `(nlexpr| secp256k1EcdsaVerify($msgHash, $r, $s, $pk)) => do
    let msgHash ← expected env msgHash (.bytes 32)
    let r ← expected env r (.foreign (.scalar .secp256k1))
    let s ← expected env s (.foreign (.scalar .secp256k1))
    let pk ← expected env pk (.foreign (.point .secp256k1))
    pure (.bool, ← `(Noctium.Crypto.secp256k1EcdsaVerify $msgHash $r $s $pk))
  | `(nlexpr| secp256r1EcdsaVerify($msgHash, $r, $s, $pk)) => do
    let msgHash ← expected env msgHash (.bytes 32)
    let r ← expected env r (.foreign (.scalar .secp256r1))
    let s ← expected env s (.foreign (.scalar .secp256r1))
    let pk ← expected env pk (.foreign (.point .secp256r1))
    pure (.bool, ← `(Noctium.Crypto.secp256r1EcdsaVerify $msgHash $r $s $pk))
  | `(nlexpr| jubjubSchnorrVerify([$message,*], $announcement, $response, $pk)) => do
    let sourceMessages := message.getElems.toList
    unless sourceMessages.length ≤ maxSchnorrMessageFields do
      throwErrorAt stx s!"jubjubSchnorrVerify message exceeds {maxSchnorrMessageFields} Native fields"
    let messages ← sourceMessages.mapM fun value => expected env value .native
    let messageList ← nativeExprListTerm messages
    let announcement ← expected env announcement .jubjubPoint
    let response ← expected env response .jubjubScalar
    let pk ← expected env pk .jubjubPoint
    if sourceMessages.length + 4 > Types.maxCryptoOperands then
      -- Bind both points once so each coordinate pair has a checked identity,
      -- including when the caller supplies a compound point expression.
      return ← bindExpression env "$schnorrR" .jubjubPoint announcement
        [messageList, response, pk] fun announcement =>
          bindExpression env "$schnorrKey" .jubjubPoint pk
            [messageList, response, announcement] fun pk =>
              return (.bool, ← `(Noctium.Crypto.jubjubSchnorrVerify $messageList
                $announcement $response $pk))
    pure (.bool, ← `(Noctium.Crypto.jubjubSchnorrVerify $messageList $announcement $response $pk))
  | `(nlexpr| ed25519Verify($message, $r, $s, $pk)) => do
    let (messageTy, message) ← expression env message
    let .bytes length := messageTy
      | throwErrorAt stx "ed25519Verify requires a Bytes message"
    unless length ≤ Crypto.maxEd25519MessageBytes do
      throwErrorAt stx s!"ed25519Verify message exceeds {Crypto.maxEd25519MessageBytes} bytes"
    let r ← expected env r (.foreign (.point .curve25519))
    let s ← expected env s (.foreign (.scalar .curve25519))
    let pk ← expected env pk (.foreign (.point .curve25519))
    pure (.bool, ← `(Noctium.Crypto.ed25519Verify $message $r $s $pk))
  | `(nlexpr| secp256k1EthereumAddress($pk)) => do
    let pk ← expected env pk (.foreign (.point .secp256k1))
    pure (.bytes 20, ← `(Noctium.Crypto.secp256k1EthereumAddress $pk))
  | `(nlexpr| bytes($length:num, $literal:str)) => do
    let length := length.getNat
    if length > Noctium.maxBytesLength then
      throwErrorAt stx s!"byte string length exceeds the maximum of {Noctium.maxBytesLength}"
    let bytes := literal.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > length then
      throwErrorAt literal s!"byte string literal exceeds its declared length {length}"
    if length > maxByteLiteralLength then
      throwErrorAt stx "byte literal exceeds the materialization budget"
    let values ← natListTerm (bytes ++ List.replicate (length - bytes.length) 0)
    pure (.bytes length, ← `(Noctium.Expr.bytesLiteral $(natTerm length) $values))
  | `(nlexpr| copyValue($value)) => do
    let (ty, value) ← expression env value
    pure (ty, ← `(Noctium.Expr.copyValue $value))
  | `(nlexpr| upgradeFromNative($value)) => do
    let value ← expected env value .native
    pure (.bytes 32, ← `(Noctium.Wire.upgradeFromNative $value))
  | `(nlexpr| reverseBytes($value)) => do
    let (valueTy, value) ← expression env value
    let .bytes _ := valueTy
      | throwErrorAt stx "reverseBytes requires a Bytes expression"
    pure (valueTy, ← `(Noctium.Expr.reverseBytes $value))
  | `(nlexpr| sliceBytes($value, $start:num, $stop:num)) => do
    let (valueTy, value) ← expression env value
    let .bytes length := valueTy
      | throwErrorAt stx "sliceBytes requires a Bytes expression"
    let start := start.getNat
    let stop := stop.getNat
    unless start ≤ stop && stop ≤ length do
      throwErrorAt stx s!"byte slice bounds must satisfy 0 ≤ start ≤ end ≤ {length}"
    pure (.bytes (stop - start), ← `(Noctium.Expr.sliceBytes $value $(natTerm start) $(natTerm stop)))
  | `(nlexpr| concatBytes($left, $right)) => do
    let (leftTy, left) ← expression env left
    let (rightTy, right) ← expression env right
    let (.bytes leftLength, .bytes rightLength) := (leftTy, rightTy)
      | throwErrorAt stx "concatBytes requires two Bytes expressions"
    let length := leftLength + rightLength
    if length > Noctium.maxByteSequenceOperationLength then
      throwErrorAt stx s!"concatenated byte string length exceeds the maximum of {Noctium.maxByteSequenceOperationLength}"
    pure (.bytes length, ← `(Noctium.Expr.concatBytes $left $right))
  | `(nlexpr| reverseBytes32($value)) => do
    let value ← expected env value (.bytes 32)
    pure (.bytes 32, ← `(Noctium.Expr.reverseBytes32 $value))
  | `(nlexpr| shieldedOutputNonce($value)) => do
    let value ← expected env value (.bytes 32)
    pure (.bytes 32, ← `(Noctium.Wire.shieldedOutputNonce $value))
  | `(nlexpr| shieldedBurnKey()) =>
    pure (.bytes 32, ← `(Noctium.shieldedBurnAddress.recipient))
  | `(nlexpr| shieldedIndexedNonce($index, $nonce)) => do
    let index ← expected env index (.uint (2 ^ 128 - 1))
    let nonce ← expected env nonce (.bytes 32)
    pure (.bytes 32, ← `(Noctium.Wire.shieldedIndexedNonce $index $nonce))
  | `(nlexpr| bytes32($literal:str)) => do
    let bytes := literal.getString.toUTF8.data.toList.map UInt8.toNat
    if bytes.length > 32 then throwErrorAt stx "Bytes32 string literal exceeds 32 UTF-8 bytes"
    let padded := bytes ++ List.replicate (32 - bytes.length) 0
    let values ← natListTerm padded
    pure (.bytes 32, ← `(Noctium.Expr.bytes32Literal $values))
  | `(nlexpr| nativeToken()) | `(nlexpr| tokenType($_:nlexpr, $_:nlexpr)) => do
    let some expanded ← expandTokenHelperSyntax stx
      | throwErrorAt stx "token helper expansion failed"
    expression env expanded
  | `(nlexpr| persistentHashVector32([$values,*])) => do
    let expressions ← values.getElems.toList.mapM fun value => do
      let (valueTy, value) ← expression env value
      unless valueTy == .bytes 32 do
        throwErrorAt value "persistentHashVector32 accepts only Bytes32 elements"
      pure value
    unless expressions.length ≥ 1 && expressions.length ≤ 32 do
      throwErrorAt stx "persistentHashVector32 requires 1 to 32 Bytes32 elements"
    let valueList ← exprListTerm expressions
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashVector32 $valueList))
  | `(nlexpr| persistentHashNative($value)) => do
    let (valueTy, value) ← nativeOperand env value
    unless valueTy == .native do
      throwErrorAt stx "persistentHashNative requires a Native field expression"
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashNative $value))
  | `(nlexpr| persistentHashFab($environment:ident, $type:ident, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"persistentHashFab accepts at most {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashFab $environmentTerm $typeTerm $valueList))
  | `(nlexpr| transientHashFab($environment:ident, $type:ident, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.maxCryptoOperands do
      throwErrorAt stx "transientHashFab accepts at most 1024 logical leaf values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.native, ← `(Noctium.Expr.transientHashFab $environmentTerm $typeTerm $valueList))
  | `(nlexpr| persistentCommitFab($environment:ident, $type:ident, $opening, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let opening ← expected env opening (.bytes 32)
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"persistentCommitFab accepts at most {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.bytes 32, ← `(Noctium.Expr.persistentCommitFab $environmentTerm $typeTerm $opening $valueList))
  | `(nlexpr| transientCommitFab($environment:ident, $type:ident, $opening, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let opening ← expected env opening .native
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"transientCommitFab accepts at most {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.native, ← `(Noctium.Expr.transientCommitFab $environmentTerm $typeTerm $opening $valueList))
  | `(nlexpr| persistentHashNativeVector([$values,*])) => do
    let expressions ← values.getElems.toList.mapM fun value => do
      let (valueTy, value) ← nativeOperand env value
      unless valueTy == .native do
        throwErrorAt value "persistentHashNativeVector accepts only Native fields"
      pure value
    unless expressions.length ≥ 1 && expressions.length ≤ 32 do
      throwErrorAt stx "persistentHashNativeVector requires 1 to 32 Native fields"
    let valueList ← nativeExprListTerm expressions
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashNativeVector $valueList))
  | `(nlexpr| callCommitment($callee:ident, $interface:ident, $entrypoint:str,
      $opening, [$inputs,*], [$outputs,*])) => do
    let contract ← liftCoreM <| resolveGlobalConstNoOverload callee
    let interfaceName ← liftCoreM <| resolveGlobalConstNoOverload interface
    let implementations := interfaceImplementationRegistry.getState (← getEnv)
    unless implementations.any (fun item =>
        item.contract == contract && item.interface == interfaceName) do
      throwErrorAt interface s!"contract '{contract}' does not implement interface '{interfaceName}'"
    let interfaces := callInterfaceRegistry.getState (← getEnv)
    let some interface := interfaces.find? (fun item =>
        item.contract == interfaceName && item.operation == entrypoint.getString)
      | throwErrorAt entrypoint s!"interface '{interfaceName}' has no entry '{entrypoint.getString}'"
    commitmentHash env interface opening inputs.getElems outputs.getElems stx
  | `(nlexpr| callCommitment($callee:ident, $entrypoint:str, $opening, [$inputs,*], [$outputs,*])) => do
    let contract ← liftCoreM <| resolveGlobalConstNoOverload callee
    let envState ← getEnv
    unless (contractRegistry.getState envState).contains contract do
      throwErrorAt callee "callCommitment requires a declared callee contract"
    let interfaces := callInterfaceRegistry.getState envState
    let some interface := interfaces.find? (fun item =>
        item.contract == contract && item.operation == entrypoint.getString)
      | throwErrorAt entrypoint "callCommitment requires a declared callee entrypoint"
    commitmentHash env interface opening inputs.getElems outputs.getElems stx
  | `(nlexpr| transientHashNativeVector([$values,*])) => do
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.maxCryptoOperands do
      throwErrorAt stx s!"transient hash input count exceeds the maximum of {Types.maxCryptoOperands}"
    let values ← sourceValues.mapM fun value => do
      let (valueTy, expression) ← nativeOperand env value
      unless valueTy == .native do
        throwErrorAt value "transientHashNativeVector accepts only Native fields"
      pure expression
    let valueList ← nativeExprListTerm values
    pure (.native, ← `(Noctium.Expr.transientHash $valueList))
  | `(nlexpr| transientHashValue($source)) => do
    let (ty, value) ← nativeOperand env source
    unless (ScalarPolicy.validate ty.scalarKind).isOk do
      throwErrorAt source "transientHashValue requires Native, Bool or UInt"
    let value ← if ty == .native then pure value else `(Noctium.Expr.cast Noctium.Ty.native $value)
    pure (.native, ← `(Noctium.Expr.transientHash [$value]))
  | `(nlexpr| persistentHashPoint($point)) => do
    let point ← expected env point .jubjubPoint
    let x ← `(Noctium.Expr.jubjubCoordinate $point 0)
    let y ← `(Noctium.Expr.jubjubCoordinate $point 1)
    let valueList ← nativeExprListTerm [x, y]
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashNativeVector $valueList))
  | `(nlexpr| degradeToNative($value)) => do
    let (valueTy, value) ← expression env value
    unless valueTy == .bytes 32 do
      throwErrorAt stx "degradeToNative requires a Bytes32 expression"
    -- Match the ledger's transient-crypto degradation, which takes field_vec()[1].
    pure (.native, ← `(Noctium.Expr.bytesField $value 1))
  | `(nlexpr| reduceToJubjubScalar($value)) => do
    let value ← expected env value .native
    pure (.jubjubScalar, ← `(Noctium.Expr.jubjubScalarFromNative $value))
  | `(nlexpr| jubjubScalarToNative($value)) => do
    let value ← expected env value .jubjubScalar
    pure (.native, ← `(Noctium.Expr.jubjubScalarToNative $value))
  | `(nlexpr| jubjubMulGenerator($scalar)) => do
    let scalar ← expected env scalar .jubjubScalar
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubMulGenerator $scalar))
  | `(nlexpr| jubjubMul($point, $scalar)) => do
    let point ← expected env point .jubjubPoint
    let scalar ← expected env scalar .jubjubScalar
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubMul $point $scalar))
  | `(nlexpr| jubjubAdd($left, $right)) => do
    let left ← expected env left .jubjubPoint
    let right ← expected env right .jubjubPoint
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubAdd $left $right))
  | `(nlexpr| jubjubNeg($point)) => do
    let point ← expected env point .jubjubPoint
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubNeg $point))
  | `(nlexpr| jubjubX($point)) => do
    let point ← expected env point .jubjubPoint
    pure (.native, ← `(Noctium.Expr.jubjubCoordinate $point 0))
  | `(nlexpr| jubjubY($point)) => do
    let point ← expected env point .jubjubPoint
    pure (.native, ← `(Noctium.Expr.jubjubCoordinate $point 1))
  | `(nlexpr| jubjubFromCoordinates($x, $y)) => do
    let x ← expected env x .native
    let y ← expected env y .native
    pure (.jubjubPoint, ← `(Noctium.Expr.jubjubFromCoordinates $x $y))
  | `(nlexpr| secp256k1Base($value:num)) => do
    unless value.getNat < Foreign.Curve.baseModulus .secp256k1 do
      throwErrorAt value "Secp256k1Base literal is not canonical"
    pure (.foreign (.base .secp256k1), ← `(Noctium.Expr.foreignBase Noctium.Foreign.Curve.secp256k1 $value))
  | `(nlexpr| secp256k1Scalar($value:num)) => do
    unless value.getNat < Foreign.Curve.scalarModulus .secp256k1 do
      throwErrorAt value "Secp256k1Scalar literal is not canonical"
    pure (.foreign (.scalar .secp256k1), ← `(Noctium.Expr.foreignScalar Noctium.Foreign.Curve.secp256k1 $value))
  | `(nlexpr| secp256k1Point($x:num, $y:num)) => do
    let point ← foreignPointExprTerm stx .secp256k1 x.getNat y.getNat
    pure (.foreign (.point .secp256k1), point)
  | `(nlexpr| secp256k1Identity()) =>
    pure (.foreign (.point .secp256k1), ← `(Noctium.Expr.foreignIdentity Noctium.Foreign.Curve.secp256k1))
  | `(nlexpr| secp256r1Base($value:num)) => do
    unless value.getNat < Foreign.Curve.baseModulus .secp256r1 do
      throwErrorAt value "Secp256r1Base literal is not canonical"
    pure (.foreign (.base .secp256r1), ← `(Noctium.Expr.foreignBase Noctium.Foreign.Curve.secp256r1 $value))
  | `(nlexpr| secp256r1Scalar($value:num)) => do
    unless value.getNat < Foreign.Curve.scalarModulus .secp256r1 do
      throwErrorAt value "Secp256r1Scalar literal is not canonical"
    pure (.foreign (.scalar .secp256r1), ← `(Noctium.Expr.foreignScalar Noctium.Foreign.Curve.secp256r1 $value))
  | `(nlexpr| secp256r1Point($x:num, $y:num)) => do
    let point ← foreignPointExprTerm stx .secp256r1 x.getNat y.getNat
    pure (.foreign (.point .secp256r1), point)
  | `(nlexpr| secp256r1Identity()) =>
    pure (.foreign (.point .secp256r1), ← `(Noctium.Expr.foreignIdentity Noctium.Foreign.Curve.secp256r1))
  | `(nlexpr| curve25519Base($value:num)) => do
    unless value.getNat < Foreign.Curve.baseModulus .curve25519 do
      throwErrorAt value "Curve25519Base literal is not canonical"
    pure (.foreign (.base .curve25519), ← `(Noctium.Expr.foreignBase Noctium.Foreign.Curve.curve25519 $value))
  | `(nlexpr| curve25519Scalar($value:num)) => do
    unless value.getNat < Foreign.Curve.scalarModulus .curve25519 do
      throwErrorAt value "Curve25519Scalar literal is not canonical"
    pure (.foreign (.scalar .curve25519), ← `(Noctium.Expr.foreignScalar Noctium.Foreign.Curve.curve25519 $value))
  | `(nlexpr| curve25519Point($x:num, $y:num)) => do
    let point ← foreignPointExprTerm stx .curve25519 x.getNat y.getNat
    pure (.foreign (.point .curve25519), point)
  | `(nlexpr| curve25519Identity()) =>
    pure (.foreign (.point .curve25519), ← `(Noctium.Expr.foreignIdentity Noctium.Foreign.Curve.curve25519))
  | `(nlexpr| foreignAdd($left, $right)) => do
    let (leftTy, left) ← expression env left
    let (rightTy, right) ← expression env right
    let (.foreign kind, .foreign rightKind) := (leftTy, rightTy)
      | throwErrorAt stx "foreignAdd requires two foreign values"
    unless kind == rightKind do throwErrorAt stx "foreignAdd requires matching curve and role"
    let operation ← foreignBinaryOpTerm (.add kind)
    pure (.foreign kind, ← `(Noctium.Expr.foreignBinary $operation $left $right))
  | `(nlexpr| foreignSub($left, $right)) => do
    let (leftTy, left) ← expression env left
    let (rightTy, right) ← expression env right
    let (.foreign kind, .foreign rightKind) := (leftTy, rightTy)
      | throwErrorAt stx "foreignSub requires two foreign values"
    unless kind == rightKind do throwErrorAt stx "foreignSub requires matching curve and role"
    let operation ← foreignBinaryOpTerm (.sub kind)
    pure (.foreign kind, ← `(Noctium.Expr.foreignBinary $operation $left $right))
  | `(nlexpr| foreignMul($left, $right)) => do
    let (leftTy, left) ← expression env left
    let (rightTy, right) ← expression env right
    let (.foreign kind, .foreign rightKind) := (leftTy, rightTy)
      | throwErrorAt stx "foreignMul requires two foreign field values"
    unless kind == rightKind do throwErrorAt stx "foreignMul requires matching curve and field role"
    let some fieldKind := kind.fieldKind?
      | throwErrorAt stx "foreignMul does not accept point values"
    let operation ← foreignBinaryOpTerm (.mul fieldKind)
    pure (.foreign kind, ← `(Noctium.Expr.foreignBinary $operation $left $right))
  | `(nlexpr| foreignNeg($value)) => do
    let (ty, value) ← expression env value
    let .foreign kind := ty
      | throwErrorAt stx "foreignNeg requires a foreign value"
    let operation ← foreignUnaryOpTerm (.neg kind)
    pure (ty, ← `(Noctium.Expr.foreignUnary $operation $value))
  | `(nlexpr| foreignInv($value)) => do
    let (ty, value) ← expression env value
    let .foreign kind := ty
      | throwErrorAt stx "foreignInv requires a foreign field value"
    let some fieldKind := kind.fieldKind?
      | throwErrorAt stx "foreignInv does not accept point values"
    let operation ← foreignUnaryOpTerm (.inv fieldKind)
    pure (ty, ← `(Noctium.Expr.foreignUnary $operation $value))
  | `(nlexpr| curveMul($point, $scalar)) => do
    let (pointTy, point) ← expression env point
    let (scalarTy, scalar) ← expression env scalar
    let .foreign (.point curve) := pointTy
      | throwErrorAt point "curveMul requires a curve point as its first argument"
    let .foreign (.scalar scalarCurve) := scalarTy
      | throwErrorAt scalar "curveMul requires a matching curve scalar"
    unless curve == scalarCurve do throwErrorAt stx "curveMul requires matching curve families"
    let operation ← foreignBinaryOpTerm (.ecMul curve)
    pure (pointTy, ← `(Noctium.Expr.foreignBinary $operation $point $scalar))
  | `(nlexpr| curveMulGenerator($scalar)) => do
    let (scalarTy, scalar) ← expression env scalar
    let .foreign (.scalar curve) := scalarTy
      | throwErrorAt stx "curveMulGenerator requires a foreign curve scalar"
    let operation ← foreignUnaryOpTerm (.mulGenerator curve)
    pure (.foreign (.point curve), ← `(Noctium.Expr.foreignUnary $operation $scalar))
  | `(nlexpr| curveX($point)) => do
    let (pointTy, point) ← expression env point
    let .foreign (.point curve) := pointTy
      | throwErrorAt stx "curveX requires a foreign curve point"
    let operation ← foreignUnaryOpTerm (.x curve)
    pure (.foreign (.base curve), ← `(Noctium.Expr.foreignUnary $operation $point))
  | `(nlexpr| curveY($point)) => do
    let (pointTy, point) ← expression env point
    let .foreign (.point curve) := pointTy
      | throwErrorAt stx "curveY requires a foreign curve point"
    let operation ← foreignUnaryOpTerm (.y curve)
    pure (.foreign (.base curve), ← `(Noctium.Expr.foreignUnary $operation $point))
  | `(nlexpr| curveFromCoordinates($x, $y)) => do
    let (xTy, x) ← expression env x
    let (yTy, y) ← expression env y
    let (.foreign (.base curve), .foreign (.base yCurve)) := (xTy, yTy)
      | throwErrorAt stx "curveFromCoordinates requires two foreign base-field values"
    unless curve == yCurve do throwErrorAt stx "curveFromCoordinates requires matching curve families"
    let operation ← foreignBinaryOpTerm (.fromCoordinates curve)
    pure (.foreign (.point curve), ← `(Noctium.Expr.foreignBinary $operation $x $y))
  | `(nlexpr| foreignToBytes($value)) => do
    let (valueTy, value) ← expression env value
    let .foreign kind := valueTy
      | throwErrorAt stx "foreignToBytes requires a foreign curve value"
    pure (.bytes kind.byteLength, ← `(Noctium.Expr.foreignToBytes $value))
  | `(nlexpr| hashToCurve([$values,*])) => do
    let sourceValues := values.getElems.toList
    unless sourceValues.length ≤ Types.maxCryptoOperands do
      throwErrorAt stx s!"hashToCurve input count exceeds the maximum of {Types.maxCryptoOperands}"
    let values ← sourceValues.mapM fun value => expected env value .native
    let valueList ← nativeExprListTerm values
    pure (.jubjubPoint, ← `(Noctium.Expr.hashToCurve $valueList))
  | `(nlexpr| hashToCurveFab($environment:ident, $type:ident, [$values,*])) => do
    let environmentName ← liftCoreM <| resolveGlobalConstNoOverload environment
    let typeName ← liftCoreM <| resolveGlobalConstNoOverload type
    let environmentTerm : TSyntax `term := ⟨mkIdent environmentName⟩
    let typeTerm : TSyntax `term := ⟨mkIdent typeName⟩
    let sourceValues := values.getElems.toList
    unless !sourceValues.isEmpty && sourceValues.length ≤ Types.defaultLimits.maxExpandedNodes do
      throwErrorAt stx s!"hashToCurveFab requires 1 to {Types.defaultLimits.maxExpandedNodes} values"
    let encodedValues ← sourceValues.mapM (typedLeaf env)
    let valueList ← sigmaExprListTerm encodedValues
    pure (.jubjubPoint, ← `(Noctium.Expr.hashToCurveFab $environmentTerm $typeTerm $valueList))
  | _ =>
    if stx.raw[0].isIdent && stx.raw[1].isToken "(" then
      let name := stx.raw[0].getId.toString
      let hint := if name.toLower.contains "hash" then
          "\nhelp: For a hash of Bytes32 use persistentHash32(...)."
        else ""
      throwErrorAt stx.raw[0] s!"Unknown function '{name}'.{hint}"
    throwErrorAt stx "unsupported Noctium expression"
where
  nativeOperand (env : Bindings) (stx : TSyntax `nlexpr) : CommandElabM (Ty × TSyntax `term) := do
    if let `(nlexpr| $n:num) := stx then return (.native, ← numeralTerm n .native)
    expression env stx
  typedLeaf (env : Bindings) (stx : TSyntax `nlexpr) : CommandElabM (TSyntax `term) := do
    if let `(nlexpr| $n:num) := stx then
      throwErrorAt stx s!"a literal here needs its leaf type, for example cast(Native, {n.getNat})"
    let (type, value) ← expression env stx
    `(Sigma.mk $(← tyTerm type) $value)
  byteOperand (env : Bindings) (stx value : TSyntax `nlexpr) :
      CommandElabM (Nat × TSyntax `term) := do
    let (type, value) ← expression env value
    let .bytes length := type | throwErrorAt stx "byte decoding requires a Bytes expression"
    pure (length, value)
  expected (env : Bindings) (stx : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) := do
    if let `(nlexpr| $n:num) := stx then
      if takesNumeral ty then return ← numeralTerm n ty
    let (found, value) ← expression env stx
    coerceExpression stx found ty value
  commitmentHash (env : Bindings) (interface : CallInterface)
      (opening : TSyntax `nlexpr) (inputs outputs : Array (TSyntax `nlcallvalue))
      (stx : TSyntax `nlexpr) : CommandElabM (Ty × TSyntax `term) :=
    if !interface.argumentContractRefs.isEmpty || !interface.resultContractRefs.isEmpty then
      throwErrorAt stx
        "typed contract reference values require an interface-based claimContractCall"
    else if !interface.argumentNominalUInts.isEmpty || !interface.resultNominalUInts.isEmpty then
      throwErrorAt stx "nominal UInt interface values require a typed contract reference"
    else
      commitmentHashWith env (fun value ty _ _ => expected env value ty)
        interface opening inputs outputs stx
  arithmetic (env : Bindings) (stx : Syntax) (op : ScalarPolicy.Binary)
      (left right : TSyntax `nlexpr) : CommandElabM (Ty × TSyntax `term) := do
    let leftOperand ← expression env left
    let rightOperand ← expression env right
    let (lt, left) ← if rightOperand.1 == .native then besideType left leftOperand .native
      else pure leftOperand
    let (rt, right) ← if leftOperand.1 == .native then besideType right rightOperand .native
      else pure rightOperand
    let result ← match ScalarPolicy.infer op lt.scalarKind rt.scalarKind with
      | .ok result => pure result
      | .error message => throwErrorAt stx message
    match result with
    | .native =>
      let left ← coerceExpression stx lt .native left
      let right ← coerceExpression stx rt .native right
      let term ← match op with
        | .add => `(Noctium.Expr.add $left $right)
        | .sub => `(Noctium.Expr.sub $left $right)
        | .mul => `(Noctium.Expr.mul $left $right)
      pure (.native, term)
    | .uint maximum =>
      let term ← match op with
        | .add => `(Noctium.Expr.uadd $left $right)
        | .sub => `(Noctium.Expr.usub $left $right)
        | .mul => `(Noctium.Expr.umul $left $right)
      pure (.uint maximum, term)
    | .opaqueBytes => throwErrorAt stx "OpaqueBytes do not support scalar arithmetic"
    | .bool => throwErrorAt stx "invalid arithmetic result type"
    | .bytes _ => throwErrorAt stx "Bytes32 does not support arithmetic"
    | .jubjubScalar | .jubjubPoint =>
      throwErrorAt stx "Jubjub values do not support scalar arithmetic"
    | .foreign _ => throwErrorAt stx "foreign values require a qualified curve operation"

private def checkedExpression (env : Bindings) (stx : TSyntax `nlexpr) (ty : Ty) :
    CommandElabM (TSyntax `term) := do
  if let `(nlexpr| $n:num) := stx then
    if takesNumeral ty then return ← numeralTerm n ty
  let (found, value) ← expression env stx
  coerceExpression stx found ty value

private abbrev CircuitNominalEnv := List (String × Option NominalUIntType)

private def circuitNominalEnvironment (info : CircuitInfo) : CircuitNominalEnv :=
  (info.nominalUIntInputs.map fun (name, nominalUInt) => (name, some nominalUInt)) ++
    (info.nominalUIntOutputs.map fun (name, nominalUInt) => (name, some nominalUInt))

private def bindCircuitNominal (env : CircuitNominalEnv) (name : String)
    (nominalUInt : Option NominalUIntType) : CircuitNominalEnv :=
  (name, nominalUInt) :: env.filter (·.1 != name)

private def bindNominalEnum (env : List (String × Option NominalEnumType)) (name : String)
    (nominalEnum : Option NominalEnumType) : List (String × Option NominalEnumType) :=
  (name, nominalEnum) :: env.filter (·.1 != name)

private partial def nominalEnumForSourceExpression
    (env : List (String × Option NominalEnumType)) (stx : TSyntax `nlexpr) :
    Option NominalEnumType :=
  match stx with
  | `(nlexpr| disclose($value:nlexpr))
  | `(nlexpr| copyValue($value:nlexpr)) => nominalEnumForSourceExpression env value
  | `(nlexpr| $name:ident) => (env.lookup name.getId.toString).join
  | _ => none

private partial def hasCircuitNominalReference (env : CircuitNominalEnv) (stx : Syntax) : _root_.Bool :=
  match stx with
  | .ident _ _ name _ => env.any fun (binding, nominalUInt) =>
      binding == name.toString && nominalUInt.isSome
  | .node _ kind children =>
    kind == ``nominalUIntTypeName || children.toList.any (hasCircuitNominalReference env)
  | _ => _root_.Bool.false

private def enumForOrdinal (ordinal : Option NominalUIntType) : CommandElabM (Option NominalEnumType) := do
  let some ordinal := ordinal | return none
  let registry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
  return (registry.find? (·.2.ordinalType == ordinal)).map Prod.snd

private def requireNumericOperand (source : Syntax) (ordinal : Option NominalUIntType) : CommandElabM Unit := do
  if (← enumForOrdinal ordinal).isSome then
    throwErrorAt source "cast an enum to UInt before arithmetic or order comparison"

/-- Keep nominal identities while checking low-level circuits. Expr erases source
identity, so every conversion through this boundary must be explicit. -/
private partial def circuitSourceExpression (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (stx : TSyntax `nlexpr) : CommandElabM (Ty × TSyntax `term × Option NominalUIntType) := do
  match stx with
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) => do
    let target ← readCircuitSourceType target
    if let `(nlexpr| $n:num) := value then
      if takesNumeral target.type then
        return (target.type, ← numeralTerm n target.type, target.nominalUInt)
    let (source, value, _) ← circuitSourceExpression env nominalEnv value
    if target.type.isOpaqueBytes || source.isOpaqueBytes then
      throwErrorAt stx "OpaqueBytes do not support scalar casts"
    if target.type.isOpaqueString || source.isOpaqueString then
      throwErrorAt stx "OpaqueString do not support scalar casts"
    if target.type.isJubjub || source.isJubjub || target.type.isForeign || source.isForeign then
      throwErrorAt stx "curve values require explicit typed conversions"
    if target.type.isBytes || source.isBytes then
      throwErrorAt stx "byte strings do not support scalar casts"
    pure (target.type,
      ← `(Noctium.Expr.cast $(← tyTerm target.type) $value), target.nominalUInt)
  | _ =>
    if !hasCircuitNominalReference nominalEnv stx.raw then
      let (type, value) ← expression env stx
      return (type, value, none)
    match stx with
    | `(nlexpr| $id:ident) => do
      let some (_, type, value) := env.find? (fun binding => binding.1 == id.getId.toString)
        | throwErrorAt id s!"unknown Noctium value '{id.getId}'{spellingHint id.getId.toString (env.map Prod.fst)}"
      let nominalUInt := (nominalEnv.lookup id.getId.toString).join
      return (type, value, nominalUInt)
    | `(nlexpr| default($target:nltype)) => do
      let some name := nominalUIntTypeIdentifier target
        | throwErrorAt stx "nominal UInt values require an explicit cast before this operation"
      let nominal ← resolveNominalUIntType name.getId name
      let type := Ty.uint nominal.maximum
      pure (type, ← `(Noctium.GuardedExpression.zeroValue $(← tyTerm type)), some nominal)
    | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) => do
      let (valueType, valueTerm, valueNominal) ← circuitSourceExpression env nominalEnv value
      let sourceName := id.getId.toString
      let bodyNominals := bindCircuitNominal nominalEnv sourceName valueNominal
      let ((bodyType, bodyNominal), term) ← bindExpression env sourceName valueType valueTerm []
        fun reference => do
          let bodyEnv := (sourceName, valueType, reference) :: env
          let (type, term, nominal) ← circuitSourceExpression bodyEnv bodyNominals body
          return ((type, nominal), term)
      pure (bodyType, term, bodyNominal)
    | `(nlexpr| disclose($value)) => do
      let (type, value, nominalUInt) ← circuitSourceExpression env nominalEnv value
      pure (type, ← `(Noctium.Expr.disclose $(← spanTerm stx) $value), nominalUInt)
    | `(nlexpr| copyValue($value)) => do
      let (type, value, nominalUInt) ← circuitSourceExpression env nominalEnv value
      pure (type, ← `(Noctium.Expr.copyValue $value), nominalUInt)
    | `(nlexpr| serialize($sourceValue, $length:num)) => do
      let (source, value, _) ← circuitSourceExpression env nominalEnv sourceValue
      pure (.bytes length.getNat,
        ← scalarSerializeTerm length source value length.getNat, none)
    | `(nlexpr| deserialize($targetType:nltype, $sourceValue)) => do
      let target ← readCircuitSourceType targetType
      let (source, value, _) ← circuitSourceExpression env nominalEnv sourceValue
      pure (target.type,
        ← scalarDeserializeTerm targetType target.type source value,
        target.nominalUInt)
    | `(nlexpr| assert($condition, $_:str, $body)) => do
      let (conditionType, conditionTerm, conditionNominal) ←
        circuitSourceExpression env nominalEnv condition
      unless conditionType == .bool && conditionNominal.isNone do
        throwErrorAt condition "assert condition requires Bool"
      let (bodyType, bodyTerm, bodyNominal) ← circuitSourceExpression env nominalEnv body
      pure (bodyType, ← `(Noctium.Expr.assertE $conditionTerm $bodyTerm), bodyNominal)
    | `(nlexpr| add($left, $right)) =>
      circuitSourceArithmetic env nominalEnv stx .add left right
    | `(nlexpr| sub($left, $right)) =>
      circuitSourceArithmetic env nominalEnv stx .sub left right
    | `(nlexpr| mul($left, $right)) =>
      circuitSourceArithmetic env nominalEnv stx .mul left right
    | `(nlexpr| $left:nlexpr $op:nlorder $right:nlexpr) => do
      let (ta, a, na) ← circuitSourceExpression env nominalEnv left
      let (tb, b, nb) ← circuitSourceExpression env nominalEnv right
      requireNumericOperand stx na
      requireNumericOperand stx nb
      unless na == nb do throwErrorAt stx "order comparison requires matching nominal UInt operands"
      pure (.bool, ← orderExpression op ta tb a b, none)
    | `(nlexpr| eq($left, $right)) => do
      let (leftType, leftTerm, leftNominal) ← circuitSourceExpression env nominalEnv left
      let (rightType, rightTerm, rightNominal) ← circuitSourceExpression env nominalEnv right
      unless leftNominal == rightNominal do
        throwErrorAt stx "nominal UInt equality requires matching nominal operands"
      if leftNominal.isSome then
        unless leftType == rightType do
          throwErrorAt stx "nominal UInt equality operands do not match their declared bound"
        pure (.bool, ← `(Noctium.Expr.eq $leftTerm $rightTerm), none)
      else
        let (_, leftTerm, rightTerm) ← joinOperands stx left right (leftType, leftTerm)
          (rightType, rightTerm)
        pure (.bool, ← `(Noctium.Expr.eq $leftTerm $rightTerm), none)
    | `(nlexpr| select($condition, $yes, $no)) => do
      let (conditionType, conditionTerm, conditionNominal) ←
        circuitSourceExpression env nominalEnv condition
      unless conditionType == .bool && conditionNominal.isNone do
        throwErrorAt condition "select condition requires Bool"
      let (yesType, yesTerm, yesNominal) ← circuitSourceExpression env nominalEnv yes
      let (noType, noTerm, noNominal) ← circuitSourceExpression env nominalEnv no
      unless yesNominal == noNominal do
        throwErrorAt stx "select branches require the same nominal UInt type"
      let (type, yesTerm, noTerm) ← joinOperands stx yes no (yesType, yesTerm) (noType, noTerm)
      pure (type, ← `(Noctium.Expr.select $conditionTerm $yesTerm $noTerm), yesNominal)
    | _ => throwErrorAt stx "nominal UInt values require an explicit cast before this operation"
where
  circuitSourceArithmetic (env : Bindings) (nominalEnv : CircuitNominalEnv) (stx : TSyntax `nlexpr)
      (operation : ScalarPolicy.Binary) (left right : TSyntax `nlexpr) :
      CommandElabM (Ty × TSyntax `term × Option NominalUIntType) := do
    let (leftType, leftTerm, leftNominal) ← circuitSourceExpression env nominalEnv left
    let (rightType, rightTerm, rightNominal) ← circuitSourceExpression env nominalEnv right
    requireNumericOperand stx leftNominal
    requireNumericOperand stx rightNominal
    unless leftNominal == rightNominal do
      throwErrorAt stx "nominal UInt arithmetic requires matching nominal operands"
    match leftNominal with
    | none =>
      let (type, term) ← expression env stx
      pure (type, term, none)
    | some nominalUInt => do
      unless leftType == .uint nominalUInt.maximum && rightType == .uint nominalUInt.maximum do
        throwErrorAt stx "nominal UInt arithmetic operands do not match their declared bound"
      let result ← match ScalarPolicy.infer operation leftType.scalarKind rightType.scalarKind with
        | .ok result => pure result
        | .error message => throwErrorAt stx message
      let .uint _ := result
        | throwErrorAt stx "nominal UInt arithmetic requires unsigned operands"
      let term ← match operation with
        | .add => `(Noctium.Expr.uadd $leftTerm $rightTerm)
        | .sub => `(Noctium.Expr.usub $leftTerm $rightTerm)
        | .mul => `(Noctium.Expr.umul $leftTerm $rightTerm)
      let bounded ← `(Noctium.Expr.cast $(← tyTerm (.uint nominalUInt.maximum)) $term)
      pure (.uint nominalUInt.maximum, bounded, some nominalUInt)

private def checkedCircuitSourceExpression (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (stx : TSyntax `nlexpr) (target : CircuitSourceType) : CommandElabM (TSyntax `term) := do
  if target.nominalUInt.isNone && !hasCircuitNominalReference nominalEnv stx.raw then
    return ← checkedExpression env stx target.type
  let (found, value, nominalUInt) ← circuitSourceExpression env nominalEnv stx
  unless nominalUInt == target.nominalUInt do
    if (← enumForOrdinal nominalUInt).isSome || (← enumForOrdinal target.nominalUInt).isSome then
      throwErrorAt stx "enum values must match the declared enum type. Use an explicit cast to store an ordinal"
    throwErrorAt stx "nominal UInt values require an explicit cast and must match the target type"
  coerceExpression stx found target.type value

private partial def hasCircuitNominalFieldReference (env : List (String × Option NominalFieldType))
    (stx : Syntax) : _root_.Bool :=
  match stx with
  | .ident _ _ name _ => env.any fun (binding, nominal) =>
      binding == name.toString && nominal.isSome
  | .node _ _ children => children.toList.any (hasCircuitNominalFieldReference env)
  | _ => _root_.Bool.false

/-- Ordinary circuits keep nominal Field aliases in this source-only side channel.
The generated expression and ABI both remain Native. -/
private partial def circuitFieldExpression (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (fieldEnv : List (String × Option NominalFieldType)) (stx : TSyntax `nlexpr) :
    CommandElabM (Ty × TSyntax `term × Option NominalFieldType) := do
  match stx with
  | `(nlexpr| cast($target:nltype, $value:nlexpr)) => do
    let target ← readCircuitSourceType target _root_.Bool.true
    if let `(nlexpr| $n:num) := value then
      if target.type == .native then
        return (.native, ← numeralTerm n .native, target.nominalField)
    let (source, value, _) ← circuitFieldExpression env nominalEnv fieldEnv value
    unless source == .native && target.type == .native do
      throwErrorAt stx "nominal Field casts require Native representation"
    pure (.native, ← `(Noctium.Expr.cast Noctium.Ty.native $value), target.nominalField)
  | `(nlexpr| let $id:ident := $value:nlexpr in $body:nlexpr) => do
    let (valueType, valueTerm, valueField) ← circuitFieldExpression env nominalEnv fieldEnv value
    let sourceName := id.getId.toString
    let bodyFields := (sourceName, valueField) :: fieldEnv.filter (·.1 != sourceName)
    let ((bodyType, bodyField), term) ← bindExpression env sourceName valueType valueTerm []
      fun reference => do
        let bodyEnv := (sourceName, valueType, reference) :: env
        let (type, term, field) ← circuitFieldExpression bodyEnv nominalEnv bodyFields body
        return ((type, field), term)
    pure (bodyType, term, bodyField)
  | `(nlexpr| disclose($value)) => do
    let (type, term, nominalField) ← circuitFieldExpression env nominalEnv fieldEnv value
    pure (type, ← `(Noctium.Expr.disclose $(← spanTerm stx) $term), nominalField)
  | `(nlexpr| copyValue($value)) => do
    let (type, term, nominalField) ← circuitFieldExpression env nominalEnv fieldEnv value
    pure (type, ← `(Noctium.Expr.copyValue $term), nominalField)
  | `(nlexpr| serialize($sourceValue, $length:num)) => do
    let (source, value, _) ← circuitFieldExpression env nominalEnv fieldEnv sourceValue
    pure (.bytes length.getNat,
      ← scalarSerializeTerm length source value length.getNat, none)
  | `(nlexpr| deserialize($targetType:nltype, $sourceValue)) => do
    let target ← readCircuitSourceType targetType _root_.Bool.true
    let (source, value, _) ← circuitFieldExpression env nominalEnv fieldEnv sourceValue
    pure (target.type,
      ← scalarDeserializeTerm targetType target.type source value,
      target.nominalField)
  | `(nlexpr| $id:ident) => do
    let some (_, type, value) := env.find? (fun binding => binding.1 == id.getId.toString)
      | throwErrorAt id s!"unknown Noctium value '{id.getId}'{spellingHint id.getId.toString (env.map Prod.fst)}"
    pure (type, value, (fieldEnv.lookup id.getId.toString).join)
  | `(nlexpr| add($left, $right)) | `(nlexpr| sub($left, $right)) | `(nlexpr| mul($left, $right)) => do
    let (leftType, leftTerm, leftField) ← circuitFieldExpression env nominalEnv fieldEnv left
    let (rightType, rightTerm, rightField) ← circuitFieldExpression env nominalEnv fieldEnv right
    if leftField.isSome || rightField.isSome then
      unless leftField == rightField && leftType == .native && rightType == .native do
        throwErrorAt stx "nominal Field arithmetic requires matching nominal operands"
      let operation ← match stx with
        | `(nlexpr| add($_, $_)) => pure ScalarPolicy.Binary.add
        | `(nlexpr| sub($_, $_)) => pure ScalarPolicy.Binary.sub
        | _ => pure ScalarPolicy.Binary.mul
      let type ← match ScalarPolicy.infer operation leftType.scalarKind rightType.scalarKind with
        | .ok .native => pure .native
        | .ok _ => throwErrorAt stx "nominal Field arithmetic requires Native operands"
        | .error message => throwErrorAt stx message
      let term ← match operation with
        | .add => `(Noctium.Expr.add $leftTerm $rightTerm)
        | .sub => `(Noctium.Expr.sub $leftTerm $rightTerm)
        | .mul => `(Noctium.Expr.mul $leftTerm $rightTerm)
      pure (type, term, leftField)
    else
      let (type, term, _) ← circuitSourceExpression env nominalEnv stx
      pure (type, term, none)
  | `(nlexpr| eq($left, $right)) => do
    let (leftType, leftTerm, leftField) ← circuitFieldExpression env nominalEnv fieldEnv left
    let (rightType, rightTerm, rightField) ← circuitFieldExpression env nominalEnv fieldEnv right
    if leftField.isSome || rightField.isSome then
      unless leftField == rightField && leftType == .native && rightType == .native do
        throwErrorAt stx "nominal Field equality requires matching nominal operands"
      pure (.bool, ← `(Noctium.Expr.eq $leftTerm $rightTerm), none)
    else
      let (type, term, _) ← circuitSourceExpression env nominalEnv stx
      pure (type, term, none)
  | `(nlexpr| select($condition, $yes, $no)) => do
    let (conditionType, conditionTerm, conditionField) ← circuitFieldExpression env nominalEnv fieldEnv condition
    unless conditionType == .bool && conditionField.isNone do throwErrorAt condition "select condition requires Bool"
    let (yesType, yesTerm, yesField) ← circuitFieldExpression env nominalEnv fieldEnv yes
    let (noType, noTerm, noField) ← circuitFieldExpression env nominalEnv fieldEnv no
    if yesField.isSome || noField.isSome then
      unless yesField == noField && yesType == .native && noType == .native do
        throwErrorAt stx "select branches require the same nominal Field type"
    if yesField.isSome || noField.isSome then
      let (type, yesTerm, noTerm) ← joinOperands stx yes no (yesType, yesTerm) (noType, noTerm)
      pure (type, ← `(Noctium.Expr.select $conditionTerm $yesTerm $noTerm), yesField)
    else
      let (type, term, _) ← circuitSourceExpression env nominalEnv stx
      pure (type, term, none)
  | _ =>
    if !hasCircuitNominalFieldReference fieldEnv stx.raw then
      let (type, value, _) ← circuitSourceExpression env nominalEnv stx
      return (type, value, none)
    throwErrorAt stx "nominal Field values require an explicit cast before this operation"

private def checkedCircuitFieldExpression (env : Bindings)
    (nominalEnv : CircuitNominalEnv) (fieldEnv : List (String × Option NominalFieldType))
    (stx : TSyntax `nlexpr)
    (target : CircuitSourceType) : CommandElabM (TSyntax `term) := do
  if target.nominalField.isNone && !hasCircuitNominalFieldReference fieldEnv stx.raw then
    return ← checkedExpression env stx target.type
  let (found, value, nominalField) ← circuitFieldExpression env nominalEnv fieldEnv stx
  unless nominalField == target.nominalField do
    throwErrorAt stx "nominal Field values require an explicit cast and must match the target type"
  coerceExpression stx found target.type value

private def bindContractRef (bindings : List (String × Name)) (name : String)
    (interface : Option Name) : List (String × Name) :=
  let rest := bindings.filter (·.1 != name)
  match interface with
  | none => rest
  | some interface => (name, interface) :: rest

private partial def checkedContractRef (bindings : List (String × Name))
    (expression : TSyntax `nlexpr) : CommandElabM (Option Name) := do
  if bindings.isEmpty then return none
  match expression with
  | `(nlexpr| $name:ident) => pure (bindings.lookup name.getId.toString)
  | `(nlexpr| disclose($value)) | `(nlexpr| copyValue($value)) =>
    checkedContractRef bindings value
  | `(nlexpr| select($condition, $yes, $no)) => do
    if (← checkedContractRef bindings condition).isSome then
      throwErrorAt condition "a contract reference cannot be a selection condition"
    let yesInterface ← checkedContractRef bindings yes
    let noInterface ← checkedContractRef bindings no
    unless yesInterface == noInterface do
      throwErrorAt expression "selected contract references must use the same interface"
    pure yesInterface
  | `(nlexpr| let $name:ident := $value:nlexpr in $body:nlexpr) => do
    let interface ← checkedContractRef bindings value
    checkedContractRef (bindContractRef bindings name.getId.toString interface) body
  | _ =>
    if (syntaxIdentifiers expression.raw).any (fun name => (bindings.lookup name).isSome) then
      throwErrorAt expression "unsupported operation on a typed contract reference"
    pure none

private def checkedSourceValue (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (contractRefs : List (String × Name)) (value : TSyntax `nlexpr)
    (target : CircuitSourceType)
    (nominalFields : List (String × Option NominalFieldType) := []) : CommandElabM (TSyntax `term) := do
  unless (← checkedContractRef contractRefs value) == target.contractRef do
    throwErrorAt value "contract reference must match the declared interface"
  if target.nominalField.isSome || hasCircuitNominalFieldReference nominalFields value.raw then
    checkedCircuitFieldExpression env nominalEnv nominalFields value target
  else
    checkedCircuitSourceExpression env nominalEnv value target

private def checkedLedgerFieldValues (env : Bindings) (payload : TSyntax `nlleaves)
    (fields : List (String × Ty)) (fieldTypes : List (String × CircuitSourceType) := [])
    (nominals : CircuitNominalEnv := []) (contractRefs : List (String × Name) := [])
    (nominalFields : List (String × Option NominalFieldType) := []) :
    CommandElabM (List (Ty × TSyntax `term)) := do
  let `(nlleaves| fields($items:nlexpr,*)) := payload
    | throwErrorAt payload "ledger record payload expects fields(...)"
  let items := items.getElems.toList
  unless items.length == fields.length do
    throwErrorAt payload "ledger record field count does not match its checked layout"
  (items.zip fields).mapM fun (item, field, ty) => do
    let sourceType := (fieldTypes.lookup field).getD {type := ty}
    let value ← checkedSourceValue env nominals contractRefs item sourceType nominalFields
    pure (ty, value)

private partial def lowerTreePath (env : Bindings) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) (nominals : CircuitNominalEnv := [])
    (keyNominals : List (Option NominalUIntType) := [])
    (keyFieldNominals : List (Option NominalFieldType) := [])
    (fieldBindings : List (String × Option NominalFieldType) := []) :
    CommandElabM (List (TSyntax `term) × LedgerValueType) := do
  match schema, keys with
  | value, [] => pure ([], value)
  | .scalar _, _ :: _ => throwError "nested map path continues through a scalar value"
  | .set _, _ :: _ => throwError "set members have no readable value"
  | .recordSet .., _ :: _ => throwError "record Set members have no readable value"
  | .recordMapKey .., _ :: _ => throwError "record Map values are scalar and have no nested path"
  | .recordMapComposite .., _ :: _ => throwError "record Map values are composite and have no nested path"
  | .numberedSet _, _ :: _ => throwError "expected a NumberedSet operation"
  | .counter, _ :: _ => throwError "nested map path continues through a Counter value"
  | .composite .., _ :: _ => throwError "nested map path continues through a composite value"
  | .«list» .., _ :: _ => throwError "nested map path continues through a list value"
  | .merkleTree .., _ :: _ => throwError "nested map path continues through a MerkleTree value"
  | .map keyTy child, key :: rest => do
    let target : CircuitSourceType := {
      type := keyTy
      nominalUInt := keyNominals.head?.join
      nominalField := keyFieldNominals.head?.join
    }
    let lowered ← if target.nominalField.isSome ||
        hasCircuitNominalFieldReference fieldBindings key.raw then
      checkedCircuitFieldExpression env nominals fieldBindings key target
    else
      checkedCircuitSourceExpression env nominals key target
    let (tail, result) ← lowerTreePath env child rest nominals (keyNominals.drop 1)
      (keyFieldNominals.drop 1) fieldBindings
    pure ((← `(Noctium.PathKey.mk $(← tyTerm keyTy) $lowered)) :: tail, result)

private def pathKeysTerm (keys : List (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let list ← pathKeyListTerm keys
  `(($list : List Noctium.PathKey))

private def lowerCollectionEntryPath (env : Bindings) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) (nominals : CircuitNominalEnv := [])
    (keyNominals : List (Option NominalUIntType) := [])
    (keyFieldNominals : List (Option NominalFieldType) := [])
    (fieldBindings : List (String × Option NominalFieldType) := []) :
    CommandElabM (TSyntax `term × LedgerValueType) := do
  let some finalKey := keys.getLast? | throwError "map or set operation requires a key"
  let index := keys.length - 1
  let (parents, parent) ← lowerTreePath env schema (keys.take index) nominals keyNominals
    keyFieldNominals fieldBindings
  let some keyTy := parent.collectionKey?
    | throwErrorAt finalKey "entry path must select a map or set"
  let target : CircuitSourceType := {
    type := keyTy
    nominalUInt := (keyNominals[index]?).join
    nominalField := (keyFieldNominals[index]?).join
  }
  let value ← if target.nominalField.isSome ||
      hasCircuitNominalFieldReference fieldBindings finalKey.raw then
    checkedCircuitFieldExpression env nominals fieldBindings finalKey target
  else
    checkedCircuitSourceExpression env nominals finalKey target
  let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $value)
  pure (← pathKeysTerm (parents ++ [key]), parent)

private partial def sourcePathParts (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × List (TSyntax `nlexpr)) := do
  match path with
  | `(nlpath| $storage:ident) => pure (storage, [])
  | `(nlpath| $parent:nlpath[$key:nlexpr]) => do
    let (storage, keys) ← sourcePathParts parent
    pure (storage, keys ++ [key])
  | _ => throwErrorAt path "invalid recursive state path"

private partial def recordMapKeySteps (steps : TSyntax `nlrecordmapkeysteps) :
    CommandElabM (List (TSyntax `nlexpr) × TSyntax `nlleaves) := do
  match steps with
  | `(nlrecordmapkeysteps| [$key:nlleaves]) => pure ([], key)
  | `(nlrecordmapkeysteps| [$parent:nlexpr] $rest:nlrecordmapkeysteps) => do
    let (parents, key) ← recordMapKeySteps rest
    pure (parent :: parents, key)
  | _ => throwErrorAt steps "invalid record-key Map path"

private def recordMapPathParts (path : TSyntax `nlrecordmapkeypath) :
    CommandElabM (TSyntax `ident × List (TSyntax `nlexpr) × TSyntax `nlleaves) := do
  match path with
  | `(nlrecordmapkeypath| $storage:ident [$first:nlexpr] [$second:nlexpr] $steps:nlrecordmapkeysteps) =>
    let (parents, key) ← recordMapKeySteps steps
    pure (storage, first :: second :: parents, key)
  | _ => throwErrorAt path "invalid record-key Map path"

private def lowerMerkleTreePath (schema : List (String × StateKind)) (env : Bindings)
    (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × TSyntax `term × Nat × _root_.Bool × _root_.Bool) := do
  let (storage, sourceKeys) ← sourcePathParts path
  match schema.lookup storage.getId.toString with
  | some (.merkleTree depth) => do
    unless sourceKeys.isEmpty do
      throwErrorAt path "root MerkleTree operations do not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm [], depth, Bool.false, Bool.false)
  | some (.historicMerkleTree depth) => do
    unless sourceKeys.isEmpty do
      throwErrorAt path "root HistoricMerkleTree operations do not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm [], depth, Bool.true, Bool.false)
  | some (.tree treeSchema) => do
    unless 1 ≤ sourceKeys.length && sourceKeys.length ≤ 12 do
      throwErrorAt path "nested MerkleTree paths require one to twelve map keys"
    let (keys, selected) ← lowerTreePath env treeSchema sourceKeys
    let .merkleTree depth historic := selected
      | throwErrorAt path "nested path does not select a MerkleTree"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    pure (storage, ← pathKeysTerm keys, depth, historic, Bool.true)
  | _ => throwErrorAt storage "MerkleTree operation requires a MerkleTree leaf or state"

private def treeStateSchema (schema : List (String × StateKind)) (storage : TSyntax `ident) :
    CommandElabM LedgerValueType := do
  match schema.lookup storage.getId.toString with
  | some (.tree value) => pure value
  | _ => throwErrorAt storage "nested path requires a declared recursive tree state"

private def statePathSchema (schema : List (String × StateKind)) (storage : TSyntax `ident) :
    CommandElabM LedgerValueType := do
  let some value := (schema.lookup storage.getId.toString).bind StateKind.pathSchema
    | throwErrorAt storage "state path requires a declared map or recursive tree"
  pure value

private def numberedComponent (index : Nat) : CommandElabM (TSyntax `term) :=
  `(Noctium.PathKey.mk (Noctium.Ty.uint 255) (Noctium.Expr.uint 255 $(natTerm index)))

private def ensureFresh (env : Bindings) (id : TSyntax `ident) : CommandElabM Unit := do
  if env.any (fun p => p.1 == id.getId.toString || p.1.startsWith (id.getId.toString ++ ".")) then
    throwErrorAt id "duplicate Noctium value '{id.getId}'"

private def failDisclosure (diagnostic : Diagnostic) : CommandElabM Unit :=
  throwError "{diagnostic.span.file}:{diagnostic.span.line}:{diagnostic.span.column}: {diagnostic.message}"

/-- Evaluate only the typed AST definitions constructed by these elaborators. -/
private unsafe def checkGeneratedCircuit (name : Name) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Circuit ``Circuit name
  match Disclosure.circuit value with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic

private def isCompactKey (ty : Ty) : _root_.Bool :=
  ty.isOpaqueString || ty.isOpaqueBytes || ty.isJubjub

private def supportsCompactKeys (coin : _root_.Bool) : LedgerValueType → _root_.Bool
  | .map _ child => supportsCompactKeys coin child
  | .composite .. => coin
  | .scalar ty => !ty.isOpaqueBytes
  | .set _ | .recordSet .. => _root_.Bool.true
  | .recordMapKey _ _ ty => !ty.isOpaqueBytes
  | _ => _root_.Bool.false

private def hasCompactTreeKey : LedgerValueType → _root_.Bool
  | .map ty child => isCompactKey ty || hasCompactTreeKey child
  | .set ty => isCompactKey ty
  | .recordSet env type | .recordMapKey env type _ | .recordMapComposite env type _ _ =>
    (LedgerValueType.recordSetKeyFields env type).toOption.any fun fields =>
      fields.any fun (_, ty) => ty != .jubjubPoint && isCompactKey ty
  | _ => _root_.Bool.false

private def warnUninitializedCells (contract : Contract) : CommandElabM Unit := do
  let ctor := contract.constructor.getD {}
  let initialized := ctor.initializers.map (·.state) ++ ctor.actions.filterMap fun
    | .initializeCellFromMapMember action => some action.state
    | .initializeCellFromCounter state _ | .initializeRecordCell state _ => some state
    | _ => none
  let steps := ctor.actions.filterMap fun
    | .step effect _ => some effect
    | _ => none
  let effects := steps ++ contract.entrypoints.flatMap (·.effects)
  let written := effects.filterMap Effect.writeTarget
  let reads := effects.filterMap fun
    | .readCell state .. | .readCompositePath state _ [] .. => some state
    | _ => none
  for slot in reads.eraseDups do
    unless initialized.contains slot || written.contains slot do
      logWarning m!"contract '{contract.name}' reads cell '{slot}', but no constructor initializes it and no entrypoint writes it. Fresh deployments keep the default value."

private unsafe def checkGeneratedContract (name : Name)
    (sourceRefs : List CallInterfaceSourceRefs := []) (coinState : List String := []) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Contract ``Contract name
  for decl in value.state do
    let unsupported := match decl.kind with
      | .map ty valueTy => isCompactKey ty && valueTy.isOpaqueBytes
      | .tree schema => hasCompactTreeKey schema && !supportsCompactKeys (coinState.contains decl.name) schema
      | _ => _root_.Bool.false
    if unsupported then
      throwError "state '{decl.name}' uses a Map or Set key unsupported by the native runtime"
  match value.validate Capabilities.source with
  | .error diagnostic => failDisclosure diagnostic
  | .ok _ =>
    match Disclosure.contract value with
    | .error diagnostic => failDisclosure diagnostic
    | .ok _ =>
      warnUninitializedCells value
      for entrypoint in value.entrypoints do
        let interfaceRefs := sourceRefs.find? fun refs =>
          refs.contract == name && refs.operation == entrypoint.name
        let views ← entrypoint.returnViews.mapM fun view => do
          let checked ← match Types.checkedExpansion Types.defaultLimits view.environment view.type entrypoint.span with
            | .ok checked => pure checked
            | .error diagnostic => throwError diagnostic.message
          let members := match checked.value with
            | .structure _ fields =>
              if view.packedBytesFields.isEmpty && fields.all (fun (_, layout) => match layout with
                | .scalar _ | .opaque _ => _root_.Bool.true
                | _ => _root_.Bool.false) then fields.map Prod.fst else []
            | _ => []
          let identities := (members.zip view.fields).filterMap fun (logicalName, physical) =>
            (view.nominalUIntFields.find? (·.path == [logicalName])).map fun identity =>
              (physical, identity.nominalUInt)
          pure ((view.name, view.fields.zip (Helpers.callViewLeafTypes checked.value)), members, identities)
        let resultViews := views.map Prod.fst
        let resultMembers := views.flatMap (·.2.1)
        let resultIdentities := views.flatMap (·.2.2)
        modifyEnv fun env => callInterfaceRegistry.addEntry env {
          contract := name, operation := entrypoint.name
          sourceExport? := interfaceRefs.bind (·.sourceExport?)
          argumentFields := entrypoint.callArguments.map fun input => (input.name, input.ty)
          argumentContractRefs := (interfaceRefs.map (·.argumentContractRefs)).getD [] |>.filterMap
            fun (field, interface) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, interface) else none
          argumentNominalUInts := (interfaceRefs.map (·.argumentNominalUInts)).getD [] |>.filterMap
            fun (field, nominalUInt) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, nominalUInt) else none
          argumentNominalFields := (interfaceRefs.map (·.argumentNominalFields)).getD [] |>.filterMap
            fun (field, nominalField) =>
              if entrypoint.callArguments.any (·.name == field) then some (field, nominalField) else none
          argumentViews := entrypoint.callInputViews.map fun view => (view.name, view.fields)
          resultFields := entrypoint.returns.map fun result => (result.name, result.ty)
          resultContractRefs := (interfaceRefs.map (·.resultContractRefs)).getD []
          resultNominalUInts := (interfaceRefs.map (·.resultNominalUInts)).getD [] ++ resultIdentities
          resultNominalFields := (interfaceRefs.map (·.resultNominalFields)).getD []
          resultViews
          resultMembers
        }

/-- This assumption authorizes one digest at an ordinary circuit output.
The caller supplies fresh, independent randomness. Require a dedicated
private input and direct payload inputs so aliases and control expressions
cannot hide another use of the opening or gain release through the wrapper. -/
private def authorizeCommitmentOutput (value : TSyntax `nlexpr)
    (inputs publicInputs : List (String × Ty)) (sourceNames : List String) :
    CommandElabM (TSyntax `nlexpr) := do
  let `(nlexpr| assumeFreshOpening($commitment)) := value | return value
  let (opening, payloads, requiredType) ← match commitment with
    | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
      pure (opening, values.getElems, Ty.bytes 32)
    | `(nlexpr| transientCommitFab($_:ident, $_:ident, $opening, [$values,*])) =>
      pure (opening, values.getElems, Ty.native)
    | _ => throwErrorAt commitment "assumeFreshOpening requires a persistent or transient FAB commitment"
  let `(nlexpr| $id:ident) := opening
    | throwErrorAt opening "fresh opening requires a direct private input"
  let name := id.getId.toString
  unless (inputs.lookup name).isSome && (publicInputs.lookup name).isNone do
    throwErrorAt opening "fresh opening requires a direct private input"
  -- Avoid implicit UInt-to-Native widening of a low-entropy opening.
  unless inputs.lookup name == some requiredType do
    throwErrorAt opening "fresh opening requires the exact opening type without coercion"
  -- Exactly the declaration and this opening, including later statements.
  unless sourceNames.count name == 2 do
    throwErrorAt opening "fresh opening must have a single use in the circuit"
  for payload in payloads do
    let `(nlexpr| $field:ident) := payload
      | throwErrorAt payload "fresh commitment payload requires direct circuit inputs"
    unless (inputs.lookup field.getId.toString).isSome do
      throwErrorAt payload "fresh commitment payload requires direct circuit inputs"
  withRef value `(nlexpr| disclose($commitment))

private abbrev NamedTraces := List (String × LeafTrace × Option Ty)

private def byteLength? : Option Ty → Option Nat
  | some (.bytes length) => some length
  | _ => none

private def movedTrace (value : LeafTrace × Option Ty) (operation : Ty → Helpers.BytesOp)
    (result : Ty) : LeafTrace × Option Ty :=
  let trace := match value with
    | (.raw, _) => .raw
    | (trace, some type) => .ofBytesOp (operation type) [trace]
    | (_, none) => .undetermined
  (trace, some result)

/-- Follow the bytes of an address through the forms that return or move them. A form that
computes a new value is raw. A form this function does not list is undetermined, so a new form
cannot lose an address type without an error. -/
private partial def leafTrace (scope : NamedTraces) (expression : TSyntax `nlexpr) :
    CommandElabM (LeafTrace × Option Ty) := do
  let bytes := fun length => (LeafTrace.raw, some (Ty.bytes length))
  match expression with
  | `(nlexpr| $name:ident) => pure ((scope.lookup name.getId.toString).getD (.raw, none))
  | `(nlexpr| let $name:ident := $value:nlexpr in $body:nlexpr) =>
    leafTrace ((name.getId.toString, ← leafTrace scope value) :: scope) body
  | `(nlexpr| disclose($value)) | `(nlexpr| copyValue($value))
  | `(nlexpr| assumeFreshOpening($value)) | `(nlexpr| assert($_:nlexpr, $_:str, $value)) =>
    leafTrace scope value
  | `(nlexpr| select($_:nlexpr, $yes, $no)) | `(nlexpr| ite($_:nlexpr, $yes, $no)) =>
    let (yes, yesType) ← leafTrace scope yes
    let (no, noType) ← leafTrace scope no
    pure (yes.join no, yesType <|> noType)
  | `(nlexpr| reverseBytes32($value)) | `(nlexpr| reverseBytes($value)) =>
    let (value, type) ← leafTrace scope value
    pure (value.reverse, type)
  | `(nlexpr| sliceBytes($value, $start:num, $stop:num)) =>
    let (start, stop) := (start.getNat, stop.getNat)
    pure ((← leafTrace scope value).1.slice start stop, some (.bytes (stop - start)))
  | `(nlexpr| byteAt($value, $index:num)) =>
    let index := index.getNat
    pure ((← leafTrace scope value).1.slice index (index + 1), some (.uint 255))
  | `(nlexpr| concatBytes($left, $right)) =>
    let (left, leftType) ← leafTrace scope left
    let (right, rightType) ← leafTrace scope right
    match left, right, byteLength? leftType, byteLength? rightType with
    | left, right, some leftLength, some rightLength =>
      pure (left.append leftLength rightLength right, some (.bytes (leftLength + rightLength)))
    | .raw, .raw, _, _ => pure (.raw, none)
    | _, _, _, _ => pure (.undetermined, none)
  | `(nlexpr| cast($target:nltype, $value)) =>
    let target := (← readCircuitSourceType target _root_.Bool.true _root_.Bool.true).type
    let (trace, _) ← leafTrace scope value
    pure (if target == .bool then .raw else trace, some target)
  | `(nlexpr| serialize($value, $length:num)) =>
    pure (movedTrace (← leafTrace scope value) (.serialize · length.getNat) (.bytes length.getNat))
  | `(nlexpr| toBytes($value, $length:num)) =>
    pure (movedTrace (← leafTrace scope value) (.encode · length.getNat) (.bytes length.getNat))
  | `(nlexpr| toBytes32($value)) =>
    pure (movedTrace (← leafTrace scope value) .toBytes32 (.bytes 32))
  | `(nlexpr| degradeToNative($value)) =>
    pure (movedTrace (← leafTrace scope value) (fun _ => .degradeToNative) .native)
  | `(nlexpr| upgradeFromNative($value)) =>
    let (encoded, _) := movedTrace (← leafTrace scope value) .toBytes32 (.bytes 32)
    pure ((encoded.slice 0 31).append 31 1 .raw, some (.bytes 32))
  | `(nlexpr| deserialize($target:nltype, $value)) => fromBytes target value .deserialize
  | `(nlexpr| fromBytes($target:nltype, $value)) => fromBytes target value .fromBytes
  | `(nlexpr| reduceBytes($target:nltype, $value)) => fromBytes target value .reduceBytes
  | `(nlexpr| foreignToBytes($value)) =>
    match ← leafTrace scope value with
    | (trace, some (.foreign kind)) =>
      pure (.ofBytesOp (.foreignToBytes kind) [trace], some (.bytes kind.byteLength))
    | (.raw, _) => pure (.raw, none)
    | _ => pure (.undetermined, none)
  | `(nlexpr| default($target:nltype)) =>
    pure (.raw, some (← readCircuitSourceType target _root_.Bool.true _root_.Bool.true).type)
  | `(nlexpr| shieldedBurnKey()) =>
    pure (.ofRole (.nominal .zswapCoinPublicKey), some (.bytes 32))
  | `(nlexpr| bytes($length:num, $_:str)) => pure (bytes length.getNat)
  | `(nlexpr| bytes32($_:str)) | `(nlexpr| nativeToken())
  | `(nlexpr| tokenType($_:nlexpr, $_:nlexpr))
  | `(nlexpr| persistentHash32($_:nlexpr)) | `(nlexpr| sha256($_:nlexpr))
  | `(nlexpr| keccak256($_:nlexpr)) | `(nlexpr| persistentHashNative($_:nlexpr))
  | `(nlexpr| persistentHashPoint($_:nlexpr)) | `(nlexpr| persistentHashVector32([$_,*]))
  | `(nlexpr| persistentHashNativeVector([$_,*]))
  | `(nlexpr| persistentHashFab($_:ident, $_:ident, [$_,*]))
  | `(nlexpr| keccak256Fab($_:ident, $_:ident, [$_,*]))
  | `(nlexpr| persistentCommitFab($_:ident, $_:ident, $_:nlexpr, [$_,*]))
  | `(nlexpr| shieldedOutputNonce($_:nlexpr))
  | `(nlexpr| shieldedIndexedNonce($_:nlexpr, $_:nlexpr)) => pure (bytes 32)
  | `(nlexpr| sha512($_:nlexpr)) | `(nlexpr| sha512Fab($_:ident, $_:ident, [$_,*])) =>
    pure (bytes 64)
  | `(nlexpr| secp256k1EthereumAddress($_:nlexpr)) => pure (bytes 20)
  | _ => pure (if computesNumber expression then .raw else .undetermined, none)
where
  fromBytes (target : TSyntax `nltype) (value : TSyntax `nlexpr)
      (operation : Ty → Nat → Helpers.BytesOp) : CommandElabM (LeafTrace × Option Ty) := do
    let target := (← readCircuitSourceType target _root_.Bool.true _root_.Bool.true).type
    match ← leafTrace scope value with
    | (.raw, _) => pure (.raw, some target)
    | (trace, some (.bytes length)) => pure (.ofBytesOp (operation target length) [trace], some target)
    | _ => pure (.undetermined, some target)
  computesNumber (expression : TSyntax `nlexpr) : _root_.Bool :=
    match expression with
    | `(nlexpr| $_:num) | `(nlexpr| true) | `(nlexpr| false) | `(nlexpr| uint($_:num))
    | `(nlexpr| tupleAt($_:ident, $_:num)) | `(nlexpr| assert($_:nlexpr, $_:str))
    | `(nlexpr| add($_:nlexpr, $_:nlexpr)) | `(nlexpr| mul($_:nlexpr, $_:nlexpr))
    | `(nlexpr| sub($_:nlexpr, $_:nlexpr)) | `(nlexpr| inv($_:nlexpr))
    | `(nlexpr| boolAnd($_:nlexpr, $_:nlexpr)) | `(nlexpr| boolOr($_:nlexpr, $_:nlexpr))
    | `(nlexpr| boolXor($_:nlexpr, $_:nlexpr)) | `(nlexpr| boolNot($_:nlexpr))
    | `(nlexpr| andThen($_:nlexpr, $_:nlexpr)) | `(nlexpr| orElse($_:nlexpr, $_:nlexpr))
    | `(nlexpr| $_:nlexpr $_:nlorder $_:nlexpr) | `(nlexpr| eq($_:nlexpr, $_:nlexpr))
    | `(nlexpr| poseidon2($_:num, $_:nlexpr, $_:nlexpr))
    | `(nlexpr| secp256k1EcdsaVerify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
    | `(nlexpr| secp256r1EcdsaVerify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
    | `(nlexpr| jubjubSchnorrVerify([$_,*], $_:nlexpr, $_:nlexpr, $_:nlexpr))
    | `(nlexpr| ed25519Verify($_:nlexpr, $_:nlexpr, $_:nlexpr, $_:nlexpr))
    | `(nlexpr| transientHashFab($_:ident, $_:ident, [$_,*]))
    | `(nlexpr| transientCommitFab($_:ident, $_:ident, $_:nlexpr, [$_,*]))
    | `(nlexpr| transientHashNativeVector([$_,*])) | `(nlexpr| transientHashValue($_:nlexpr))
    | `(nlexpr| hashToCurveFab($_:ident, $_:ident, [$_,*])) | `(nlexpr| hashToCurve([$_,*]))
    | `(nlexpr| callCommitment($_:str, $_:nlexpr, [$_,*], [$_,*]))
    | `(nlexpr| callCommitment($_:ident, $_:str, $_:nlexpr, [$_,*], [$_,*]))
    | `(nlexpr| callCommitment($_:ident, $_:ident, $_:str, $_:nlexpr, [$_,*], [$_,*]))
    | `(nlexpr| reduceToJubjubScalar($_:nlexpr)) | `(nlexpr| jubjubScalarToNative($_:nlexpr))
    | `(nlexpr| jubjubMulGenerator($_:nlexpr)) | `(nlexpr| jubjubMul($_:nlexpr, $_:nlexpr))
    | `(nlexpr| jubjubAdd($_:nlexpr, $_:nlexpr)) | `(nlexpr| jubjubNeg($_:nlexpr))
    | `(nlexpr| jubjubX($_:nlexpr)) | `(nlexpr| jubjubY($_:nlexpr))
    | `(nlexpr| jubjubFromCoordinates($_:nlexpr, $_:nlexpr))
    | `(nlexpr| secp256k1Base($_:num)) | `(nlexpr| secp256k1Scalar($_:num))
    | `(nlexpr| secp256k1Point($_:num, $_:num)) | `(nlexpr| secp256k1Identity())
    | `(nlexpr| secp256r1Base($_:num)) | `(nlexpr| secp256r1Scalar($_:num))
    | `(nlexpr| secp256r1Point($_:num, $_:num)) | `(nlexpr| secp256r1Identity())
    | `(nlexpr| curve25519Base($_:num)) | `(nlexpr| curve25519Scalar($_:num))
    | `(nlexpr| curve25519Point($_:num, $_:num)) | `(nlexpr| curve25519Identity())
    | `(nlexpr| foreignAdd($_:nlexpr, $_:nlexpr)) | `(nlexpr| foreignSub($_:nlexpr, $_:nlexpr))
    | `(nlexpr| foreignMul($_:nlexpr, $_:nlexpr)) | `(nlexpr| foreignNeg($_:nlexpr))
    | `(nlexpr| foreignInv($_:nlexpr)) | `(nlexpr| curveMul($_:nlexpr, $_:nlexpr))
    | `(nlexpr| curveMulGenerator($_:nlexpr)) | `(nlexpr| curveX($_:nlexpr))
    | `(nlexpr| curveY($_:nlexpr)) | `(nlexpr| curveFromCoordinates($_:nlexpr, $_:nlexpr)) =>
      _root_.Bool.true
    | _ => _root_.Bool.false

private def withContractAddresses (refs : List (String × Name)) (traces : List (String × LeafTrace)) :
    List (String × LeafTrace) :=
  refs.map (fun (name, _) => (name, .ofRole (.nominal .contractAddress))) ++ traces

private def namedTraces (env : Bindings) (traces : List (String × LeafTrace)) : NamedTraces :=
  env.map fun (name, type, _) => (name, (traces.lookup name).getD .raw, some type)

initialize assertionRegistry : SimplePersistentEnvExtension
    (Name × Option String × List Json) (Array (Name × Option String × List Json)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

private structure LedgerFunction where
  name : Name
  parameters : List (String × CircuitSourceType)
  body : Array (TSyntax `nlstatement)

private def sourceAssertion? (stx : Syntax) : CommandElabM (Option Json) := do
  let message? := match stx with
    | `(nlcstmt| assert $_:nlexpr, $message:str)
    | `(nleffect| assert $_:nlexpr, $message:str)
    | `(nleffect| when $_:nlexpr assert $_:nlexpr, $message:str)
    | `(nleffect| assert missing($_:ident [ $_:nlexpr ]), $message:str)
    | `(nlexpr| assert($_:nlexpr, $message:str, $_:nlexpr)) => some message
    | _ => none
  let some message := message? | return none
  let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
  let span := Json.mkObj [("file", toJson (← getFileName)), ("line", toJson pos.line),
    ("column", toJson (pos.column + 1))]
  pure (some (Json.mkObj [("span", span), ("message", toJson message.getString)]))

private def sourceAssertions (stx : Syntax) : CommandElabM (List Json) := do
  let mut diagnostics := #[]
  for node in stx.topDown do
    if let some diagnostic ← sourceAssertion? node then
      diagnostics := diagnostics.push diagnostic
  return diagnostics.toList

private def registerAssertions (name : Name) (operation : Option String)
    (diagnostics : List Json) : CommandElabM Unit := do
  unless diagnostics.isEmpty do
    modifyEnv fun env => assertionRegistry.addEntry env (name, operation, diagnostics)

private initialize failedDeclarations : EnvExtension NameSet ←
  registerEnvExtension (pure {})

def hasFailedDeclaration : CommandElabM _root_.Bool := do
  return !(failedDeclarations.getState (← getEnv)).isEmpty

private def checkContractSyntax (source : Syntax) : CommandElabM Unit := do
  let some bad := source.find? (fun node => [``unknownSizedType, ``solidityEquality,
      ``infixSubtraction, ``unclosedConstructor, ``circuitCallWithMessage, ``entryCallWithMessage,
      ``constructorCallWithMessage].contains node.getKind)
    | return
  if bad.isOfKind ``unknownSizedType then
    let name := bad[0].getId.toString
    let width := bad[1].isNatLit?.getD 0
    let choices := ["UInt", "UIntRange", "Bytes"].map fun ty => s!"{ty} {width}"
    let typed := s!"{name} {width}"
    throwErrorAt bad s!"Unknown sized type '{typed}'.{spellingHint typed choices}"
  if bad.isOfKind ``unclosedConstructor then
    throwErrorAt bad "Unclosed constructor.\nhelp: Add 'end' before the next declaration."
  if bad.isOfKind ``infixSubtraction then
    throwErrorAt bad[1] "unexpected token '-' in a contract expression"
  if bad.isOfKind ``solidityEquality then
    throwErrorAt bad[1] "Unexpected '=='.\nhelp: Use eq(a, b) for equality in a contract."
  let operation := bad[0].getId
  throwErrorAt bad s!"Unexpected '{operation}'.\nhelp: Use assert condition, \"message\" in a contract."

private def elaborateDeclaration (stx : Syntax) (body : CommandElabM Unit) : CommandElabM Unit := do
  let run := do
    checkContractSyntax stx
    body
  if (← readThe Lean.Elab.Command.Context).currRecDepth != 1 then return ← run
  let failed := failedDeclarations.getState (← getEnv)
  if stx.isOfKind ``contractCommand && !failed.isEmpty then
    for item in stx[4].getArgs do
      if item[2].isToken "uses" && failed.contains item[3].getId then return
  withLogging run
  if stx.hasMissing || (← get).messages.hasErrors then
    let name := if stx.isOfKind ``circuitCommand then stx[1].getId else Name.anonymous
    modifyEnv fun env => failedDeclarations.setState env (failed.insert name)

@[command_elab circuitCommand] def elabCircuit : CommandElab := fun stx => elaborateDeclaration stx do
  match stx with
  | `(noctium_circuit $name:ident where $stmts:nlcstmt* end) =>
    let sourceNames := syntaxIdentifiers stx
    let mut env : Bindings := []
    let mut nominalEnv : CircuitNominalEnv := []
    let mut inputs : Array (TSyntax `term) := #[]
    let mut inputInfo := []
    let mut publicInputInfo := []
    let mut nominalUIntInputInfo := []
    let mut nominalEnumEnv : List (String × Option NominalEnumType) := []
    let mut nominalEnumInputInfo := []
    let mut nominalFieldEnv : List (String × Option NominalFieldType) := []
    let mut nominalFieldInputInfo := []
    let mut contractRefEnv : List (String × Name) := []
    let mut contractRefInfo : List (String × Name) := []
    let mut tupleInputs : List CircuitTupleInput := []
    let mut aggregateInputInfo : List CallInputView := []
    let mut offeredCoins : List String := []
    let mut outputs : Array (TSyntax `term) := #[]
    let mut outputInfo : List (String × Ty) := []
    let mut nominalUIntOutputInfo := []
    let mut nominalEnumOutputInfo := []
    let mut nominalFieldOutputInfo := []
    let mut traces : List (String × LeafTrace) := []
    let mut outputTraces : List (String × LeafTrace) := []
    let mut constraints : Array (TSyntax `term) := #[]
    for stmt in stmts do
      match stmt with
      | `(nlcstmt| public $id:ident : $ty:nltype)
      | `(nlcstmt| private $id:ident : $ty:nltype) =>
        ensureFresh env id
        let isPublic := stmt.raw[0].getAtomVal == "public"
        let visibility ← if isPublic then `(Noctium.Visibility.public) else `(Noctium.Visibility.private)
        let span ← spanTerm stmt
        if let some fieldTypes := circuitTupleInputFields? ty then do
          unless !fieldTypes.isEmpty do
            throwErrorAt ty "ordinary circuit tuple inputs require at least one scalar field"
          if inputInfo.any (fun input => input.1 == id.getId.toString) then
            throwErrorAt id s!"duplicate Noctium input '{id.getId}'"
          if outputInfo.any (fun item => item.1 == id.getId.toString) then
            throwErrorAt id s!"tuple input '{id.getId}' conflicts with an earlier output"
          let fieldSourceTypes ← fieldTypes.mapM fun fieldType => do
            if (circuitTupleInputFields? fieldType).isSome then
              throwErrorAt fieldType "ordinary circuit tuple inputs require scalar fields"
            let sourceType ← readCircuitSourceType fieldType _root_.Bool.true _root_.Bool.true
            unless sourceType.type matches .native | .bool | .uint _ do
              throwErrorAt fieldType "ordinary circuit tuple inputs support only Native, Bool and UInt fields"
            pure sourceType
          let tupleType : Types.CompositeType :=
            .tuple (fieldSourceTypes.map fun field => .scalar field.type)
          let checkedLayout ← match Types.checkedExpansion Types.defaultLimits {} tupleType with
            | .ok checked => pure checked
            | .error diagnostic => throwErrorAt ty diagnostic.message
          let paths := Helpers.sourceLeafPaths checkedLayout.value id.getId.toString
          let leafTypes := Helpers.callViewLeafTypes checkedLayout.value
          unless paths.length == fieldSourceTypes.length && leafTypes.length == paths.length do
            throwErrorAt ty "tuple input leaf layout does not match its scalar fields"
          let viewFields := paths.zip leafTypes
          aggregateInputInfo := aggregateInputInfo ++ [{name := id.getId.toString, fields := viewFields}]
          let tupleInputIndex := tupleInputs.length
          let mut aliases : List String := []
          for (fieldSourceType, fieldIndex) in fieldSourceTypes.zipIdx do
            let fieldName := paths[fieldIndex]!
            if inputInfo.any (fun input => input.1 == fieldName) then
              throwErrorAt ty s!"tuple input leaf '{fieldName}' duplicates an earlier circuit input"
            let fieldTy := fieldSourceType.type
            let fieldTyTerm ← tyTerm fieldTy
            inputs := inputs.push (← `({ name := $(stringTerm fieldName), ty := $fieldTyTerm, visibility := $visibility, span := $span : Noctium.Input }))
            inputInfo := inputInfo ++ [(fieldName, fieldTy)]
            if isPublic then publicInputInfo := publicInputInfo ++ [(fieldName, fieldTy)]
            let mut alias := s!"_noctium_tuple_{tupleInputIndex}_{fieldIndex}"
            let mut suffix := 0
            while sourceNames.contains alias || env.any (fun binding => binding.1 == alias) do
              suffix := suffix + 1
              alias := s!"_noctium_tuple_{tupleInputIndex}_{fieldIndex}_{suffix}"
            let reference ← `(@Noctium.Expr.ref $fieldTyTerm $(stringTerm fieldName))
            env := (alias, fieldTy, reference) :: env
            nominalEnv := bindCircuitNominal nominalEnv alias fieldSourceType.nominalUInt
            nominalEnumEnv := bindNominalEnum nominalEnumEnv alias fieldSourceType.nominalEnum
            nominalFieldEnv := (alias, fieldSourceType.nominalField) ::
              nominalFieldEnv.filter (·.1 != alias)
            contractRefEnv := bindContractRef contractRefEnv alias fieldSourceType.contractRef
            if let some nominalUInt := fieldSourceType.nominalUInt then
              nominalUIntInputInfo := nominalUIntInputInfo ++ [(fieldName, nominalUInt)]
            if let some nominalEnum := fieldSourceType.nominalEnum then
              nominalEnumInputInfo := nominalEnumInputInfo ++ [(fieldName, nominalEnum)]
            if let some nominalField := fieldSourceType.nominalField then
              nominalFieldInputInfo := nominalFieldInputInfo ++ [(fieldName, nominalField)]
            if let some interface := fieldSourceType.contractRef then
              contractRefInfo := (fieldName, interface) :: contractRefInfo
            aliases := alias :: aliases
          let inputTyTerm ← tyTerm .native
          let tuplePlaceholder ← `(@Noctium.Expr.ref $inputTyTerm $(stringTerm id.getId.toString))
          env := (id.getId.toString, .native, tuplePlaceholder) :: env
          tupleInputs := tupleInputs ++ [{name := id.getId.toString, aliases := aliases.reverse}]
        else if isNamedType `OfferedCoin ty then
          let coinName := id.getId.toString
          let fields := offeredCoinInputs coinName
          for (fieldName, fieldTy) in fields do
            if inputInfo.any (fun input => input.1 == fieldName) then
              throwErrorAt id s!"duplicate Noctium input '{fieldName}'"
            inputs := inputs.push (← `({ name := $(stringTerm fieldName), ty := $(← tyTerm fieldTy), visibility := $visibility, span := $span : Noctium.Input }))
          inputInfo := inputInfo ++ fields
          if isPublic then publicInputInfo := publicInputInfo ++ fields
          aggregateInputInfo := aggregateInputInfo ++ [{name := coinName, fields}]
          offeredCoins := coinName :: offeredCoins
        else do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          let tt ← tyTerm t
          let inputName := id.getId.toString
          if inputInfo.any (fun input => input.1 == inputName) then
            throwErrorAt id s!"duplicate Noctium input '{id.getId}'"
          inputs := inputs.push (← `({ name := $(stringTerm inputName), ty := $tt, visibility := $visibility, span := $span : Noctium.Input }))
          env := (inputName, t, ← `(@Noctium.Expr.ref $tt $(stringTerm inputName))) :: env
          nominalEnv := bindCircuitNominal nominalEnv inputName sourceType.nominalUInt
          nominalEnumEnv := bindNominalEnum nominalEnumEnv inputName sourceType.nominalEnum
          nominalFieldEnv := (inputName, sourceType.nominalField) ::
            nominalFieldEnv.filter (·.1 != inputName)
          contractRefEnv := bindContractRef contractRefEnv inputName sourceType.contractRef
          if let some interface := sourceType.contractRef then
            contractRefInfo := (inputName, interface) :: contractRefInfo
          inputInfo := inputInfo ++ [(inputName, t)]
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntInputInfo := nominalUIntInputInfo ++ [(inputName, nominalUInt)]
          if let some nominalEnum := sourceType.nominalEnum then
            nominalEnumInputInfo := nominalEnumInputInfo ++ [(inputName, nominalEnum)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldInputInfo := nominalFieldInputInfo ++ [(inputName, nominalField)]
          if isPublic then publicInputInfo := publicInputInfo ++ [(inputName, t)]
      | `(nlcstmt| let $id:ident : $ty:nltype := $source:nlexpr) =>
        ensureFresh env id
        let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
        let t := sourceType.type
        let value ← resolveCircuitTupleProjections tupleInputs source
        if let some nominalEnum := sourceType.nominalEnum then
          unless nominalEnumForSourceExpression nominalEnumEnv value == some nominalEnum do
            throwErrorAt value "fieldless enum values must retain their declared type identity"
        let retain := (match t with | .uint _ => Bool.true | _ => Bool.false) || hasPartialScalar value
        let value ← if sourceType.nominalField.isSome ||
            hasCircuitNominalFieldReference nominalFieldEnv value.raw then
          checkedCircuitFieldExpression env nominalEnv nominalFieldEnv value sourceType
        else checkedSourceValue env nominalEnv contractRefEnv value sourceType
        if retain then
          -- Equality keeps partial range/underflow checks in unused bindings.
          -- Byte expressions have no equality operator on the source surface, so
          -- retain their evaluation in a typed let whose body is true.
          match t with
          | .bytes _ =>
            constraints := constraints.push
              (← bindExpression env "$byteRetain" t value [] fun _ =>
                return ((), ← `(Noctium.Expr.bool Bool.true))).2
          | _ =>
            constraints := constraints.push (← `(Noctium.Expr.eq $value $value))
        traces := (id.getId.toString, (← leafTrace (namedTraces env (withContractAddresses contractRefEnv traces)) source).1) :: traces
        env := (id.getId.toString, t, value) :: env
        nominalEnv := bindCircuitNominal nominalEnv id.getId.toString sourceType.nominalUInt
        nominalEnumEnv := bindNominalEnum nominalEnumEnv id.getId.toString sourceType.nominalEnum
        nominalFieldEnv := (id.getId.toString, sourceType.nominalField) ::
          nominalFieldEnv.filter (·.1 != id.getId.toString)
        contractRefEnv := bindContractRef contractRefEnv id.getId.toString sourceType.contractRef
      | `(nlcstmt| assert $value:nlexpr, $_:str) =>
        let value ← resolveCircuitTupleProjections tupleInputs value
        constraints := constraints.push (← if hasCircuitNominalFieldReference nominalFieldEnv value.raw then
          checkedCircuitFieldExpression env nominalEnv nominalFieldEnv value {type := .bool}
          else checkedSourceValue env nominalEnv contractRefEnv value {type := .bool})
      | `(nlcstmt| output $id:ident : $ty:nltype := $value:nlexpr) =>
        if outputInfo.any (fun p => p.1 == id.getId.toString) ||
            inputInfo.any (fun p => p.1 == id.getId.toString) ||
            tupleInputs.any (·.name == id.getId.toString) then
          throwErrorAt id "duplicate Noctium output '{id.getId}'"
        let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
        let t := sourceType.type
        let tt ← tyTerm t
        let (trace, _) ← leafTrace (namedTraces env (withContractAddresses contractRefEnv traces)) value
        unless trace matches .raw do
          outputTraces := (id.getId.toString, trace) :: outputTraces
        let value ← authorizeCommitmentOutput value inputInfo publicInputInfo sourceNames
        let value ← resolveCircuitTupleProjections tupleInputs value
        if let some nominalEnum := sourceType.nominalEnum then
          unless nominalEnumForSourceExpression nominalEnumEnv value == some nominalEnum do
            throwErrorAt value "fieldless enum values must retain their declared type identity"
        let value ← if sourceType.nominalField.isSome ||
            hasCircuitNominalFieldReference nominalFieldEnv value.raw then
          checkedCircuitFieldExpression env nominalEnv nominalFieldEnv value sourceType
        else checkedSourceValue env nominalEnv contractRefEnv value sourceType
        let span ← spanTerm stmt
        outputs := outputs.push (← `({ name := $(stringTerm id.getId.toString), ty := $tt, value := $value, span := $span : Noctium.Output }))
        outputInfo := outputInfo ++ [(id.getId.toString, t)]
        if let some nominalUInt := sourceType.nominalUInt then
          nominalUIntOutputInfo := nominalUIntOutputInfo ++ [(id.getId.toString, nominalUInt)]
        if let some nominalEnum := sourceType.nominalEnum then
          nominalEnumOutputInfo := nominalEnumOutputInfo ++ [(id.getId.toString, nominalEnum)]
        if let some nominalField := sourceType.nominalField then
          nominalFieldOutputInfo := nominalFieldOutputInfo ++ [(id.getId.toString, nominalField)]
        if let some interface := sourceType.contractRef then
          contractRefInfo := (id.getId.toString, interface) :: contractRefInfo
      | _ => throwErrorAt stmt "unsupported Noctium circuit statement"
    let span ← spanTerm stx
    let fullName := (← getCurrNamespace) ++ name.getId
    elabCommand (← `(def $name : Noctium.Circuit := { name := $(stringTerm fullName.toString), inputs := [$inputs,*], outputs := [$outputs,*], constraints := [$constraints,*], span := $span }))
    unsafe checkGeneratedCircuit fullName
    registerAssertions fullName none (← sourceAssertions stx)
    modifyEnv fun e => circuitRegistry.addEntry e {
      declName := fullName
      inputs := inputInfo
      publicInputs := publicInputInfo
      outputs := outputInfo
      nominalUIntInputs := nominalUIntInputInfo
      nominalUIntOutputs := nominalUIntOutputInfo
      nominalEnumInputs := nominalEnumInputInfo
      nominalEnumOutputs := nominalEnumOutputInfo
      nominalFieldInputs := nominalFieldInputInfo
      nominalFieldOutputs := nominalFieldOutputInfo
      outputTraces
      contractRefBindings := contractRefInfo
      aggregateInputs := aggregateInputInfo
      offeredCoins
    }
  | _ => throwUnsupportedSyntax

private def CircuitInfo.readableInputs (info : CircuitInfo) : List (String × Ty) :=
  let offered := info.offeredCoins.flatMap offeredCoinInputs
  info.inputs.filter fun input => !offered.contains input

private def addReferences (env : Bindings) (items : List (String × Ty)) : CommandElabM Bindings := do
  let mut env := env
  for (name, ty) in items do
    if env.any (fun p => p.1 == name) then throwError "ambiguous circuit input/output '{name}'"
    env := (name, ty, ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))) :: env
  pure env

/-- Check and quote a source expression against an explicit typed alias
environment. Authoring uses this to retain logical expressions across aggregate
output expansion without adding physical circuit outputs. -/
def quoteSourceExpression (env : List (String × Ty × TSyntax `term))
    (stx : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  checkedExpression env stx ty

private def addLogicalReferences (env : Bindings)
    (items : List (String × Ty × Name)) : CommandElabM Bindings := do
  let mut env := env
  for (name, ty, declaration) in items do
    if env.any (fun p => p.1 == name) then
      throwError "ambiguous logical output alias '{name}'"
    let value : TSyntax `term := ⟨mkIdent declaration⟩
    env := (name, ty, value) :: env
  pure env

private def addReferenceAs (env : Bindings) (sourceName internalName : String) (ty : Ty) :
    CommandElabM Bindings := do
  pure ((sourceName, ty, ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm internalName))) :: env)

private inductive MerkleLeafType where
  | scalar (ty : Ty)
  | record (fields : List (String × Ty))
  | enumeration (type : NominalEnumType)
  deriving BEq

private structure OptionalRecordHead where
  presentName : String
  recordName : String
  environment : Types.CompositeEnv
  type : Types.CompositeType
  fields : List (String × Ty)
  fieldPaths : List (List String × String × Ty) := []
  nominalUIntFields : List (String × NominalUIntType) := []

private structure CollectionNominals where
  /-- Nominal identities for each Map key, followed by the member key for a leaf Set. -/
  pathKeys : List (Option NominalUIntType) := []
  /-- Nominal Field identities for the same keys, currently used by root scalar Sets. -/
  pathFieldKeys : List (Option NominalFieldType) := []
  scalarValue : Option NominalUIntType := none
  scalarFieldValue : Option NominalFieldType := none

private def CollectionNominals.isEmpty (nominals : CollectionNominals) : _root_.Bool :=
  nominals.scalarValue.isNone && nominals.scalarFieldValue.isNone && nominals.pathKeys.all Option.isNone &&
    nominals.pathFieldKeys.all Option.isNone

private def directNominalUIntMaps (schema : List (String × StateKind))
    (nominals : List (String × CollectionNominals)) : List (String × NominalUIntMap) :=
  schema.filterMap fun (name, kind) => do
    let .map .. := kind | none
    let some metadata := nominals.lookup name | none
    let [key] := metadata.pathKeys | none
    if key.isNone && metadata.scalarValue.isNone then none
    else some (name, {key := key, value := metadata.scalarValue})

private def directNominalFieldMapLabels (schema : List (String × StateKind))
    (nominals : List (String × CollectionNominals))
    (label : CollectionNominals → Option NominalFieldType) : List (String × String) :=
  schema.filterMap fun (name, kind) => do
    let .map .. := kind | none
    let metadata ← nominals.lookup name
    let nominal ← label metadata
    some (name, nominal.name)

private structure CoinBinding where
  owned : _root_.Bool := _root_.Bool.false
  present : Option String := none
  ownWhen : Option String := none
  discarded : _root_.Bool := _root_.Bool.false
  created : _root_.Bool := _root_.Bool.false
  beforeCheckpoint : _root_.Bool := _root_.Bool.false

private def CoinBinding.condition (coin : CoinBinding) : Option String :=
  coin.present <|> coin.ownWhen

private structure EntryEffects where
  sites : Array (TSyntax `term) := #[]
  rawClaim : _root_.Bool := _root_.Bool.false
  constructing : _root_.Bool := _root_.Bool.false
  sequences : List CallInputView := []
  iterations : Nat := 0
  diagnostics : Array Json := #[]
  env : Bindings
  nominalUIntBindings : CircuitNominalEnv := []
  nominalFieldBindings : List (String × Option NominalFieldType) := []
  nominalUIntCells : List (String × NominalUIntType) := []
  nominalFieldCells : List (String × NominalFieldType) := []
  nominalUIntLists : List (String × NominalUIntType) := []
  nominalCollections : List (String × CollectionNominals) := []
  contractRefBindings : List (String × Name) := []
  contractRefState : List (String × Name) := []
  recordFieldTypes : List (String × List (String × CircuitSourceType)) := []
  recordKeyFieldTypes : List (String × List (String × CircuitSourceType)) := []
  traces : List (String × LeafTrace) := []
  merkleLeafTypes : List (String × MerkleLeafType) := []
  optionalRecordHeads : List OptionalRecordHead := []
  terms : Array (TSyntax `term) := #[]
  spans : Array (TSyntax `term) := #[]
  guards : Array (TSyntax `term) := #[]
  returns : Array (TSyntax `term) := #[]
  returnContractRefs : List (String × Name) := []
  returnNominalUInts : List (String × NominalUIntType) := []
  returnNominalFields : List (String × NominalFieldType) := []
  returnViews : Array (TSyntax `term) := #[]
  nextLocal : Nat := 0
  usedLocalNames : List String := []
  coins : List (String × CoinBinding) := []
  offeredCoins : List String := []
  coinState : List String := []
  unusedCoins : List (TSyntax `ident) := []
  presentCoins : List String := []
  callerValues : List (TSyntax `term) := []
  ownAddresses : List (TSyntax `term) := []

private def EntryEffects.addressTraces (state : EntryEffects) : List (String × LeafTrace) :=
  withContractAddresses state.contractRefBindings state.traces

private def elaborateLedgerFieldValues (state : EntryEffects) (payload : TSyntax `nlleaves)
    (fields : List (String × Ty)) (fieldTypes : List (String × CircuitSourceType) := []) :
    CommandElabM (TSyntax `term) := do
  let checked ← checkedLedgerFieldValues state.env payload fields fieldTypes
    state.nominalUIntBindings state.contractRefBindings state.nominalFieldBindings
  let values ← checked.mapM fun (ty, value) => do
    `(Noctium.LedgerFieldExpr.mk $(← tyTerm ty) $value)
  let values := values.toArray
  `(([$values,*] : List Noctium.LedgerFieldExpr))

/-- The first token of a form. `Syntax.getHead?` returns a whole node that a macro built, so it
cannot answer this. -/
private partial def firstToken? : Syntax → Option Syntax
  | .node _ _ children => children.findSome? firstToken?
  | .missing => none
  | token => some token

private def startsWith (word : String) (form : Syntax) : _root_.Bool :=
  (firstToken? form).any (·.isToken word)

/-- The condition of a `when` form: each of them is `when`, the condition, and the operation.
Another shape is refused, so that a new form cannot lose its condition. -/
private def whenCondition? (form : Syntax) : CommandElabM (Option (TSyntax `nlexpr)) := do
  unless startsWith "when" form do return none
  let categories := (Parser.parserExtension.getState (← getEnv)).categories
  let isExpression := (categories.find? `nlexpr).any (·.kinds.contains form[1].getKind)
  unless form[0].isAtom && isExpression do
    throwErrorAt form "a `when` form needs its condition directly after `when`"
  return some ⟨form[1]⟩

/-- The guard of one constructor statement, from its `when` condition. -/
private def constructorGuardTerm (env : Bindings) (nominalEnv : CircuitNominalEnv)
    (initializer : TSyntax `nlconstructorinit) : CommandElabM (TSyntax `term) := do
  match ← whenCondition? initializer with
  | none => `(none)
  | some condition =>
    `(some $(← checkedCircuitSourceExpression env nominalEnv condition {type := .bool}))

private def elaborateConstructorRecordListPush (schema : List (String × StateKind))
    (bindings : EntryEffects) (initializer : TSyntax `nlconstructorinit)
    (stateName : TSyntax `ident) (payload : TSyntax `nlleaves) :
    CommandElabM (TSyntax `term) := do
  let destination := stateName.getId.toString
  let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
  let some (.tree (.«list» environment (.structure recordType))) := schema.lookup destination
    | throwErrorAt stateName "constructor record pushFront requires a root record List"
  let fields ← match LedgerValueType.listElementFields environment (.structure recordType) with
    | .ok fields => pure fields
    | .error message => throwErrorAt stateName message
  let values ← elaborateLedgerFieldValues bindings payload fields
    ((bindings.recordFieldTypes.lookup destination).getD [])
  `(Noctium.ConstructorAction.pushRecordList $(stringTerm destination) $values $guard)

private def elaborateRecordMapKeyFields (state : EntryEffects) (storage : TSyntax `ident)
    (payload : TSyntax `nlleaves) (fields : List (String × Ty)) : CommandElabM (TSyntax `term) :=
  elaborateLedgerFieldValues state payload fields
    ((state.recordKeyFieldTypes.lookup storage.getId.toString).getD [])

private def EntryEffects.collectionNominals (state : EntryEffects) (storage : TSyntax `ident) : CollectionNominals :=
  (state.nominalCollections.lookup storage.getId.toString).getD {}

private def checkedRootMapKey (state : EntryEffects) (storage : TSyntax `ident)
    (key : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings key
    {type := ty, nominalUInt := (state.collectionNominals storage).pathKeys.head?.join,
      nominalField := (state.collectionNominals storage).pathFieldKeys.head?.join}
    state.nominalFieldBindings

private def lowerMapPath (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (List (TSyntax `term) × LedgerValueType) :=
  if let .numberedSet ty := schema then do
    let members := LedgerValueType.map ty (.scalar (.uint (2 ^ 64 - 1)))
    let [key] := keys | do
      let (path, result) ← lowerTreePath state.env members keys
      return ((← numberedComponent 1) :: path, result)
    let value ← checkedRootMapKey state storage key ty
    let memberKey ← `(Noctium.PathKey.mk $(← tyTerm ty) $value)
    return ([← numberedComponent 1, memberKey], .scalar (.uint (2 ^ 64 - 1)))
  else lowerTreePath state.env schema keys state.nominalUIntBindings
    (state.collectionNominals storage).pathKeys (state.collectionNominals storage).pathFieldKeys
    state.nominalFieldBindings

private def lowerListPath (schema : List (String × StateKind)) (state : EntryEffects)
    (path : TSyntax `nlpath) :
    CommandElabM (TSyntax `ident × TSyntax `term × Types.CompositeEnv ×
      Types.CompositeType × List (String × Ty)) := do
  let (storage, sourceKeys) ← sourcePathParts path
  unless sourceKeys.length ≤ 13 do
    throwErrorAt path "List paths support at most 13 map keys"
  let treeSchema ← treeStateSchema schema storage
  let (keys, value) ← lowerMapPath state storage treeSchema sourceKeys
  let .«list» environment type := value
    | throwErrorAt path "List operation path must select a List value"
  let fields ← match LedgerValueType.listElementFields environment type with
    | .ok fields => pure fields
    | .error message => throwErrorAt path message
  pure (storage, ← pathKeysTerm keys, environment, type, fields)

private def counterPathTerm (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (TSyntax `term) := do
  if let .numberedSet _ := schema then
    unless keys.isEmpty do throwError "NumberedSet counter requires a root path"
    return ← pathKeysTerm [← numberedComponent 0]
  let (path, result) ← lowerMapPath state storage schema keys
  let .counter := result | throwError "Counter operation path must select a Counter value"
  pathKeysTerm path

private def lowerMapEntryPath (state : EntryEffects) (storage : TSyntax `ident) (schema : LedgerValueType)
    (keys : List (TSyntax `nlexpr)) : CommandElabM (TSyntax `term × LedgerValueType) :=
  if let .numberedSet ty := schema then do
    let [key] := keys | throwErrorAt storage "NumberedSet requires one key"
    let value ← checkedRootMapKey state storage key ty
    let memberKey ← `(Noctium.PathKey.mk $(← tyTerm ty) $value)
    return (← pathKeysTerm [← numberedComponent 1, memberKey], .map ty (.scalar (.uint (2 ^ 64 - 1))))
  else lowerCollectionEntryPath state.env schema keys state.nominalUIntBindings
    (state.collectionNominals storage).pathKeys (state.collectionNominals storage).pathFieldKeys
    state.nominalFieldBindings

private def checkedMapValue (state : EntryEffects) (storage : TSyntax `ident)
    (value : TSyntax `nlexpr) (ty : Ty) : CommandElabM (TSyntax `term) :=
  let nominals := state.collectionNominals storage
  checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
    {type := ty, nominalUInt := nominals.scalarValue, nominalField := nominals.scalarFieldValue}
    state.nominalFieldBindings

/-- The address type of an expression, or `none` for raw Bytes32. -/
private def nominalBytes32Of (state : EntryEffects) (expression : TSyntax `nlexpr)
    (operation : String) : CommandElabM (Option NominalBytes32) := do
  match (← leafTrace (namedTraces state.env state.addressTraces) expression).1.role with
  | .nominal type => pure (some type)
  | .raw => pure none
  | .undetermined => throwErrorAt expression
      s!"{operation} cannot determine one address type for this value"

private def requireNominalBytes32Argument (state : EntryEffects)
    (expression : TSyntax `nlexpr) (expected : NominalBytes32) (branch : String) :
    CommandElabM Unit := do
  let some actual ← nominalBytes32Of state expression s!"PublicAddress.{branch}"
    | throwErrorAt expression
        s!"PublicAddress.{branch} requires a nominal {expected.displayName} value"
  unless actual == expected do
    throwErrorAt expression
      s!"PublicAddress.{branch} expects {expected.displayName}, got {actual.displayName}"

private partial def boolLiteralValue? (expression : TSyntax `nlexpr) : Option _root_.Bool :=
  match expression with
  | `(nlexpr| true) => some _root_.Bool.true
  | `(nlexpr| false) => some _root_.Bool.false
  | `(nlexpr| disclose($value)) => boolLiteralValue? value
  | _ => none

private def checkUnshieldedRecipientTag (state : EntryEffects)
    (isContract recipient : TSyntax `nlexpr) : CommandElabM Unit := do
  match ← nominalBytes32Of state recipient "claimUnshieldedCoinSpend" with
  | none => pure ()
  | some .zswapCoinPublicKey =>
    throwErrorAt recipient
      "claimUnshieldedCoinSpend cannot use a ZswapCoinPublicKey recipient"
  | some nominal =>
    let expectedContract := nominal == .contractAddress
    let some actualContract := boolLiteralValue? isContract
      | throwErrorAt isContract
          "claimUnshieldedCoinSpend needs a literal tag for a nominal recipient; use claimUnshieldedCoinSpendTo"
    unless actualContract == expectedContract do
      let expectedBranch := if expectedContract then "true for ContractAddress" else "false for UserAddress"
      throwErrorAt isContract
        s!"claimUnshieldedCoinSpend tag must be {expectedBranch}"

private def addNominalBytes32Binding (state : EntryEffects) (name : String)
    (type : NominalBytes32) : EntryEffects :=
  {state with traces := (name, .ofRole (.nominal type)) :: state.traces}

private def effectGuardTerm (state : EntryEffects) (parent : Option (TSyntax `term))
    (effect : TSyntax `nleffect) : CommandElabM (TSyntax `term) := do
  let explicit ← match ← whenCondition? effect with
    | none => pure none
    | some condition => pure (some (← checkedSourceValue state.env state.nominalUIntBindings
        state.contractRefBindings condition {type := .bool} state.nominalFieldBindings))
  match parent, explicit with
  | none, none => `(none)
  | none, some condition => `(some $condition)
  | some parent, none => `(some $parent)
  | some parent, some condition =>
    `(some (Noctium.Backend.Impact.activityGuardWithin $parent $condition))

private def merkleForeignFieldWidths : Foreign.Kind → List Nat
  | .base _ | .scalar .secp256k1 | .scalar .secp256r1 => [24, 8]
  | .scalar .curve25519 => [26, 7]
  | .point .curve25519 => [24, 8, 24, 8]
  | .point .secp256k1 | .point .secp256r1 => [24, 8, 24, 8, 32]

private def merkleLeafWidth : Ty → Option Nat
  | .native => some 32
  | .bool => some 1
  | .uint maximum => some (maximum.log2 / 8 + 1)
  | .bytes length => some length
  | .jubjubPoint => some 64
  | .foreign kind => some (merkleForeignFieldWidths kind).sum
  | _ => none

private partial def concatMerkleLeafBytes : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(Noctium.Expr.bytesLiteral 0 [])
  | [bytes] => pure bytes
  | chunks => do
    -- Balance concatenation to bound the byte materialized at each level.
    let mid := chunks.length / 2
    let left ← concatMerkleLeafBytes (chunks.take mid)
    let right ← concatMerkleLeafBytes (chunks.drop mid)
    `(Noctium.Expr.concatBytes $left $right)

private def encodeMerkleLeafScalar (ty : Ty) (value : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  match ty with
  | .native => `(Noctium.Expr.toBytes32 $value)
  | .bool => `(Noctium.Expr.select $value
      (Noctium.Expr.bytesLiteral 1 [1]) (Noctium.Expr.bytesLiteral 1 [0]))
  | .uint maximum => `(Noctium.Expr.sliceBytes
      (Noctium.Expr.toBytes32 (Noctium.Expr.cast Noctium.Ty.native $value)) 0
      $(natTerm (maximum.log2 / 8 + 1)))
  | .bytes _ => pure value
  | .jubjubPoint => do
    let x ← `(Noctium.Expr.jubjubCoordinate $value 0)
    let y ← `(Noctium.Expr.jubjubCoordinate $value 1)
    let xBytes ← `(Noctium.Expr.toBytes32 $x)
    let yBytes ← `(Noctium.Expr.toBytes32 $y)
    `(Noctium.Expr.concatBytes $xBytes $yBytes)
  | .foreign kind => do
    let chunks ← (merkleForeignFieldWidths kind).zipIdx.mapM fun (width, index) => do
      let field ← `(Noctium.Expr.foreignEncodedField $value $(natTerm index))
      let bytes ← `(Noctium.Expr.toBytes32 $field)
      `(Noctium.Expr.sliceBytes $bytes 0 $(natTerm width))
    concatMerkleLeafBytes chunks
  | _ => throwError "unsupported MerkleTree leaf type"

private def merkleLeafHash (values : List (Ty × TSyntax `term)) :
    CommandElabM (TSyntax `term) := do
  let chunks ← values.mapM fun (ty, value) => encodeMerkleLeafScalar ty value
  let domain ← `(Noctium.Expr.bytesLiteral 6 [109, 100, 110, 58, 108, 104])
  let bytes ← concatMerkleLeafBytes (domain :: chunks)
  `(Noctium.Expr.sha256 $bytes)

private def merkleLeafValues (state : EntryEffects) (ty : MerkleLeafType)
    (leaf : Option (TSyntax `nlledgervalue)) : CommandElabM (List (Ty × TSyntax `term)) := do
  match leaf with
  | none =>
    let types := match ty with
      | .scalar scalar => [scalar]
      | .record fields => fields.map Prod.snd
      | .enumeration enumeration => [enumeration.valueType]
    types.mapM fun field => do
      pure (field, ← `(Noctium.GuardedExpression.zeroValue $(← tyTerm field)))
  | some payload =>
    match ty with
    | .scalar scalar => do
      let `(nlledgervalue| $value:nlexpr) := payload
        | throwErrorAt payload "scalar MerkleTree leaf expects one expression"
      pure [(scalar, ← checkedExpression state.env value scalar)]
    | .record fields => do
      let `(nlledgervalue| $values:nlleaves) := payload
        | throwErrorAt payload "record MerkleTree leaf expects fields(...)"
      checkedLedgerFieldValues state.env values fields
    | .enumeration enumeration => do
      let `(nlledgervalue| $value:nlexpr) := payload
        | throwErrorAt payload "fieldless enum MerkleTree leaf expects one enum value"
      let (_, _, ordinal) ← circuitSourceExpression state.env state.nominalUIntBindings value
      let some actual ← enumForOrdinal ordinal
        | throwErrorAt value "MerkleTree enum leaf type mismatch"
      unless actual == enumeration do
        throwErrorAt value "MerkleTree enum leaf type mismatch"
      pure [(enumeration.valueType,
        ← checkedExpression state.env value enumeration.valueType)]

private def merkleWriteTerm (storage : TSyntax `ident) (keys hash : TSyntax `term)
    (nested : _root_.Bool) (index : Option (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let name := stringTerm storage.getId.toString
  match nested, index with
  | Bool.false, none => `(Noctium.Effect.merkleTreeInsertHash $name $hash)
  | Bool.true, none => `(Noctium.Effect.merkleTreeInsertHashAt $name $keys $hash)
  | Bool.false, some index => `(Noctium.Effect.merkleTreeInsertHashIndex $name $hash $index)
  | Bool.true, some index => `(Noctium.Effect.merkleTreeInsertHashIndexAt $name $keys $hash $index)

private def elaborateTypedMerkleWrite (schema : List (String × StateKind)) (path : TSyntax `nlpath)
    (leaf : Option (TSyntax `nlledgervalue)) (index : Option (TSyntax `nlexpr)) (fieldOnly : _root_.Bool)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
  let some ty := state.merkleLeafTypes.lookup storage.getId.toString
    | throwErrorAt path "MerkleTree path is missing its declared leaf type"
  if fieldOnly && ty != .scalar .native then
    throwErrorAt path "insertField requires a Native MerkleTree leaf"
  let hash ← merkleLeafHash (← merkleLeafValues state ty leaf)
  let index ← index.mapM fun index => checkedExpression state.env index (.uint (2 ^ 64 - 1))
  let term ← merkleWriteTerm storage keys hash nested index
  pure {state with terms := state.terms.push term}

private def chooseBranchLocalName (env : Bindings) (used : List String) (next : Nat)
    (namePrefix : String := "noctium_if_local_") :
    String × Nat := Id.run do
  let mut candidateIndex := next
  let mut candidate := s!"{namePrefix}{candidateIndex}"
  while env.any (fun binding => binding.1 == candidate) || used.contains candidate do
    candidateIndex := candidateIndex + 1
    candidate := s!"{namePrefix}{candidateIndex}"
  return (candidate, candidateIndex + 1)

private def freshReadName (depth : Nat) (state : EntryEffects) (destination : TSyntax `ident) :
    CommandElabM (String × EntryEffects) := do
  ensureFresh state.env destination
  let sourceName := destination.getId.toString
  if depth == 0 then return (sourceName, state)
  let (internalName, nextLocal) :=
    chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
  return (internalName, {state with nextLocal, usedLocalNames := internalName :: state.usedLocalNames})

private def bindReadName (state : EntryEffects) (sourceName internalName : String) (ty : Ty) :
    CommandElabM EntryEffects := do
  let env ← if sourceName == internalName then addReferences state.env [(sourceName, ty)]
    else addReferenceAs state.env sourceName internalName ty
  pure {state with env}

private def bindLedgerRecordFields (state : EntryEffects) (destination : TSyntax `ident)
    (depth : Nat) (fields : List (String × Ty))
    (fieldTypes : List (String × CircuitSourceType) := []) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let mut updated := state
  let mut destinations := #[]
  for (field, ty) in fields do
    let sourceName := s!"{destination.getId}_{field}"
    if updated.env.any (fun binding => binding.1 == sourceName) then
      throwErrorAt destination s!"duplicate ledger record read field {sourceName}"
    let internalName ← if depth == 0 then pure sourceName else do
      let (candidate, nextLocal) := chooseBranchLocalName updated.env
        updated.usedLocalNames updated.nextLocal
      updated := {updated with nextLocal, usedLocalNames := candidate :: updated.usedLocalNames}
      pure candidate
    updated ← bindReadName updated sourceName internalName ty
    let sourceType := fieldTypes.lookup field
    let contractRefBindings := bindContractRef updated.contractRefBindings sourceName
      (sourceType.bind (·.contractRef))
    let nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings sourceName
      (sourceType.bind (·.nominalUInt))
    let nominalFieldBindings := (sourceName, sourceType.bind (·.nominalField)) ::
      updated.nominalFieldBindings.filter (·.1 != sourceName)
    updated := {updated with contractRefBindings, nominalUIntBindings, nominalFieldBindings}
    destinations := destinations.push (← `(($(stringTerm internalName), $(← tyTerm ty))))
  pure (updated, ← `(([$destinations,*] : List (String × Noctium.Ty))))

private def elaborateTokenBalanceRead (state : EntryEffects) (depth : Nat)
    (destination : TSyntax `ident) (color tag : TSyntax `nlexpr)
    (comparison : Option (_root_.Bool × TSyntax `nlexpr)) :
    CommandElabM EntryEffects := do
  let (readName, updated) ← freshReadName depth state destination
  let color ← checkedExpression updated.env color (.bytes 32)
  let tag ← checkedExpression updated.env tag .bool
  let (resultTy, query) ← match comparison with
    | none => pure (.uint balanceMaximum, ← `(Noctium.BalanceQuery.exact))
    | some (less, source) => do
      let limit ← checkedExpression updated.env source (.uint balanceMaximum)
      let direction ← if less then `(Bool.true) else `(Bool.false)
      pure (.bool, ← `(Noctium.BalanceQuery.compare $direction $limit))
  let term ← `(Noctium.Effect.readTokenBalance $(stringTerm readName) $color $tag $query)
  let updated := {updated with terms := updated.terms.push term}
  bindReadName updated destination.getId.toString readName resultTy
private def elaborateBlockTimeRead (state : EntryEffects) (depth : Nat)
    (destination : TSyntax `ident) (before : _root_.Bool) (deadline : TSyntax `nlexpr)
    (complementGuard : Option (TSyntax `term) := none) :
    CommandElabM EntryEffects := do
  let value ← checkedExpression state.env deadline (.uint (2 ^ 64 - 1))
  let (name, updated) ← freshReadName depth state destination
  let direction ← if before then `(Bool.true) else `(Bool.false)
  let term ← `(Noctium.Effect.blockTimeCompare $(stringTerm name) $direction $value)
  let updated := {updated with terms := updated.terms.push term}
  let sourceName := destination.getId.toString
  let some guard := complementGuard | bindReadName updated sourceName name .bool
  let complemented ← `(Noctium.Expr.select (Noctium.Expr.ref $(stringTerm name))
    (Noctium.Expr.bool Bool.false) (Noctium.Expr.bool Bool.true))
  -- The inactive strict read produces false, so complement only an active observation.
  let result ← `(match ($guard : Option (Noctium.Expr Noctium.Ty.bool)) with
    | none => $complemented
    | some active => Noctium.Expr.select active $complemented (Noctium.Expr.bool Bool.false))
  pure {updated with env := (sourceName, .bool, result) :: updated.env}

private def elaborateUnshieldedMintTo (state : EntryEffects)
    (domain amount isContract recipient : TSyntax `nlexpr) (destination : TSyntax `ident)
    (guard span : TSyntax `term) : CommandElabM EntryEffects := do
  ensureFresh state.env destination
  checkUnshieldedRecipientTag state isContract recipient
  let destinationName := destination.getId.toString
  let (selfName, nextLocal) := chooseBranchLocalName state.env
    (destinationName :: state.usedLocalNames) state.nextLocal "noctium_mint_self_"
  let selfIdent := mkIdent (Name.mkSimple selfName)
  let selfRef ← `(Noctium.Expr.ref (ty := Noctium.Ty.bytes 32) $(stringTerm selfName))
  let addressEnv := (selfName, Ty.bytes 32, selfRef) :: state.env
  let colorSource ← `(nlexpr| tokenType($domain, $selfIdent:ident))
  let selfSource ← `(nlexpr| eq($recipient, $selfIdent:ident))
  let color ← checkedExpression addressEnv colorSource (.bytes 32)
  let isSelf ← checkedExpression addressEnv selfSource .bool
  let domain ← checkedExpression state.env domain (.bytes 32)
  let mintAmount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
  let wideAmount ← `(Noctium.Expr.cast (Noctium.Ty.uint $(natTerm balanceMaximum)) $mintAmount)
  let isContract ← checkedExpression state.env isContract .bool
  let recipient ← checkedExpression state.env recipient (.bytes 32)
  let mint ← `(Noctium.Effect.mintUnshielded $domain $mintAmount)
  let addressRead ← `(Noctium.Effect.readContractAddress $(stringTerm selfName))
  let claim ← `(Noctium.Effect.claimUnshieldedCoinSpend
    $color $wideAmount (Noctium.Expr.bool Bool.true) $isContract $recipient)
  let credit ← `(Noctium.Effect.incUnshieldedInputs $color $wideAmount (Noctium.Expr.bool Bool.true))
  let creditSelf ← `(Noctium.Backend.Impact.activityGuardWithin
    $isContract $isSelf)
  let (creditGuard, result) ← match guard with
    | `(term| none) => pure (← `(some $creditSelf), color)
    | `(term| some $active) => do
      let creditGuard ← `(some (Noctium.Backend.Impact.activityGuardWithin $active $creditSelf))
      let result ← `(Noctium.Backend.Impact.valueWithin $active $color)
      pure (creditGuard, result)
    | _ => throwError "invalid unshielded mint activity guard"
  pure {state with
    terms := state.terms.push mint |>.push addressRead |>.push claim |>.push credit
    spans := state.spans.push span |>.push span |>.push span
    guards := state.guards.push guard |>.push guard |>.push creditGuard
    env := (destinationName, .bytes 32, result) :: state.env
    nextLocal
    usedLocalNames := selfName :: state.usedLocalNames}

private def elaborateCounterLessThan (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (threshold : TSyntax `nlexpr)
    (destination : TSyntax `ident) (depth : Nat) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let keys ← counterPathTerm state storage treeSchema sourceKeys
  let threshold ← checkedExpression state.env threshold (.uint (2 ^ 64 - 1))
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.counterLessThan
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $threshold)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

private def bindMapRead (state : EntryEffects) (storage destination : TSyntax `ident)
    (readName : String) (valueTy : Ty) : CommandElabM EntryEffects := do
  let updated ← bindReadName state destination.getId.toString readName valueTy
  let metadata := state.collectionNominals storage
  let bindings := bindCircuitNominal updated.nominalUIntBindings destination.getId.toString
    metadata.scalarValue
  let fieldBindings := match metadata.scalarFieldValue with
    | none => updated.nominalFieldBindings
    | some field => (destination.getId.toString, some field) :: updated.nominalFieldBindings
  pure {updated with nominalUIntBindings := bindings, nominalFieldBindings := fieldBindings}

private def elaborateTreeRead (storage destination : TSyntax `ident)
    (keys : List (TSyntax `nlexpr))
    (treeSchema : LedgerValueType) (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (path, result) ← match treeSchema, keys with
    | .numberedSet _, [] => pure ([← numberedComponent 0], LedgerValueType.counter)
    | _, _ => lowerMapPath state storage treeSchema keys
  let keys ← pathKeysTerm path
  match result with
  | .scalar valueTy => do
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.readPath $(stringTerm storage.getId.toString)
      $(stringTerm readName) $keys $(← tyTerm valueTy))
    let updated := {updated with terms := updated.terms.push term}
    bindMapRead updated storage destination readName valueTy
  | .composite environment (.structure typeId) => do
    let fields ← if path.isEmpty then
      match LedgerValueType.cellRecordFields environment (.structure typeId) with
      | .ok fields => pure fields
      | .error message => throwErrorAt destination message
    else match LedgerValueType.mapRecordFields environment (.structure typeId) with
      | .ok fields => pure fields
      | .error message => throwErrorAt destination message
    let (readName, updated) ← freshReadName depth state destination
    let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
    let (updated, destinations) ← bindLedgerRecordFields updated destination depth fields fieldTypes
    let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
    let term ← `(Noctium.Effect.readCompositePath
      $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $typeTerm $destinations)
    pure {updated with terms := updated.terms.push term}
  | .composite .. => throwErrorAt destination "native composite ledger reads require a named structure"
  | .map .. => throwErrorAt destination "nested map read must select a scalar or composite value"
  | .numberedSet _ => throwErrorAt destination "expected a NumberedSet operation"
  | .set _ => throwErrorAt destination "Set members do not have readable values"
  | .recordSet .. => throwErrorAt destination "Set members do not have readable values"
  | .recordMapKey .. => throwErrorAt destination "record Map values require a typed record key read"
  | .recordMapComposite .. => throwErrorAt destination "record Map values require a typed record key read"
  | .«list» .. => throwErrorAt destination "List reads require head or length"
  | .merkleTree .. => throwErrorAt destination "MerkleTree values are read through their operations"
  | .counter => do
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm path
    let ty := Ty.uint (2 ^ 64 - 1)
    let term ← `(Noctium.Effect.counterRead
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName ty

private def elaborateCounterBound (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (bound : TSyntax `term) (threshold : TSyntax `nlexpr)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let keys ← counterPathTerm state storage treeSchema sourceKeys
  let threshold ← checkedExpression state.env threshold (.uint (2 ^ 64 - 1))
  let term ← `(Noctium.Effect.counterBound
    $(stringTerm storage.getId.toString) $keys $bound $threshold)
  pure {state with terms := state.terms.push term}

private def elaborateCounterAdjust (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (subtract : _root_.Bool)
    (amount : TSyntax `nlexpr) (state : EntryEffects) : CommandElabM EntryEffects := do
  let maximum := 2 ^ 32 - 1
  let value ← match amount with
    | `(nlexpr| $n:num) => do
      unless n.getNat ≤ maximum do
        throwErrorAt amount "Counter adjustment exceeds the native u32 immediate"
      `(Noctium.Expr.uint $(natTerm maximum) $n)
    | _ => do
      let value ← checkedExpression state.env amount (.uint (2 ^ 16 - 1))
      `(Noctium.Expr.cast $(← tyTerm (.uint maximum)) $value)
  let (storage, keys) ← sourcePathParts path
  let treeSchema ← treeStateSchema schema storage
  let path ← counterPathTerm state storage treeSchema keys
  let direction ← if subtract then `(Bool.true) else `(Bool.false)
  let term ← `(Noctium.Effect.counterAdjust
    $(stringTerm storage.getId.toString) $path $direction $value)
  pure {state with terms := state.terms.push term}

private def elaborateListLength (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (destinationId : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, _, _) ← lowerListPath schema state path
  let (readName, updated) ← freshReadName depth state destinationId
  let term ← `(Noctium.Effect.listLength
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys)
  let updated := {updated with terms := updated.terms.push term}
  bindReadName updated destinationId.getId.toString readName (.uint (2 ^ 64 - 1))

private def listElementTypeTerm (source : Syntax) (type : Types.CompositeType) :
    CommandElabM (TSyntax `term) := do
  match type with
  | .scalar ty => `(Noctium.Types.CompositeType.scalar $(← tyTerm ty))
  | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
  | _ => throwErrorAt source "List elements must be scalar values or named records"

private def elaborateListHead (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (destination : TSyntax `ident) (depth : Nat)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, type, fields) ← lowerListPath schema state path
  let (readName, updated) ← freshReadName depth state destination
  let (updated, destinations) ← match type with
    | .scalar ty => do
      let updated ← bindReadName updated destination.getId.toString readName ty
      let nominalUInt := state.nominalUIntLists.lookup storage.getId.toString
      let nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings
        destination.getId.toString nominalUInt
      let interface := state.contractRefState.lookup storage.getId.toString
      let contractRefBindings := bindContractRef updated.contractRefBindings destination.getId.toString interface
      let updated := {updated with nominalUIntBindings, contractRefBindings}
      pure (updated, ← `([($(stringTerm readName), $(← tyTerm ty))]))
    | _ =>
      let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
      bindLedgerRecordFields updated destination depth fields fieldTypes
  let typeTerm ← listElementTypeTerm path type
  let term ← `(Noctium.Effect.listHead
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $typeTerm $destinations)
  pure {updated with terms := updated.terms.push term}

private def listLengthIsZero (storage : TSyntax `ident) (keys : TSyntax `term)
    (stem : String) (state : EntryEffects) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let (lengthName, nextLocal) := chooseBranchLocalName state.env
    state.usedLocalNames state.nextLocal stem
  let lengthEffect ← `(Noctium.Effect.listLength
    $(stringTerm storage.getId.toString) $(stringTerm lengthName) $keys)
  let maximum := 2 ^ 64 - 1
  let lengthType ← tyTerm (.uint maximum)
  let lengthRef ← `(@Noctium.Expr.ref $lengthType $(stringTerm lengthName))
  let zero ← `(Noctium.Expr.uint $(natTerm maximum) 0)
  let isZero ← `(Noctium.Expr.eq $lengthRef $zero)
  pure ({state with
    terms := state.terms.push lengthEffect
    nextLocal
    usedLocalNames := lengthName :: state.usedLocalNames}, isZero)

private def elaborateListHeadOrDefault (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (present record : TSyntax `ident) (depth : Nat)
    (guard span : TSyntax `term) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, environment, type, fields) ← lowerListPath schema state path
  ensureFresh state.env present
  let (state, isZero) ← listLengthIsZero storage keys "noctiumOptionalHeadLength" state
  let presentValue ← `(Noctium.Expr.eq $isZero (Noctium.Expr.bool Bool.false))
  let headGuard ← match guard with
    | `(term| none) => `(some $presentValue)
    | `(term| some $outer) =>
      `(some (Noctium.Backend.Impact.activityGuardWithin $outer $presentValue))
    | _ => throwError "invalid optional List head effect guard"
  let presentName := present.getId.toString
  let updated : EntryEffects := {
    state with
    env := (presentName, .bool, presentValue) :: state.env
    spans := state.spans.push span |>.push span
    guards := state.guards.push guard |>.push headGuard
  }
  let headed ← elaborateListHead schema path record depth updated
  match type with
  | .structure _ =>
    let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
    let nominalUIntFields := fieldTypes.filterMap fun (field, sourceType) =>
      sourceType.nominalUInt.map fun nominalUInt => (field, nominalUInt)
    pure {headed with optionalRecordHeads := {
      presentName
      recordName := record.getId.toString
      environment
      type
      fields
      fieldPaths := (LedgerValueType.listElementFieldPaths environment type).toOption.getD []
      nominalUIntFields
    } :: headed.optionalRecordHeads}
  | _ => pure headed

private def elaborateListPushFront (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (payload : TSyntax `nlledgervalue)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, type, fields) ← lowerListPath schema state path
  let valuesTerm ← match payload with
    | `(nlledgervalue| $item:nlexpr) => do
      let .scalar ty := type
        | throwErrorAt payload "record List pushFront expects fields(...)"
      let contractRef := state.contractRefState.lookup storage.getId.toString
      let nominalUInt := state.nominalUIntLists.lookup storage.getId.toString
      let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings item
        {type := ty, nominalUInt, contractRef}
      `([Noctium.LedgerFieldExpr.mk $(← tyTerm ty) $value])
    | `(nlledgervalue| $items:nlleaves) => do
      if let .scalar _ := type then
        throwErrorAt payload "scalar List pushFront expects one value expression"
      let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
      elaborateLedgerFieldValues state items fields fieldTypes
    | _ => throwErrorAt payload "expected a List element"
  let typeTerm ← listElementTypeTerm path type
  let term ← `(Noctium.Effect.listPushFront
    $(stringTerm storage.getId.toString) $keys $typeTerm $valuesTerm)
  pure {state with terms := state.terms.push term}

private def elaborateListPopFront (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, keys, _, _, _) ← lowerListPath schema state path
  let term ← `(Noctium.Effect.listPopFront $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

private def collectionResetTerm (path : TSyntax `nlpath) (storage : TSyntax `ident)
    (keys : TSyntax `term) (keyCount : Nat) (value : LedgerValueType)
    (mapDefault : _root_.Bool := Bool.false) :
    CommandElabM (TSyntax `term) := do
  let name := stringTerm storage.getId.toString
  match value with
  | .counter => `(Noctium.Effect.counterReset $name $keys)
  | .«list» .. =>
    unless keyCount ≤ 13 do throwErrorAt path "List paths support at most 13 map keys"
    `(Noctium.Effect.listReset $name $keys)
  | .map .. | .set _ | .recordSet .. | .recordMapKey .. | .recordMapComposite .. =>
    `(Noctium.Effect.emptyMapPath $name $keys)
  | .merkleTree depth historic =>
    unless 1 ≤ keyCount && keyCount ≤ 12 do
      throwErrorAt path "nested MerkleTree paths require one to twelve map keys"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    let historyTerm ← if historic then `(Bool.true) else `(Bool.false)
    let emptyHistory ← if historic && mapDefault then `(Bool.true) else `(Bool.false)
    `(Noctium.Effect.merkleTreeResetAt $name $keys $(natTerm depth) $historyTerm $emptyHistory)
  | _ => throwErrorAt path "reset requires a Counter, List, Map, Set or MerkleTree value"

private def zeroLedgerFieldValues (fields : List (String × Ty)) :
    CommandElabM (Array (TSyntax `term)) := do
  fields.toArray.mapM fun (_, ty) => do
    let type ← tyTerm ty
    `(Noctium.LedgerFieldExpr.mk $type (Noctium.GuardedExpression.zeroValue $type))

private def elaborateReset (schema : List (String × StateKind)) (path : TSyntax `nlpath)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  if let some (.tree (.numberedSet _)) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "NumberedSet reset requires a root path"
    let name := stringTerm storage.getId.toString
    let counterTerm ← `(Noctium.Effect.counterReset $name $(← pathKeysTerm [← numberedComponent 0]))
    let members ← `(Noctium.Effect.emptyMapPath $name $(← pathKeysTerm [← numberedComponent 1]))
    return {state with
      terms := (state.terms.push counterTerm).push members
      spans := state.spans.push state.spans.back!
      guards := state.guards.push state.guards.back!}
  if let some depth := (schema.lookup storage.getId.toString).bind StateKind.merkleTreeDepth? then
    unless sourceKeys.isEmpty do
      throwErrorAt path "root MerkleTree reset does not accept a key path"
    unless 2 ≤ depth && depth ≤ 32 do
      throwErrorAt path "MerkleTree depth must be between 2 and 32"
    let term ← `(Noctium.Effect.merkleTreeReset $(stringTerm storage.getId.toString))
    return {state with terms := state.terms.push term}
  if let some (.tree (.composite environment type)) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "cell reset does not accept a key path"
    let fields ← match LedgerValueType.cellRecordFields environment type with
      | .ok fields => pure fields
      | .error message => throwErrorAt path message
    let values ← zeroLedgerFieldValues fields
    let typeTerm ← match type with
      | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
      | _ => throwErrorAt path "reset requires a named ledger record"
    let keys ← pathKeysTerm []
    let term ← `(Noctium.Effect.writeCompositePath
      $(stringTerm storage.getId.toString) $keys $typeTerm [$values,*])
    return {state with terms := state.terms.push term}
  if let some (.cell ty) := schema.lookup storage.getId.toString then
    unless sourceKeys.isEmpty do throwErrorAt path "cell reset does not accept a key path"
    let type ← tyTerm ty
    let value ← `(Noctium.GuardedExpression.zeroValue $type)
    let term ← `(Noctium.Effect.writeCell $(stringTerm storage.getId.toString) $type $value)
    return {state with terms := state.terms.push term}
  let treeSchema ← statePathSchema schema storage
  let (keys, value) ← lowerMapPath state storage treeSchema sourceKeys
  let keys ← pathKeysTerm keys
  let term ← collectionResetTerm path storage keys sourceKeys.length value
  pure {state with terms := state.terms.push term}

private def elaborateMapDefault (schema : List (String × StateKind)) (path : TSyntax `nlpath)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let name := stringTerm storage.getId.toString
  let term ← if let some (.map keyTy valueTy) := schema.lookup storage.getId.toString then do
    let [key] := sourceKeys | throwErrorAt path "insertDefault on a direct Map requires one key"
    let key ← checkedRootMapKey state storage key keyTy
    let type ← tyTerm valueTy
    `(Noctium.Effect.writeMap $name $(← tyTerm keyTy) $type $key
      (Noctium.GuardedExpression.zeroValue $type))
  else do
    let stateSchema ← statePathSchema schema storage
    let (keys, parent) ← lowerMapEntryPath state storage stateSchema sourceKeys
    let .map _ value := parent | throwErrorAt path "insertDefault requires a Map entry"
    match value with
    | .scalar ty => do
      let type ← tyTerm ty
      `(Noctium.Effect.writePath $name $keys $type (Noctium.GuardedExpression.zeroValue $type))
    | .composite environment (.structure id) => do
      let fields ← match LedgerValueType.mapRecordFields environment (.structure id) with
        | .ok fields => pure fields
        | .error message => throwErrorAt path message
      let values ← zeroLedgerFieldValues fields
      `(Noctium.Effect.writeCompositePath $name $keys
        (Noctium.Types.CompositeType.structure $(stringTerm id)) [$values,*])
    | .composite .. => throwErrorAt path "insertDefault requires a named ledger record"
    | value => collectionResetTerm path storage keys sourceKeys.length value Bool.true
  pure {state with terms := state.terms.push term}

private def elaborateRecordMapDefault (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentPath : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let name := stringTerm storage.getId.toString
  let treeSchema ← treeStateSchema schema storage
  let (parentKeys, valueSchema) ← lowerTreePath state.env treeSchema parentPath
  let parentKeys ← pathKeysTerm parentKeys
  let term ← match valueSchema with
    | .recordMapKey keyEnvironment keyType valueTy => do
      let keyFields ← match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
          parentPath.length with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
      let type ← tyTerm valueTy
      let value ← `(Noctium.GuardedExpression.zeroValue $type)
      `(Noctium.Effect.writeRecordMap $name $keyValues $type $value $parentKeys)
    | .recordMapComposite keyEnvironment keyType valueEnvironment valueType => do
      let keyFields ← match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
          parentPath.length with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
      let valueFields ← match LedgerValueType.mapRecordFields valueEnvironment valueType with
        | .ok fields => pure fields
        | .error message => throwErrorAt storage message
      let values ← zeroLedgerFieldValues valueFields
      let .structure valueTypeId := valueType
        | throwErrorAt storage "record Map values require a named structure"
      let type ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
      `(Noctium.Effect.writeRecordMapComposite $name $type $keyValues [$values,*]
        $parentKeys)
    | _ =>
      if parentPath.isEmpty then
        throwErrorAt storage "insertDefault with fields(...) requires a root record-key Map"
      else
        throwErrorAt storage
          "insertDefault with fields(...) requires a nested scalar- or record-valued record-key Map"
  pure {state with terms := state.terms.push term}

/-- Append a typed record write or reject a path outside a named record. -/
private def elaborateCompositePathWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) : CommandElabM EntryEffects := do
  let treeSchema ← treeStateSchema schema storage
  let (path, result) ← lowerTreePath state.env treeSchema keys
  let (.composite environment type) := result
    | throwErrorAt payload "composite write must select a composite record"
  let fields ← match (if path.isEmpty then
      LedgerValueType.cellRecordFields environment type
    else LedgerValueType.mapRecordFields environment type) with
    | .ok fields => pure fields
    | .error message => throwErrorAt payload message
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let valueList ← elaborateLedgerFieldValues state payload fields fieldTypes
  let pathTerm ← pathKeysTerm path
  let typeTerm ← match type with
    | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
    | _ => throwErrorAt payload "composite writes currently require a named structure"
  let term ← `(Noctium.Effect.writeCompositePath
    $(stringTerm storage.getId.toString) $pathTerm $typeTerm $valueList)
  pure {state with terms := state.terms.push term}

private def elaborateMapRemove (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let stateSchema ← statePathSchema schema storage
  let (keys, _) ← lowerMapEntryPath state storage stateSchema sourceKeys
  let term ← `(Noctium.Effect.removePath $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

private def elaborateSetInsert (schema : List (String × StateKind))
    (path : TSyntax `nlpath) (state : EntryEffects) (keeping := _root_.Bool.false) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let stateSchema ← statePathSchema schema storage
  if let .numberedSet ty := stateSchema then
    let [key] := sourceKeys | throwErrorAt path "NumberedSet requires one key"
    let value ← checkedRootMapKey state storage key ty
    let advance ← if keeping then `(Bool.false) else `(Bool.true)
    let term ← `(Noctium.Effect.numberedInsert $(stringTerm storage.getId.toString)
      (Noctium.PathKey.mk $(← tyTerm ty) $value) $advance)
    return {state with terms := state.terms.push term}
  if keeping then
    throwErrorAt path "keepingNumber requires a NumberedSet"
  let (keys, parent) ← lowerMapEntryPath state storage stateSchema sourceKeys
  let .set _ := parent | throwErrorAt path "insert without a value requires a Set"
  let term ← `(Noctium.Effect.setInsert $(stringTerm storage.getId.toString) $keys)
  pure {state with terms := state.terms.push term}

private def recordSetKeyValuesAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × List (String × Ty) × TSyntax `term) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, valueSchema) ← lowerMapPath state storage treeSchema parentKeys
  let .recordSet environment type := valueSchema
    | throwErrorAt storage "typed record key operation requires a record Set"
  let fields ← match LedgerValueType.recordSetKeyFields environment type with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let fieldTypes := (state.recordKeyFieldTypes.lookup storage.getId.toString).getD []
  let values ← elaborateLedgerFieldValues state payload fields fieldTypes
  pure (← pathKeysTerm keys, fields, values)

private def recordSetKeyValues (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (List (String × Ty) × TSyntax `term) := do
  let (_, fields, values) ← recordSetKeyValuesAt schema storage [] payload state
  pure (fields, values)

private def elaborateRecordSetMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (_, values) ← recordSetKeyValues schema storage payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordSet
    $(stringTerm storage.getId.toString) $(stringTerm readName) ([] : List Noctium.PathKey) $values)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

private def elaborateRecordSetMutation (schema : List (String × StateKind))
    (storage : TSyntax `ident) (payload : TSyntax `nlleaves) (inserting : _root_.Bool)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (_, values) ← recordSetKeyValues schema storage payload state
  let term ← if inserting then
    `(Noctium.Effect.setInsertRecord $(stringTerm storage.getId.toString) ([] : List Noctium.PathKey) $values)
  else
    `(Noctium.Effect.removeRecordSet $(stringTerm storage.getId.toString) ([] : List Noctium.PathKey) $values)
  pure {state with terms := state.terms.push term}

private def elaborateNestedRecordSetMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (owner : TSyntax `nlexpr) (payload : TSyntax `nlleaves)
    (destination : TSyntax `ident) (depth : Nat) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (keys, _, values) ← recordSetKeyValuesAt schema storage [owner] payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordSet
    $(stringTerm storage.getId.toString) $(stringTerm readName) $keys $values)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

private def elaborateNestedRecordSetMutation (schema : List (String × StateKind))
    (storage : TSyntax `ident) (owner : TSyntax `nlexpr) (payload : TSyntax `nlleaves)
    (inserting : _root_.Bool) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, values) ← recordSetKeyValuesAt schema storage [owner] payload state
  let term ← if inserting then
    `(Noctium.Effect.setInsertRecord $(stringTerm storage.getId.toString) $keys $values)
  else
    `(Noctium.Effect.removeRecordSet $(stringTerm storage.getId.toString) $keys $values)
  pure {state with terms := state.terms.push term}

private def recordMapFieldsAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × LedgerValueType × List (String × Ty) × TSyntax `term) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, valueSchema) ← lowerTreePath state.env treeSchema parentKeys
  let (environment, type) ← match valueSchema with
    | .recordMapKey environment type _ | .recordMapComposite environment type _ _ =>
      pure (environment, type)
    | _ => throwErrorAt storage "typed record key operation requires a record-key Map"
  let fieldResult := match valueSchema with
    | .recordMapKey .. | .recordMapComposite .. =>
      LedgerValueType.recordMapKeyFieldsAtDepth environment type parentKeys.length
    | _ => LedgerValueType.ledgerRecordFields environment type
  let fields ← match fieldResult with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let values ← elaborateRecordMapKeyFields state storage payload fields
  pure (← pathKeysTerm keys, valueSchema, fields, values)

private def recordMapKeyValuesAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM (TSyntax `term × List (String × Ty) × Ty × TSyntax `term) := do
  let (keys, valueSchema, fields, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let .recordMapKey _ _ valueTy := valueSchema
    | throwErrorAt storage "typed record key operation requires a scalar-valued record-key Map"
  pure (keys, fields, valueTy, values)

private def nestedRecordMapAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) : CommandElabM _root_.Bool := do
  let treeSchema ← treeStateSchema schema storage
  let (_, selected) ← lowerTreePath state.env treeSchema parentKeys
  pure (match selected with
    | .recordMapKey .. | .recordMapComposite .. => _root_.Bool.true
    | _ => _root_.Bool.false)

private def nestedRecordMapCompositeAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) : CommandElabM _root_.Bool := do
  let treeSchema ← treeStateSchema schema storage
  let (_, selected) ← lowerTreePath state.env treeSchema parentKeys
  pure (match selected with
    | .recordMapComposite .. => _root_.Bool.true
    | _ => _root_.Bool.false)

private def elaborateRecordMapMember (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, _, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.memberRecordMap
    $(stringTerm storage.getId.toString) $(stringTerm readName) $values $keys)
  bindReadName {updated with terms := updated.terms.push term}
    destination.getId.toString readName .bool

private def elaborateRecordMapRead (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, valueTy, values) ← recordMapKeyValuesAt schema storage parentKeys payload state
  let (readName, updated) ← freshReadName depth state destination
  let term ← `(Noctium.Effect.readRecordMap
    $(stringTerm storage.getId.toString) $(stringTerm readName) $(← tyTerm valueTy) $values $keys)
  let destinationName := destination.getId.toString
  let updated ← bindReadName {updated with terms := updated.terms.push term}
    destinationName readName valueTy
  pure {updated with
    nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings destinationName
      (state.collectionNominals storage).scalarValue
    contractRefBindings := bindContractRef updated.contractRefBindings destinationName
      (state.contractRefState.lookup storage.getId.toString)}

private def recordMapCompositeFieldsAt (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (state : EntryEffects) :
    CommandElabM (TSyntax `term × Types.CompositeType × List (String × Ty) ×
      Types.CompositeType × List (String × Ty)) := do
  let treeSchema ← treeStateSchema schema storage
  let (keys, selected) ← lowerTreePath state.env treeSchema parentKeys
  let .recordMapComposite keyEnvironment keyType valueEnvironment valueType := selected
    | throwErrorAt storage "typed record Map value operation requires a composite-valued record-key Map"
  let keyFieldResult := LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType
    parentKeys.length
  let keyFields ← match keyFieldResult with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  let valueFields ← match LedgerValueType.mapRecordFields valueEnvironment valueType with
    | .ok fields => pure fields
    | .error message => throwErrorAt storage message
  pure (← pathKeysTerm keys, keyType, keyFields, valueType, valueFields)

private def elaborateRecordMapCompositeRead (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (destination : TSyntax `ident)
    (depth : Nat) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (parentPathTerm, _, keyFields, valueType, valueFields) ←
    recordMapCompositeFieldsAt schema storage parentKeys state
  let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
  let (readName, updated) ← freshReadName depth state destination
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let (updated, destinations) ← bindLedgerRecordFields updated destination depth valueFields fieldTypes
  let .structure valueTypeId := valueType
    | throwErrorAt storage "record Map values require a named structure"
  let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
  let term ← `(Noctium.Effect.readRecordMapComposite
    $(stringTerm storage.getId.toString) $(stringTerm readName) $typeTerm
    $keyValues $destinations $parentPathTerm)
  pure {updated with terms := updated.terms.push term}

private def elaborateRecordMapCompositeWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload valuePayload : TSyntax `nlleaves)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (parentPathTerm, _, keyFields, valueType, valueFields) ←
    recordMapCompositeFieldsAt schema storage parentKeys state
  let keyValues ← elaborateRecordMapKeyFields state storage payload keyFields
  let fieldTypes := (state.recordFieldTypes.lookup storage.getId.toString).getD []
  let valueValues ← elaborateLedgerFieldValues state valuePayload valueFields fieldTypes
  let .structure valueTypeId := valueType
    | throwErrorAt storage "record Map values require a named structure"
  let typeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
  let term ← `(Noctium.Effect.writeRecordMapComposite
    $(stringTerm storage.getId.toString) $typeTerm $keyValues $valueValues $parentPathTerm)
  pure {state with terms := state.terms.push term}

private def elaborateRecordMapWrite (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (value : TSyntax `nlexpr)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let (keys, _, valueTy, values) ← recordMapKeyValuesAt schema storage parentKeys payload state
  let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
    {type := valueTy, nominalUInt := (state.collectionNominals storage).scalarValue,
      contractRef := state.contractRefState.lookup storage.getId.toString}
    state.nominalFieldBindings
  let term ← `(Noctium.Effect.writeRecordMap
    $(stringTerm storage.getId.toString) $values $(← tyTerm valueTy) $value $keys)
  pure {state with terms := state.terms.push term}

private def elaborateRecordMapRemove (schema : List (String × StateKind))
    (storage : TSyntax `ident) (parentKeys : List (TSyntax `nlexpr))
    (payload : TSyntax `nlleaves) (state : EntryEffects) :
    CommandElabM EntryEffects := do
  let (keys, _, _, values) ← recordMapFieldsAt schema storage parentKeys payload state
  let term ← `(Noctium.Effect.removeRecordMap $(stringTerm storage.getId.toString) $values $keys)
  pure {state with terms := state.terms.push term}

private def mapError (schema : List (String × StateKind)) (storage : TSyntax `ident)
    (reason : String) : String :=
  let name := storage.getId.toString
  let maps := schema.filterMap fun
    | (key, .map ..) | (key, .tree _) => some key
    | _ => none
  if (schema.lookup name).isNone then
    s!"Unknown state map '{name}'.{spellingHint name maps}"
  else s!"{reason}, found '{name}'."

private def elaborateNamedPathRead (schema : List (String × StateKind))
    (operation : String) (path : TSyntax `nlpath) (destination : TSyntax `ident)
    (depth : Nat) (guard : TSyntax `term) (state : EntryEffects) : CommandElabM EntryEffects := do
  let (storage, sourceKeys) ← sourcePathParts path
  let keyError := fun (keyTy : Ty) =>
    s!"Map '{storage.getId}' needs one key, found {sourceKeys.length}.\nhelp: Use '{operation} {storage.getId}[key] as {destination.getId}' with a {diagnosticType keyTy} key."
  match operation with
  | "length" => elaborateListLength schema path destination depth state
  | "isEmpty" => do
    unless sourceKeys.length < 16 do
      throwErrorAt path "map or set emptiness path exceeds the native index limit"
    let valueType ← statePathSchema schema storage
    let (keys, selected) ← lowerMapPath state storage valueType sourceKeys
    if let .«list» .. := selected then
      unless sourceKeys.length ≤ 13 do
        throwErrorAt path "List paths support at most 13 map keys"
      ensureFresh state.env destination
      let (updated, isZero) ← listLengthIsZero storage (← pathKeysTerm keys)
        "noctiumListEmptyLength" state
      let empty ← match guard with
        | `(term| none) => pure isZero
        | `(term| some $condition) =>
          `(Noctium.Backend.Impact.activityGuardWithin $condition $isZero)
        | _ => throwError "invalid List emptiness effect guard"
      return {updated with env := (destination.getId.toString, .bool, empty) :: updated.env}
    unless selected.isCollection do
      throwErrorAt path "isEmpty path must select a Map or Set"
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm keys
    let term ← `(Noctium.Effect.mapIsEmpty
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName .bool
  | "size" => do
    unless sourceKeys.length < 16 do
      throwErrorAt path "map or set size path exceeds the native index limit"
    let valueType ← statePathSchema schema storage
    let (keys, selected) ← lowerMapPath state storage valueType sourceKeys
    unless selected.isCollection do
      throwErrorAt path "size path must select a Map or Set"
    let (readName, updated) ← freshReadName depth state destination
    let pathTerm ← pathKeysTerm keys
    let term ← `(Noctium.Effect.mapSize
      $(stringTerm storage.getId.toString) $(stringTerm readName) $pathTerm)
    let updated := {updated with terms := updated.terms.push term}
    bindReadName updated destination.getId.toString readName (.uint (2 ^ 64 - 1))
  | "head" => elaborateListHead schema path destination depth state
  | "isFull" => do
    let (treeState, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let (readName, updated) ← freshReadName depth state destination
    let term ← if nested then
      `(Noctium.Effect.merkleTreeIsFullAt
        $(stringTerm treeState.getId.toString) $keys $(stringTerm readName))
    else
      `(Noctium.Effect.merkleTreeIsFull
        $(stringTerm treeState.getId.toString) $(stringTerm readName))
    bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool
  | "read" =>
    match schema.lookup storage.getId.toString with
    | some (.cell ty) => do
      unless sourceKeys.isEmpty do
        throwErrorAt path s!"Cell '{storage.getId}' holds one value.\nhelp: Read the cell as 'read {storage.getId} as {destination.getId}'."
      let (readName, updated) ← freshReadName depth state destination
      let term ← `(Noctium.Effect.readCell
        $(stringTerm storage.getId.toString) $(stringTerm readName) $(← tyTerm ty))
      let updated := {updated with terms := updated.terms.push term}
      let updated ← bindReadName updated destination.getId.toString readName ty
      let nominalUInt := state.nominalUIntCells.lookup storage.getId.toString
      let nominalField := state.nominalFieldCells.lookup storage.getId.toString
      let contractRef := state.contractRefState.lookup storage.getId.toString
      pure {updated with
        nominalUIntBindings := bindCircuitNominal updated.nominalUIntBindings destination.getId.toString nominalUInt
        nominalFieldBindings := match nominalField with
        | none => updated.nominalFieldBindings
        | some field => (destination.getId.toString, some field) :: updated.nominalFieldBindings
        contractRefBindings := bindContractRef updated.contractRefBindings destination.getId.toString contractRef}
    | some (.map keyTy valueTy) => do
      let [key] := sourceKeys | throwErrorAt path (keyError keyTy)
      let (readName, updated) ← freshReadName depth state destination
      let loweredKey ← checkedRootMapKey state storage key keyTy
      let term ← `(Noctium.Effect.readMap
        $(stringTerm storage.getId.toString) $(stringTerm readName)
        $(← tyTerm keyTy) $(← tyTerm valueTy) $loweredKey)
      let updated := {updated with terms := updated.terms.push term}
      bindMapRead updated storage destination readName valueTy
    | some (.tree treeSchema) =>
      elaborateTreeRead storage destination sourceKeys treeSchema depth state
    | some .opaqueString =>
      throwErrorAt storage "OpaqueString constructor metadata cannot be read by entrypoints"
    | none =>
      let name := storage.getId.toString
      throwErrorAt storage s!"Unknown state '{name}'.{spellingHint name (schema.map Prod.fst)}"
    | _ => throwErrorAt storage "read requires a declared state cell or recursive tree"
  | "member" =>
    match schema.lookup storage.getId.toString with
    | some (.map keyTy valueTy) => do
      let [key] := sourceKeys | throwErrorAt path (keyError keyTy)
      let (readName, updated) ← freshReadName depth state destination
      let loweredKey ← checkedRootMapKey state storage key keyTy
      let term ← `(Noctium.Effect.readMember
        $(stringTerm storage.getId.toString) $(stringTerm readName)
        $(← tyTerm keyTy) $(← tyTerm valueTy) $loweredKey)
      let updated := {updated with terms := updated.terms.push term}
      bindReadName updated destination.getId.toString readName .bool
    | some (.tree treeSchema) => do
      unless sourceKeys.length > 0 do
        throwErrorAt path "tree membership requires at least one key"
      let (keys, _) ← lowerMapEntryPath state storage treeSchema sourceKeys
      let (readName, updated) ← freshReadName depth state destination
      let term ← `(Noctium.Effect.memberPath
        $(stringTerm storage.getId.toString) $(stringTerm readName) $keys)
      let updated := {updated with terms := updated.terms.push term}
      bindReadName updated destination.getId.toString readName .bool
    | _ => throwErrorAt storage (mapError schema storage "membership requires a declared state map")
  | _ => throwErrorAt path "unsupported Noctium state query"

private partial def typedClaimOperation (value : TSyntax `nlexpr) : Option String :=
  match value with
  | `(nlexpr| callCommitment($_:ident, $operation:str, $_, [$_,*], [$_,*])) => some operation.getString
  | `(nlexpr| callCommitment($_:ident, $_:ident, $operation:str, $_, [$_,*], [$_,*])) =>
    some operation.getString
  | `(nlexpr| disclose($inner)) => typedClaimOperation inner
  | _ => none

private partial def typedClaimCall (value : TSyntax `nlexpr) :
    Option (String × TSyntax `nlexpr × Array (TSyntax `nlcallvalue) ×
      Array (TSyntax `nlcallvalue) × TSyntax `nlexpr) :=
  match value with
  | `(nlexpr| callCommitment($operation:str, $opening, [$inputs,*], [$outputs,*])) =>
    some (operation.getString, opening, inputs.getElems, outputs.getElems, value)
  | `(nlexpr| disclose($inner)) => typedClaimCall inner
  | _ => none

private partial def wrapClaimDisclosures (source : TSyntax `nlexpr)
    (value : TSyntax `term) : CommandElabM (TSyntax `term) := do
  match source with
  | `(nlexpr| disclose($inner)) => do
    let value ← wrapClaimDisclosures inner value
    `(Noctium.Expr.disclose $(← spanTerm source) $value)
  | _ => pure value

private def eventKind (name : TSyntax `ident) : CommandElabM (EventKind × TSyntax `term) := do
  match name.getId.toString with
  | "ShieldedSpend" => pure (.shieldedSpend, ← `(Noctium.EventKind.shieldedSpend))
  | "ShieldedReceive" => pure (.shieldedReceive, ← `(Noctium.EventKind.shieldedReceive))
  | "ShieldedMint" => pure (.shieldedMint, ← `(Noctium.EventKind.shieldedMint))
  | "ShieldedBurn" => pure (.shieldedBurn, ← `(Noctium.EventKind.shieldedBurn))
  | "UnshieldedSpend" => pure (.unshieldedSpend, ← `(Noctium.EventKind.unshieldedSpend))
  | "UnshieldedReceive" => pure (.unshieldedReceive, ← `(Noctium.EventKind.unshieldedReceive))
  | "UnshieldedMint" => pure (.unshieldedMint, ← `(Noctium.EventKind.unshieldedMint))
  | "UnshieldedBurn" => pure (.unshieldedBurn, ← `(Noctium.EventKind.unshieldedBurn))
  | "Paused" => pure (.paused, ← `(Noctium.EventKind.paused))
  | "Unpaused" => pure (.unpaused, ← `(Noctium.EventKind.unpaused))
  | "Misc" => pure (.misc, ← `(Noctium.EventKind.misc))
  | _ => throwErrorAt name "unknown standard event"

private def serializeEventField (env : Bindings) (source : TSyntax `nlexpr) :
    EventFieldType → CommandElabM (TSyntax `term)
  | .bytes length => checkedExpression env source (.bytes length)
  | .flag => do
    let value ← checkedExpression env source .bool
    `(Noctium.Wire.ScalarCodec.encode $(← wireCodecTerm .bool) $value)
  | .amount => do
    let ty := Ty.uint (2 ^ 128 - 1)
    let value ← checkedExpression env source ty
    `(Noctium.Wire.ScalarCodec.encode $(← wireCodecTerm ty) $value)

private partial def concatenateEventFields : List (Nat × TSyntax `term) →
    CommandElabM (TSyntax `term)
  | [] => `(Noctium.Expr.bytesLiteral 0 [])
  | [(_, field)] => pure field
  | fields => do
    -- A balanced tree keeps wide fields from being encoded after every small one.
    let middle := (fields.length + 1) / 2
    let leftFields := fields.take middle
    let rightFields := fields.drop middle
    let left ← concatenateEventFields leftFields
    let right ← concatenateEventFields rightFields
    `(Noctium.Expr.concatBytes
      (leftLength := $(quote (leftFields.map Prod.fst).sum))
      (rightLength := $(quote (rightFields.map Prod.fst).sum)) $left $right)

private def elaborateEvent (env : Bindings) (event : TSyntax `ident)
    (fields : Array (TSyntax `nleventfield)) : CommandElabM (TSyntax `term) := do
  let (kind, kindTerm) ← eventKind event
  let mut values : List (String × TSyntax `nlexpr) := []
  for field in fields do
    let `(nleventfield| $name:ident := $value:nlexpr) := field
      | throwErrorAt field "expected a named event field"
    let key := name.getId.toString
    unless (kind.fields.lookup key).isSome do
      throwErrorAt name "unknown field '{key}' for event '{event.getId}'"
    if (values.lookup key).isSome then
      throwErrorAt name "duplicate event field '{key}'"
    values := (key, value) :: values
  let encoded ← kind.fields.mapM fun (name, ty) => do
    let some value := values.lookup name | throwErrorAt event "missing event field '{name}'"
    pure (ty.width, ← serializeEventField env value ty)
  let payload ← concatenateEventFields encoded
  `(Noctium.Effect.emitEvent $kindTerm $payload)

private structure ShieldedCoinTerms where
  nonce : TSyntax `term
  color : TSyntax `term
  amount : TSyntax `term
  nonceTrace : LeafTrace
  colorTrace : LeafTrace
  amountTrace : LeafTrace

/-- Group the same expressions used in the ledger claims into the public
return. Each Bytes32 occupies two FAB chunks, ordered high chunk first. -/
private def shieldedReturn (state : EntryEffects) (label : TSyntax `ident) (span : TSyntax `term)
    (coin : ShieldedCoinTerms) (present : Option (TSyntax `term) := none) :
    CommandElabM EntryEffects := do
  let name := label.getId.toString
  ensureFresh state.env label
  let mut values : Array (TSyntax `term) := #[]
  let mut packed : Array (TSyntax `term) := #[]
  let mut offset := 0
  if let some present := present then
    values := values.push (← `(Noctium.Expr.cast Noctium.Ty.native $present))
    offset := 1
  let mask (value : TSyntax `term) := match present with
    | none => pure value
    | some active => `(Noctium.Expr.select $active $value (Noctium.Expr.native 0))
  for bytes in [coin.nonce, coin.color] do
    let first := stringTerm s!"{name}_{values.size}"
    let second := stringTerm s!"{name}_{values.size + 1}"
    packed := packed.push (← `(Noctium.PackedBytesReturnField.mk $(natTerm offset)
      32 [$first, $second] [1, 31]))
    for i in [0, 1] do
      values := values.push (← mask (← `(Noctium.Expr.bytesField $bytes $(natTerm i))))
    offset := offset + 32
  values := values.push (← mask (← `(Noctium.Expr.cast Noctium.Ty.native $(coin.amount))))
  let mut fields := #[]
  let mut outputs := state.returns
  for value in values do
    let physical := s!"{name}_{fields.size}"
    if state.env.any (·.1 == physical) then
      throwErrorAt label s!"shielded return field '{physical}' collides with an input or read binding"
    let field := stringTerm physical
    fields := fields.push field
    outputs := outputs.push (← `(Noctium.Output.mk $field Noctium.Ty.native $value $span))
  let (environment, type) ← if present.isSome then do
      pure (← `(Noctium.Midnight.ShieldedSendResult.changeEnvironment),
        ← `(Noctium.Midnight.ShieldedSendResult.changeType))
    else do
      pure (← `(Noctium.Midnight.ShieldedCoinInfo.environment), ← `(Noctium.Midnight.ShieldedCoinInfo.type))
  let view ← `({
    name := $(stringTerm name)
    environment := $environment
    type := $type
    fields := [$fields,*]
    packedBytesFields := [$packed,*]
    : Noctium.ReturnView })
  pure {state with returns := outputs, returnViews := state.returnViews.push view}

private def shieldedAddress (state : EntryEffects) (span guard : TSyntax `term) :
    CommandElabM (EntryEffects × TSyntax `term) := do
  let (name, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
  let addressRead ← `(Noctium.Effect.readContractAddress $(stringTerm name))
  let state := {state with
    nextLocal
    usedLocalNames := name :: state.usedLocalNames
    terms := state.terms.push addressRead
    spans := state.spans.push span
    guards := state.guards.push guard}
  pure (state, ← `(@Noctium.Expr.ref (Noctium.Ty.bytes 32) $(stringTerm name)))

private partial def mentionsValue (values : List (TSyntax `term)) (source : Syntax) :
    _root_.Bool :=
  values.any (·.raw == source) || source.getArgs.any (mentionsValue values)

private partial def EntryEffects.isOwnAddress (state : EntryEffects)
    (address : TSyntax `nlexpr) : _root_.Bool :=
  match address with
  | `(nlexpr| disclose($inner)) | `(nlexpr| copyValue($inner)) => state.isOwnAddress inner
  | `(nlexpr| $name:ident) =>
    (state.env.find? (·.1 == name.getId.toString)).any fun (_, _, value) =>
      state.ownAddresses.any (·.raw == value.raw)
  | _ => _root_.Bool.false

private def coinMaximum : Nat := 2 ^ 128 - 1

private def coinFieldNames : List String := ["nonce", "color", "value"]

private def coinField (coin field : String) : TSyntax `ident :=
  mkIdent (Name.mkSimple s!"{coin}_{field}")

private def coinPayload (coin : String) : CommandElabM (TSyntax `nlleaves) := do
  let nonce := coinField coin "nonce"
  let color := coinField coin "color"
  let value := coinField coin "value"
  `(nlleaves| fields($nonce:ident, $color:ident, $value:ident))

private def ShieldedCoinTerms.bindings (coin : ShieldedCoinTerms) (name : String) : Bindings := [
  (s!"{name}_nonce", .bytes 32, coin.nonce),
  (s!"{name}_color", .bytes 32, coin.color),
  (s!"{name}_value", .uint coinMaximum, coin.amount)]

private def EntryEffects.addCoin (state : EntryEffects) (name : TSyntax `ident)
    (binding : CoinBinding) (mustUse : _root_.Bool) : CommandElabM EntryEffects := do
  let key := name.getId.toString
  ensureFresh state.env name
  if (state.coins.lookup key).isSome then throwErrorAt name "duplicate coin '{key}'"
  pure {state with
    coins := (key, {binding with created := mustUse}) :: state.coins
    unusedCoins := if mustUse then name :: state.unusedCoins else state.unusedCoins}

private def EntryEffects.bindCoin (state : EntryEffects) (name : TSyntax `ident)
    (coin : ShieldedCoinTerms) (binding : CoinBinding) (mustUse : _root_.Bool) :
    CommandElabM EntryEffects := do
  for field in coinFieldNames do
    ensureFresh state.env ⟨(coinField name.getId.toString field).raw.setInfo name.raw.getHeadInfo⟩
  let state ← state.addCoin name binding mustUse
  let key := name.getId.toString
  pure {state with
    env := coin.bindings key ++ state.env
    traces := [(s!"{key}_nonce", coin.nonceTrace), (s!"{key}_color", coin.colorTrace),
      (s!"{key}_value", coin.amountTrace)] ++ state.traces}

private def EntryEffects.dropUnused (state : EntryEffects) (name : String) : EntryEffects :=
  {state with unusedCoins := state.unusedCoins.filter (·.getId.toString != name)}

private def EntryEffects.takeCoin (state : EntryEffects) (name : TSyntax `ident)
    (condition : Option (TSyntax `nlexpr) := none) :
    CommandElabM (EntryEffects × ShieldedCoinTerms) := do
  let key := name.getId.toString
  let some binding := state.coins.lookup key
    | throwErrorAt name "'{key}' is not a Coin. A Coin comes from receiveCoin, sendCoin, mergeCoins, mintCoin or a declared Coin state"
  unless binding.owned do
    throwErrorAt name "'{key}' was paid out. The contract does not hold it"
  if binding.discarded then throwErrorAt name "coin '{key}' was discarded"
  let conditionName := condition.bind fun value => match value with
    | `(nlexpr| $id:ident) => some id.getId.toString
    | _ => none
  if let some present := binding.condition then
    unless state.presentCoins.contains present || conditionName == some present do
      throwErrorAt name "the contract may not hold coin '{key}'. Use it inside `if {present} then`, or in a `when {present}` form"
  let values ← coinFieldNames.mapM fun field => do
    let some (_, _, value) := state.env.find? (·.1 == s!"{key}_{field}")
      | throwErrorAt name "coin '{key}' is not in scope"
    pure value
  let [nonce, color, amount] := values | throwErrorAt name "invalid coin '{key}'"
  let trace := fun field => (state.addressTraces.lookup s!"{key}_{field}").getD .raw
  let everyPath := condition.isNone || (conditionName.isSome && conditionName == binding.condition)
  pure (if everyPath then state.dropUnused key else state,
    {nonce, color, amount, nonceTrace := trace "nonce", colorTrace := trace "color",
      amountTrace := trace "value"})

private def EntryEffects.takeSpendable (state : EntryEffects) (name : TSyntax `ident) :
    CommandElabM (EntryEffects × ShieldedCoinTerms) := do
  if (state.coins.lookup name.getId.toString).any (·.beforeCheckpoint) then
    throwErrorAt name "coin '{name.getId}' is from before the checkpoint. A call can spend a coin that it received, minted or got as change only in the same part. Send or merge it before the checkpoint, or in a later call"
  state.takeCoin name

private def EntryEffects.passCheckpoint (state : EntryEffects) (source : Syntax) :
    CommandElabM EntryEffects := do
  if let some name := state.unusedCoins.getLast? then
    throwErrorAt source "coin '{name.getId}' has no record at this checkpoint. If the rest of the call fails, the contract keeps the coin and loses its record. Store it before the checkpoint, and read it back after the checkpoint if you need it there. You can also send, merge or discard it before the checkpoint"
  pure {state with coins := state.coins.map fun (name, coin) =>
    (name, {coin with beforeCheckpoint := coin.beforeCheckpoint || coin.created})}

private def unusedCoinError (names : List (TSyntax `ident)) : CommandElabM Unit := do
  if let some name := names.getLast? then
    throwErrorAt name "coin '{name.getId}' is not used on every path. Store, send, merge or return it on each one, or write `discard {name.getId}`"

private def EntryEffects.pushEffect (state : EntryEffects) (span guard term : TSyntax `term) :
    EntryEffects :=
  {state with
    terms := state.terms.push term
    spans := state.spans.push span
    guards := state.guards.push guard}

private def guardWithin (guard condition : TSyntax `term) : CommandElabM (TSyntax `term) :=
  match guard with
  | `(term| none) => `(some $condition)
  | `(term| some $outer) =>
    `(some (Noctium.Backend.Impact.activityGuardWithin $outer $condition))
  | _ => throwError "invalid coin operation guard"

private def bytes32Equal (left right : TSyntax `term) : CommandElabM (TSyntax `term) :=
  `(Noctium.Expr.select
    (Noctium.Expr.eq (Noctium.Expr.bytesField $left 0) (Noctium.Expr.bytesField $right 0))
    (Noctium.Expr.eq (Noctium.Expr.bytesField $left 1) (Noctium.Expr.bytesField $right 1))
    (Noctium.Expr.bool _root_.Bool.false))

private def claimOwnCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  pure (state.pushEffect span guard (← `(Noctium.Effect.claimShielded
    Noctium.ShieldedClaimKind.receive (Noctium.Wire.shieldedActionDigest
      Noctium.ShieldedAction.receive $(coin.nonce) $(coin.color) $(coin.amount) $self))))

private def payOwnCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  let paid ← `(Noctium.Effect.shielded
    (Noctium.ShieldedAction.output (Noctium.Expr.bool _root_.Bool.true))
    $(coin.nonce) $(coin.color) $(coin.amount) $self)
  claimOwnCoin (state.pushEffect span guard paid) span guard self coin

private inductive CoinRecipient where
  | own
  | user (key : TSyntax `term)
  | unknown (isContract address : TSyntax `term)

private def CoinRecipient.isOwn : CoinRecipient → _root_.Bool
  | .own => _root_.Bool.true
  | .user _ | .unknown .. => _root_.Bool.false

private def EntryEffects.settlesOwn (state : EntryEffects) (coin : String) : _root_.Bool :=
  let names := state.usedLocalNames
  names.contains s!"{coin}_isOwn" || (names.zip (names.drop 1)).contains ("discard", coin)

private def payCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (recipient : CoinRecipient) (name : TSyntax `ident) (coin : ShieldedCoinTerms) :
    CommandElabM EntryEffects := do
  let pay := fun (state : EntryEffects) (tag address : TSyntax `term) => do
    pure (state.pushEffect span guard (← `(Noctium.Effect.shielded
      (Noctium.ShieldedAction.output $tag)
      $(coin.nonce) $(coin.color) $(coin.amount) $address)))
  match recipient with
  | .own =>
    let state ← payOwnCoin state span guard self coin
    state.bindCoin name coin {owned := _root_.Bool.true} _root_.Bool.true
  | .user key =>
    let state ← pay state (← `(Noctium.Expr.bool _root_.Bool.false)) key
    state.bindCoin name coin {} _root_.Bool.false
  | .unknown isContract address =>
    let isOwn ← `(Noctium.Expr.select $isContract $(← bytes32Equal address self)
      (Noctium.Expr.bool _root_.Bool.false))
    if state.settlesOwn name.getId.toString then
      let isOwnName := s!"{name.getId}_isOwn"
      let state ← pay state isContract address
      let state ← claimOwnCoin state span (← guardWithin guard isOwn) self coin
      let state ← state.bindCoin name coin
        {owned := _root_.Bool.true, ownWhen := some isOwnName} _root_.Bool.true
      ensureFresh state.env (mkIdentFrom name (Name.mkSimple isOwnName))
      pure {state with env := (isOwnName, .bool, isOwn) :: state.env}
    else
      let refused ← `(Noctium.Effect.require
        (Noctium.Expr.eq $isOwn (Noctium.Expr.bool _root_.Bool.false)))
      let state ← pay (state.pushEffect span guard refused) isContract address
      state.bindCoin name coin {} _root_.Bool.false

private def coinRecipient (state : EntryEffects) (recipient : TSyntax `nlcoinrecipient) :
    CommandElabM CoinRecipient := do
  match recipient with
  | `(nlcoinrecipient| contractOrUser($tag:nlexpr, $address:nlexpr)) =>
    if let some role ← nominalBytes32Of state address "contractOrUser" then
      unless role == .contractAddress && boolLiteralValue? tag == some _root_.Bool.true do
        throwErrorAt address "this value already has an address type. Give it as the recipient"
      if state.isOwnAddress address then return .own
    let value ← checkedExpression state.env address (.bytes 32)
    match tag with
    | `(nlexpr| false) => pure (.user value)
    | _ => pure (.unknown (← checkedExpression state.env tag .bool) value)
  | `(nlcoinrecipient| $address:nlexpr) =>
    let role ← nominalBytes32Of state address "a coin recipient"
    let value ← checkedExpression state.env address (.bytes 32)
    if state.isOwnAddress address then return .own
    match role with
      | some .contractAddress =>
        pure (.unknown (← `(Noctium.Expr.bool _root_.Bool.true)) value)
      | some .zswapCoinPublicKey => pure (.user value)
      | some .userAddress =>
        throwErrorAt address "a UserAddress cannot hold a shielded coin. Use the user's ZswapCoinPublicKey"
      | none =>
        throwErrorAt address "a coin recipient must be a ContractAddress or a ZswapCoinPublicKey. For raw bytes use contractOrUser(isContract, bytes)"
  | _ => throwErrorAt recipient "expected a coin recipient"

private partial def offeredCoinFields (state : EntryEffects) (offered : TSyntax `nlexpr)
    (wrap : TSyntax `nlexpr → CommandElabM (TSyntax `nlexpr)) :
    CommandElabM (Bindings × List (TSyntax `nlexpr)) := do
  match offered with
  | `(nlexpr| disclose($inner)) =>
    offeredCoinFields state inner fun value => do wrap (← `(nlexpr| disclose($value)))
  | `(nlexpr| $name:ident) =>
    let key := name.getId.toString
    unless state.offeredCoins.contains key do
      throwErrorAt name "receiveCoin takes an OfferedCoin input or fields(nonce, color, value)"
    let names := coinFieldNames.map fun field => s!"{key}_{field}"
    let bindings ← addReferences [] (names.zip [.bytes 32, .bytes 32, .uint coinMaximum])
    let values ← names.mapM fun field => do
      let field := mkIdent (Name.mkSimple field)
      wrap (← `(nlexpr| $field:ident))
    pure (bindings, values)
  | _ => throwErrorAt offered "receiveCoin takes an OfferedCoin input or fields(nonce, color, value)"

private def plainCoinTerms (env : Bindings) (traces : List (String × LeafTrace)) (values : List (TSyntax `nlexpr)) (source : Syntax) :
    CommandElabM ShieldedCoinTerms := do
  let [nonce, color, value] := values
    | throwErrorAt source "a coin record has three fields: nonce, color and value"
  let trace := fun value => return (← leafTrace (namedTraces env traces) value).1
  pure {
    nonce := ← checkedExpression env nonce (.bytes 32)
    color := ← checkedExpression env color (.bytes 32)
    amount := ← checkedExpression env value (.uint coinMaximum)
    nonceTrace := ← trace nonce
    colorTrace := ← trace color
    amountTrace := ← trace value}

private def leafExpressions (payload : TSyntax `nlleaves) :
    CommandElabM (List (TSyntax `nlexpr)) := do
  let `(nlleaves| fields($values:nlexpr,*)) := payload
    | throwErrorAt payload "expected fields(...)"
  pure values.getElems.toList

private def elaborateReceiveCoin (state : EntryEffects) (span guard : TSyntax `term)
    (offered : TSyntax `nlledgervalue) (accepted : TSyntax `nlexpr) (result : TSyntax `ident) :
    CommandElabM EntryEffects := do
  let (bindings, values) ← match offered with
    | `(nlledgervalue| $value:nlexpr) => offeredCoinFields state value pure
    | `(nlledgervalue| $payload:nlleaves) => pure ([], ← leafExpressions payload)
    | _ => throwErrorAt offered "expected an offered coin"
  let coin ← plainCoinTerms (bindings ++ state.env) state.addressTraces values offered
  let state := {state with callerValues := bindings.map (·.2.2) ++ state.callerValues}
  let anyColor ← match accepted with
    | `(nlexpr| $name:ident) => do
      if name.getId == `anyColor && state.env.any (·.1 == "anyColor") then
        throwErrorAt name "'anyColor' is also the name of a value. Rename the value"
      pure (name.getId == `anyColor)
    | _ => pure _root_.Bool.false
  let mut state := state
  unless anyColor do
    let expected ← checkedExpression state.env accepted (.bytes 32)
    if mentionsValue state.callerValues expected then
      throwErrorAt accepted "the caller chooses this color, so every color passes. Name a constant, a color from the state or a token of this contract, or write anyColor"
    state := state.pushEffect span guard
      (← `(Noctium.Effect.require $(← bytes32Equal coin.color expected)))
  let (withAddress, self) ← shieldedAddress state span guard
  state := withAddress.pushEffect span guard (← `(Noctium.Effect.shielded
    Noctium.ShieldedAction.receive $(coin.nonce) $(coin.color) $(coin.amount) $self))
  state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true

private def spendCoin (state : EntryEffects) (span guard self : TSyntax `term)
    (coin : ShieldedCoinTerms) : CommandElabM EntryEffects := do
  pure (state.pushEffect span guard (← `(Noctium.Effect.shielded Noctium.ShieldedAction.input
    $(coin.nonce) $(coin.color) $(coin.amount) $self)))

private def elaborateSendCoin (state : EntryEffects) (span guard : TSyntax `term)
    (name : TSyntax `ident) (recipient : TSyntax `nlcoinrecipient) (amount : TSyntax `nlexpr)
    (sent change : TSyntax `ident) : CommandElabM EntryEffects := do
  let whole := match amount with
    | `(nlexpr| $field:ident) => field.getId.toString == s!"{name.getId}_value"
    | _ => _root_.Bool.false
  let (amountTrace, _) ← leafTrace (namedTraces state.env state.addressTraces) amount
  let amount ← checkedExpression state.env amount (.uint coinMaximum)
  let recipient ← coinRecipient state recipient
  let (state, coin) ← state.takeSpendable name
  let (state, self) ← shieldedAddress state span guard
  let state ← spendCoin state span guard self coin
  let sentCoin : ShieldedCoinTerms :=
    ⟨← `(Noctium.Wire.shieldedOutputNonce $(coin.nonce)), coin.color, amount, .raw,
      coin.colorTrace, amountTrace⟩
  let state ← payCoin state span guard self recipient sent sentCoin
  let rest ← `(Noctium.Expr.usub $(coin.amount) $amount)
  let changeCoin : ShieldedCoinTerms :=
    ⟨← `(Noctium.Wire.shieldedChangeNonce $(coin.nonce)), coin.color, rest, .raw,
      coin.colorTrace, .raw⟩
  let (state, present) ← if whole then
    pure (state, ← `(Noctium.Expr.bool _root_.Bool.false))
  else do
    let present ← `(Noctium.Expr.eq
      (Noctium.Expr.eq $rest (Noctium.Expr.uint $(natTerm coinMaximum) 0))
      (Noctium.Expr.bool _root_.Bool.false))
    pure (← payOwnCoin state span (← guardWithin guard present) self changeCoin, present)
  let presentName := s!"{change.getId}_isSome"
  let state ← state.bindCoin change changeCoin
    {owned := _root_.Bool.true, present := some presentName} _root_.Bool.true
  ensureFresh state.env (mkIdentFrom change (Name.mkSimple presentName))
  pure {state with env := (presentName, .bool, present) :: state.env}

private def elaborateMergeCoins (state : EntryEffects) (span guard : TSyntax `term)
    (first second result : TSyntax `ident) : CommandElabM EntryEffects := do
  if first.getId == second.getId then
    throwErrorAt second "a coin cannot be merged with itself"
  let (state, a) ← state.takeSpendable first
  let (state, b) ← state.takeSpendable second
  let state := state.pushEffect span guard
    (← `(Noctium.Effect.require $(← bytes32Equal a.color b.color)))
  let (state, self) ← shieldedAddress state span guard
  let state ← spendCoin state span guard self a
  let state ← spendCoin state span guard self b
  let merged : ShieldedCoinTerms := ⟨← `(Noctium.Wire.shieldedOutputNonce $(a.nonce)), a.color,
    ← `(Noctium.Wire.shieldedMergedAmount $(a.amount) $(b.amount)), .raw,
    a.colorTrace.join b.colorTrace, .raw⟩
  let state ← payOwnCoin state span guard self merged
  state.bindCoin result merged {owned := _root_.Bool.true} _root_.Bool.true

private def elaborateMintCoin (state : EntryEffects) (span guard : TSyntax `term)
    (domain amount nonce : TSyntax `nlexpr) (recipient : Option (TSyntax `nlcoinrecipient))
    (result : TSyntax `ident) : CommandElabM EntryEffects := do
  let domainValue ← checkedExpression state.env domain (.bytes 32)
  let amountSource := amount
  let amount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
  let names := namedTraces state.env state.addressTraces
  let (nonceTrace, _) ← leafTrace names nonce
  let (amountTrace, _) ← leafTrace names amountSource
  let nonce ← checkedExpression state.env nonce (.bytes 32)
  let recipient ← recipient.mapM fun source => do
    let recipient ← coinRecipient state source
    if recipient.isOwn then
      throwErrorAt source "this is the contract's own address. Use mintCoin, which gives a Coin"
    pure recipient
  let (state, self) ← shieldedAddress state span guard
  let state := state.pushEffect span guard
    (← `(Noctium.Effect.mintShielded $domainValue $amount))
  let selfName := mkIdent (Name.mkSimple (state.usedLocalNames.headD "self"))
  let color ← checkedExpression ((selfName.getId.toString, .bytes 32, self) :: state.env)
    (← `(nlexpr| tokenType($domain, $selfName:ident))) (.bytes 32)
  let coin : ShieldedCoinTerms := ⟨nonce, color,
    ← `(Noctium.Expr.cast (Noctium.Ty.uint $(natTerm coinMaximum)) $amount), nonceTrace, .raw,
    amountTrace⟩
  match recipient with
  | none =>
    let state ← payOwnCoin state span guard self coin
    state.bindCoin result coin {owned := _root_.Bool.true} _root_.Bool.true
  | some recipient => payCoin state span guard self recipient result coin

private def elaborateEffect (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let optionalHead? : Option (TSyntax `nlpath × TSyntax `ident × TSyntax `ident) :=
    match effect with
    | `(nleffect| headOrDefault $path:nlpath as ($present:ident, $record:ident)) =>
      some (path, present, record)
    | `(nleffect| when $_:nlexpr headOrDefault $path:nlpath as ($present:ident, $record:ident)) =>
      some (path, present, record)
    | _ => none
  if let some (path, present, record) := optionalHead? then
    let guard ← effectGuardTerm state parent effect
    let span ← spanTerm effect
    return ← elaborateListHeadOrDefault schema path present record depth guard span state
  let guard ← effectGuardTerm state parent effect
  let span ← spanTerm effect
  let mut state := {state with
    spans := state.spans.push span
    guards := state.guards.push guard}
  match effect with
  | `(nleffect| $update:nlupdate)
  | `(nleffect| when $_:nlexpr $update:nlupdate) =>
    match update with
    | `(nlupdate| claimContractCall($address:nlexpr, $payload:nlexpr)) => do
      unless state.sites.isEmpty do throwErrorAt update "cannot mix raw claims and typed calls"
      state := {state with rawClaim := _root_.Bool.true}
      let targetInterface ← checkedContractRef state.contractRefBindings address
      let (operation, commitment) ← match targetInterface with
        | some interfaceName => do
          let some (operation, opening, inputs, outputs, call) := typedClaimCall payload
            | throwErrorAt payload "typed contract references require callCommitment(\"operation\", opening, [arguments], [results])"
          let methods ← interfaceMethods interfaceName
          let some method := methods.find? (·.operation == operation)
            | throwErrorAt call s!"contract interface '{interfaceName}' has no entry '{operation}'"
          if method.argumentViews.isEmpty && method.resultViews.isEmpty && method.resultFields.length ≤ 1 then
            throwErrorAt payload "use call target.method(arguments) for a typed scalar call"
          if method.argumentViews.isEmpty && method.singleGroup?.isSome then
            throwErrorAt payload s!"bind the grouped result with 'let receipt := call target.{operation}(arguments)'"
          let (_, commitment) ← commitmentHashWith state.env
            (fun value ty contractRef nominalUInt =>
              checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
                value {type := ty, contractRef, nominalUInt})
            method opening inputs outputs call
          pure (operation, ← wrapClaimDisclosures payload commitment)
        | none => do
          if (typedClaimCall payload).isSome then
            throwErrorAt payload "interface callCommitment requires a typed contract reference"
          let some operation := typedClaimOperation payload
            | throwErrorAt payload "two-argument claimContractCall requires callCommitment, optionally wrapped in disclose"
          pure (operation, ← checkedExpression state.env payload .native)
      let address ← checkedExpression state.env address (.bytes 32)
      let digest ← natListTerm (EntryPointHash.hash operation)
      let term ← `(Noctium.Effect.claimContractCall $address (Noctium.Expr.bytes32Literal $digest) $commitment)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimContractCall($address:nlexpr, $entryPointHash:nlexpr, $commitment:nlexpr)) => do
      unless state.sites.isEmpty do throwErrorAt update "cannot mix raw claims and typed calls"
      state := {state with rawClaim := _root_.Bool.true}
      if (← checkedContractRef state.contractRefBindings address).isSome then
        throwErrorAt address "typed contract references require the interface-based claimContractCall form"
      if (typedClaimCall commitment).isSome then
        throwErrorAt commitment "interface callCommitment requires a typed contract reference"
      let address ← checkedExpression state.env address (.bytes 32)
      let entryPointHash ← checkedExpression state.env entryPointHash (.bytes 32)
      let commitment ← checkedExpression state.env commitment .native
      let term ← `(Noctium.Effect.claimContractCall $address $entryPointHash $commitment)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimShielded($kind:ident, $digest:nlexpr)) => do
      let kind ← match kind.getId.toString with
        | "nullifier" => `(Noctium.ShieldedClaimKind.nullifier)
        | "receive" => `(Noctium.ShieldedClaimKind.receive)
        | "spend" => `(Noctium.ShieldedClaimKind.spend)
        | _ => throwErrorAt kind "expected shielded claim kind nullifier, receive, or spend"
      let digest ← checkedExpression state.env digest (.bytes 32)
      let term ← `(Noctium.Effect.claimShielded $kind $digest)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| mintShielded($domain:nlexpr, $amount:nlexpr)) => do
      let domain ← checkedExpression state.env domain (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
      let term ← `(Noctium.Effect.mintShielded $domain $amount)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| mintUnshielded($domain:nlexpr, $amount:nlexpr)) => do
      let domain ← checkedExpression state.env domain (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint (2 ^ 64 - 1))
      let term ← `(Noctium.Effect.mintUnshielded $domain $amount)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| receiveUnshielded($color:nlexpr, $amount:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let term ← `(Noctium.Effect.incUnshieldedInputs $color $amount
        (Noctium.Expr.bool Bool.true))
      state := {state with terms := state.terms.push term}
    | `(nlupdate| incUnshieldedInputs($color:nlexpr, $amount:nlexpr, $isUnshielded:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let term ← `(Noctium.Effect.incUnshieldedInputs $color $amount $isUnshielded)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| incUnshieldedOutputs($color:nlexpr, $amount:nlexpr, $isUnshielded:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let term ← `(Noctium.Effect.incUnshieldedOutputs $color $amount $isUnshielded)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimUnshieldedCoinSpendTo($color:nlexpr, $amount:nlexpr,
        $isUnshielded:nlexpr, $address:nlexpr)) => do
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let (isContract, recipient) ← match address with
        | `(nlexpr| publicAddressContract($value)) => do
          requireNominalBytes32Argument state value .contractAddress "contract"
          let recipient ← checkedExpression state.env value (.bytes 32)
          pure (← `(Noctium.Expr.bool Bool.true), recipient)
        | `(nlexpr| publicAddressUser($value)) => do
          requireNominalBytes32Argument state value .userAddress "user"
          let recipient ← checkedExpression state.env value (.bytes 32)
          pure (← `(Noctium.Expr.bool Bool.false), recipient)
        | _ => throwErrorAt address
          "claimUnshieldedCoinSpendTo requires publicAddressContract(...) or publicAddressUser(...)"
      let term ← `(Noctium.Effect.claimUnshieldedCoinSpend
        $color $amount $isUnshielded $isContract $recipient)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| claimUnshieldedCoinSpend($color:nlexpr, $amount:nlexpr,
        $isUnshielded:nlexpr, $isContract:nlexpr, $recipient:nlexpr)) => do
      checkUnshieldedRecipientTag state isContract recipient
      let color ← checkedExpression state.env color (.bytes 32)
      let amount ← checkedExpression state.env amount (.uint balanceMaximum)
      let isUnshielded ← checkedExpression state.env isUnshielded .bool
      let isContract ← checkedExpression state.env isContract .bool
      let recipient ← checkedExpression state.env recipient (.bytes 32)
      let term ← `(Noctium.Effect.claimUnshieldedCoinSpend
        $color $amount $isUnshielded $isContract $recipient)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| requireContractCaller($address:nlexpr)) => do
      let address ← checkedExpression state.env address (.bytes 32)
      let term ← `(Noctium.Effect.requireContractCaller $address)
      state := {state with terms := state.terms.push term}
    | `(nlupdate| checkpoint) => do
      state ← state.passCheckpoint update
      state := {state with terms := state.terms.push (← `(Noctium.Effect.checkpoint))}
    | `(nlupdate| emitEvent($event:ident)) => do
      let term ← elaborateEvent state.env event #[]
      state := {state with terms := state.terms.push term}
    | `(nlupdate| emitEvent($event:ident, $fields:nleventfield,*)) => do
      let term ← elaborateEvent state.env event fields.getElems
      state := {state with terms := state.terms.push term}
    | _ => throwErrorAt update "unsupported Noctium update"
  | `(nleffect| assert $value:nlexpr, $_:str) =>
    let condition ← checkedCircuitSourceExpression state.env state.nominalUIntBindings value
      {type := .bool}
    let term ← `(Noctium.Effect.require $condition)
    state := {state with terms := state.terms.push term}
  | `(nleffect| when $_:nlexpr assert $value:nlexpr, $_:str) =>
    let condition ← checkedCircuitSourceExpression state.env state.nominalUIntBindings value
      {type := .bool}
    let term ← `(Noctium.Effect.require $condition)
    state := {state with terms := state.terms.push term}
  | `(nleffect| readCaller as ($presentName:ident, $isContractName:ident, $contractName:ident, $userName:ident))
  | `(nleffect| when $_:nlexpr readCaller as ($presentName:ident, $isContractName:ident, $contractName:ident, $userName:ident)) => do
    let mut names := []
    for (destination, ty) in [(presentName, Ty.bool), (isContractName, .bool),
        (contractName, .bytes 32), (userName, .bytes 32)] do
      let (name, updated) ← freshReadName depth state destination
      state ← bindReadName updated destination.getId.toString name ty
      names := names ++ [stringTerm name]
    let term ← `(Noctium.Effect.readCaller {
      present := $(names[0]!), isContract := $(names[1]!),
      contractAddress := $(names[2]!), userAddress := $(names[3]!)})
    state := {state with terms := state.terms.push term}
    state := addNominalBytes32Binding state contractName.getId.toString .contractAddress
    state := addNominalBytes32Binding state userName.getId.toString .userAddress
    let caller := state.env.filterMap fun (name, _, value) =>
      if name == contractName.getId.toString || name == userName.getId.toString then some value
      else none
    state := {state with callerValues := caller ++ state.callerValues}
  | `(nleffect| tokenBalance($color:nlexpr, $tag:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalance($color:nlexpr, $tag:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag none
  | `(nleffect| tokenBalanceLt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalanceLt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag (some (Bool.true, limit))
  | `(nleffect| tokenBalanceGt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident)
  | `(nleffect| when $_:nlexpr tokenBalanceGt($color:nlexpr, $tag:nlexpr, $limit:nlexpr) as $destination:ident) =>
    state ← elaborateTokenBalanceRead state depth destination color tag (some (Bool.false, limit))
  | `(nleffect| counterLessThan $path:nlpath against $threshold:nlexpr as $destination:ident)
  | `(nleffect| when $_:nlexpr counterLessThan $path:nlpath against $threshold:nlexpr as $destination:ident) =>
    state ← elaborateCounterLessThan schema path threshold destination depth state
  | `(nleffect| read $path:nlrecordmapkeypath as $destination:ident)
  | `(nleffect| when $_:nlexpr read $path:nlrecordmapkeypath as $destination:ident) => do
    let (storage, parents, payload) ← recordMapPathParts path
    if ← nestedRecordMapCompositeAt schema storage parents state then
      state := ← elaborateRecordMapCompositeRead schema storage parents payload destination depth state
    else
      state := ← elaborateRecordMapRead schema storage parents payload destination depth state
  | `(nleffect| member $path:nlrecordmapkeypath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlrecordmapkeypath as $destination:ident) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapMember schema storage parents payload destination depth state
  | `(nleffect| insert $path:nlrecordmapkeypath := $values:nlleaves)
  | `(nleffect| when $_:nlexpr insert $path:nlrecordmapkeypath := $values:nlleaves) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapCompositeWrite schema storage parents payload values state
  | `(nleffect| insert $path:nlrecordmapkeypath := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $path:nlrecordmapkeypath := $value:nlexpr) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapWrite schema storage parents payload value state
  | `(nleffect| remove $path:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr remove $path:nlrecordmapkeypath) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapRemove schema storage parents payload state
  | `(nleffect| insertDefault $path:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr insertDefault $path:nlrecordmapkeypath) => do
    let (storage, parents, payload) ← recordMapPathParts path
    state := ← elaborateRecordMapDefault schema storage parents payload state
  | `(nleffect| read $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr read $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident) =>
    if ← nestedRecordMapCompositeAt schema storage [owner] state then
      state := ← elaborateRecordMapCompositeRead schema storage [owner]
        payload destination depth state
    else
      state := ← elaborateRecordMapRead schema storage [owner] payload destination depth state
  | `(nleffect| read $storage:ident [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr read $storage:ident [ $payload:nlleaves ] as $destination:ident) =>
    match (← statePathSchema schema storage) with
    | .recordMapComposite .. =>
      state := ← elaborateRecordMapCompositeRead schema storage []
        payload destination depth state
    | _ => state := ← elaborateRecordMapRead schema storage [] payload destination depth state
  | `(nleffect| read $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr read $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema "read" path destination depth guard state
  | `(nleffect| readSelf as $destination:ident)
  | `(nleffect| when $_:nlexpr readSelf as $destination:ident) => do
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.readContractAddress $(stringTerm readName))
    let updated ← bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName (.bytes 32)
    let address := updated.env.filterMap fun (name, _, value) =>
      if name == destination.getId.toString then some value else none
    state := addNominalBytes32Binding
      {updated with ownAddresses := address ++ updated.ownAddresses}
      destination.getId.toString .contractAddress
  | `(nleffect| mintUnshieldedTo($domain, $amount, $isContract, $recipient) as $destination:ident)
  | `(nleffect| when $_:nlexpr mintUnshieldedTo($domain, $amount, $isContract, $recipient) as $destination:ident) =>
    state := ← elaborateUnshieldedMintTo state domain amount isContract recipient destination guard span
  | `(nleffect| member $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr member $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] as $destination:ident) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      state ← elaborateRecordMapMember schema storage [owner] payload destination depth state
    else
      state ← elaborateNestedRecordSetMember schema storage owner payload destination depth state
  | `(nleffect| member $storage:ident [ $payload:nlleaves ] as $destination:ident)
  | `(nleffect| when $_:nlexpr member $storage:ident [ $payload:nlleaves ] as $destination:ident) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. =>
      state := ← elaborateRecordMapMember schema storage [] payload destination depth state
    | _ => state := ← elaborateRecordSetMember schema storage payload destination depth state
  | `(nleffect| member $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema "member" path destination depth guard state
  | `(nleffect| blockTimeBefore($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeBefore($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.true deadline
  | `(nleffect| blockTimeAfter($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAfter($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.false deadline
  | `(nleffect| blockTimeAtOrAfter($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAtOrAfter($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.true deadline (some guard)
  | `(nleffect| blockTimeAtOrBefore($deadline) as $destination:ident)
  | `(nleffect| when $_:nlexpr blockTimeAtOrBefore($deadline) as $destination:ident) =>
    state := ← elaborateBlockTimeRead state depth destination Bool.false deadline (some guard)
  | `(nleffect| checkRoot $path:nlpath against $expected:nlexpr as $destination:ident)
  | `(nleffect| when $_:nlexpr checkRoot $path:nlpath against $expected:nlexpr as $destination:ident) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let loweredExpected ← checkedExpression state.env expected .native
    let (readName, updated) ← freshReadName depth state destination
    let term ← if nested then
      `(Noctium.Effect.merkleTreeCheckRootAt
        $(stringTerm storage.getId.toString) $keys $loweredExpected $(stringTerm readName))
    else
      `(Noctium.Effect.merkleTreeCheckRoot
        $(stringTerm storage.getId.toString) $loweredExpected $(stringTerm readName))
    state := ← bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool
  | `(nleffect| $operation:ident $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr $operation:ident $path:nlpath as $destination:ident) =>
    state := ← elaborateNamedPathRead schema operation.getId.toString path destination depth guard state
  | `(nleffect| write $storage:ident := $value:nlexpr)
  | `(nleffect| when $_:nlexpr write $storage:ident := $value:nlexpr) => do
    let some (.cell ty) := schema.lookup storage.getId.toString
      | throwErrorAt storage "write requires a declared state cell"
    let nominalUInt := state.nominalUIntCells.lookup storage.getId.toString
    let nominalField := state.nominalFieldCells.lookup storage.getId.toString
    let contractRef := state.contractRefState.lookup storage.getId.toString
    let loweredValue ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings value
      {type := ty, nominalUInt, nominalField, contractRef} state.nominalFieldBindings
    let term ← `(Noctium.Effect.writeCell
      $(stringTerm storage.getId.toString) $(← tyTerm ty) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertHash $path:nlpath := $hash:nlexpr)
  | `(nleffect| when $_:nlexpr insertHash $path:nlpath := $hash:nlexpr) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let hash ← checkedExpression state.env hash (.bytes 32)
    let term ← merkleWriteTerm storage keys hash nested none
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertHashIndex $path:nlpath at $index:nlexpr := $hash:nlexpr)
  | `(nleffect| when $_:nlexpr insertHashIndex $path:nlpath at $index:nlexpr := $hash:nlexpr) => do
    let (storage, keys, _, _, nested) ← lowerMerkleTreePath schema state.env path
    let index ← checkedExpression state.env index (.uint (2 ^ 64 - 1))
    let hash ← checkedExpression state.env hash (.bytes 32)
    let term ← merkleWriteTerm storage keys hash nested (some index)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insertField $path:nlpath := $leaf:nlexpr)
  | `(nleffect| when $_:nlexpr insertField $path:nlpath := $leaf:nlexpr) => do
    let payload ← `(nlledgervalue| $leaf:nlexpr)
    state := ← elaborateTypedMerkleWrite schema path (some payload) none Bool.true state
  | `(nleffect| insertFieldIndex $path:nlpath at $index:nlexpr := $leaf:nlexpr)
  | `(nleffect| when $_:nlexpr insertFieldIndex $path:nlpath at $index:nlexpr := $leaf:nlexpr) => do
    let payload ← `(nlledgervalue| $leaf:nlexpr)
    state := ← elaborateTypedMerkleWrite schema path (some payload) (some index) Bool.true state
  | `(nleffect| insertLeaf $path:nlpath := $leaf:nlledgervalue)
  | `(nleffect| when $_:nlexpr insertLeaf $path:nlpath := $leaf:nlledgervalue) =>
    state := ← elaborateTypedMerkleWrite schema path (some leaf) none Bool.false state
  | `(nleffect| insertLeafIndex $path:nlpath at $index:nlexpr := $leaf:nlledgervalue)
  | `(nleffect| when $_:nlexpr insertLeafIndex $path:nlpath at $index:nlexpr := $leaf:nlledgervalue) =>
    state := ← elaborateTypedMerkleWrite schema path (some leaf) (some index) Bool.false state
  | `(nleffect| insertLeafDefault $path:nlpath at $index:nlexpr)
  | `(nleffect| when $_:nlexpr insertLeafDefault $path:nlpath at $index:nlexpr) =>
    state := ← elaborateTypedMerkleWrite schema path none (some index) Bool.false state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ] := $value:nlexpr) =>
    state := ← elaborateRecordMapWrite schema storage [] payload value state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $valuePayload:nlleaves)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $valuePayload:nlleaves) =>
    state := ← elaborateRecordMapCompositeWrite schema storage [owner]
      payload valuePayload state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ] := $value:nlexpr) =>
    state := ← elaborateRecordMapWrite schema storage [owner] payload value state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ] := $valuePayload:nlleaves)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ] := $valuePayload:nlleaves) =>
    state := ← elaborateRecordMapCompositeWrite schema storage []
      payload valuePayload state
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := $value:nlexpr)
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $key:nlexpr ] := $value:nlexpr) => do
    let term ← match schema.lookup storage.getId.toString with
      | some (.map keyTy valueTy) => do
        let loweredKey ← checkedRootMapKey state storage key keyTy
        let loweredValue ← checkedMapValue state storage value valueTy
        `(Noctium.Effect.writeMap
          $(stringTerm storage.getId.toString) $(← tyTerm keyTy) $(← tyTerm valueTy)
          $loweredKey $loweredValue)
      | some (.tree _) => do
        let treeSchema ← treeStateSchema schema storage
        let (path, selected) ← lowerTreePath state.env treeSchema [key]
        let valueTy ← match selected with
          | .scalar .opaqueBytes => pure .opaqueBytes
          | .scalar .opaqueString => pure .opaqueString
          | _ => throwErrorAt storage "single-key tree insertion supports only OpaqueBytes or OpaqueString leaves"
        let loweredValue ← checkedExpression state.env value valueTy
        let keys ← pathKeysTerm path
        `(Noctium.Effect.insertPath $(stringTerm storage.getId.toString) $keys
          $(← tyTerm valueTy) $loweredValue)
      | _ => throwErrorAt storage (mapError schema storage "insert requires a declared state map or opaque-value tree")
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $path:nlpath := $payload:nlleaves) => do
    let (storage, keys) ← sourcePathParts path
    state ← elaborateCompositePathWrite schema storage keys payload state
  | `(nleffect| insert $storage:ident [$owner:nlexpr] := emptyMap) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [owner]
    unless result.isCollection do throwErrorAt effect "emptyMap assignment must select a map or Set value"
    let keys ← pathKeysTerm path
    let term ← `(Noctium.Effect.emptyMapPath $(stringTerm storage.getId.toString) $keys)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := $payload:nlleaves)
  | `(nleffect| write $storage:ident [ $key:nlexpr ] := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [key] payload state
  | `(nleffect| write $storage:ident := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [] payload state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $spender:nlexpr ] := $payload:nlleaves)
  | `(nleffect| write $storage:ident [ $owner:nlexpr ] [ $spender:nlexpr ] := $payload:nlleaves) => do
    state ← elaborateCompositePathWrite schema storage [owner, spender] payload state
  | `(nleffect| insert $storage:ident [$owner:nlexpr] [$spender:nlexpr] := $value:nlexpr)
  | `(nleffect| write $storage:ident [$owner:nlexpr] [$spender:nlexpr] := $value:nlexpr) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [owner, spender]
    let .scalar ty := result | throwErrorAt effect "nested scalar write must select a scalar value"
    let loweredValue ← checkedMapValue state storage value ty
    let keys ← pathKeysTerm path
    let term ← if effect.raw[0].getAtomVal == "insert" then
      `(Noctium.Effect.insertPath $(stringTerm storage.getId.toString) $keys $(← tyTerm ty) $loweredValue)
      else `(Noctium.Effect.writePath $(stringTerm storage.getId.toString) $keys $(← tyTerm ty) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] [$third:nlexpr] := $value:nlexpr) => do
    let schema ← treeStateSchema schema storage
    let (path, result) ← lowerMapPath state storage schema [first, second, third]
    let .scalar .opaqueString := result
      | throwErrorAt effect "three-key insert must select an OpaqueString value"
    let loweredValue ← checkedMapValue state storage value .opaqueString
    let keys ← pathKeysTerm path
    let term ← `(Noctium.Effect.insertPath
      $(stringTerm storage.getId.toString) $keys
      $(← tyTerm .opaqueString) $loweredValue)
    state := {state with terms := state.terms.push term}
  | `(nleffect| $operation:ident $path:nlpath to $threshold:nlexpr)
  | `(nleffect| when $_:nlexpr $operation:ident $path:nlpath to $threshold:nlexpr) => do
    let bound ← match operation.getId.toString with
      | "raise" => `(Noctium.CounterBound.raiseTo)
      | "lower" => `(Noctium.CounterBound.lowerTo)
      | _ => throwErrorAt operation "expected raise or lower"
    state := ← elaborateCounterBound schema path bound threshold state
  | `(nleffect| increment $path:nlpath by $amount:nlexpr)
  | `(nleffect| when $_:nlexpr increment $path:nlpath by $amount:nlexpr) =>
    state := ← elaborateCounterAdjust schema path Bool.false amount state
  | `(nleffect| decrement $path:nlpath by $amount:nlexpr)
  | `(nleffect| when $_:nlexpr decrement $path:nlpath by $amount:nlexpr) =>
    state := ← elaborateCounterAdjust schema path Bool.true amount state
  | `(nleffect| pushFront $path:nlpath := $payload:nlledgervalue)
  | `(nleffect| when $_:nlexpr pushFront $path:nlpath := $payload:nlledgervalue) =>
    state := ← elaborateListPushFront schema path payload state
  | `(nleffect| popFront $path:nlpath)
  | `(nleffect| when $_:nlexpr popFront $path:nlpath) =>
    state := ← elaborateListPopFront schema path state
  | `(nleffect| remove $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr remove $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      state ← elaborateRecordMapRemove schema storage [owner] payload state
    else
      state ← elaborateNestedRecordSetMutation schema storage owner payload Bool.false state
  | `(nleffect| remove $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr remove $storage:ident [ $payload:nlleaves ]) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. => state := ← elaborateRecordMapRemove schema storage [] payload state
    | _ => state := ← elaborateRecordSetMutation schema storage payload Bool.false state
  | `(nleffect| remove $path:nlpath)
  | `(nleffect| when $_:nlexpr remove $path:nlpath) =>
    state := ← elaborateMapRemove schema path state
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) => do
    if ← nestedRecordMapAt schema storage [owner] state then
      throwErrorAt storage "record-key Map insert requires a value"
    else
      state ← elaborateNestedRecordSetMutation schema storage owner payload Bool.true state
  | `(nleffect| insert $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insert $storage:ident [ $payload:nlleaves ]) =>
    match (← statePathSchema schema storage) with
    | .recordMapKey .. | .recordMapComposite .. => throwErrorAt storage "record-key Map insert requires a value"
    | _ => state := ← elaborateRecordSetMutation schema storage payload Bool.true state
  | `(nleffect| insert $path:nlpath keepingNumber)
  | `(nleffect| when $_:nlexpr insert $path:nlpath keepingNumber) =>
    state := ← elaborateSetInsert schema path state Bool.true
  | `(nleffect| insert $path:nlpath)
  | `(nleffect| when $_:nlexpr insert $path:nlpath) =>
    state := ← elaborateSetInsert schema path state
  | `(nleffect| insertDefault $path:nlpath)
  | `(nleffect| when $_:nlexpr insertDefault $path:nlpath) =>
    state := ← elaborateMapDefault schema path state
  | `(nleffect| insertDefault $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insertDefault $storage:ident [ $owner:nlexpr ] [ $payload:nlleaves ]) =>
    state := ← elaborateRecordMapDefault schema storage [owner] payload state
  | `(nleffect| insertDefault $storage:ident [ $payload:nlleaves ])
  | `(nleffect| when $_:nlexpr insertDefault $storage:ident [ $payload:nlleaves ]) =>
    state := ← elaborateRecordMapDefault schema storage [] payload state
  | `(nleffect| reset $path:nlpath)
  | `(nleffect| when $_:nlexpr reset $path:nlpath) =>
    state := ← elaborateReset schema path state
  | `(nleffect| resetHistory $path:nlpath)
  | `(nleffect| when $_:nlexpr resetHistory $path:nlpath) => do
    let (storage, keys, _, historic, nested) ← lowerMerkleTreePath schema state.env path
    unless historic do throwErrorAt path "resetHistory requires a declared HistoricMerkleTree"
    let term ← if nested then
      `(Noctium.Effect.merkleTreeResetHistoryAt
        $(stringTerm storage.getId.toString) $keys)
    else
      `(Noctium.Effect.merkleTreeResetHistory $(stringTerm storage.getId.toString))
    state := {state with terms := state.terms.push term}
  | `(nleffect| assert missing($storage:ident [ $key:nlexpr ]), $_:str) => do
    if depth > 0 then throwErrorAt effect "missing queries inside if/else blocks are unsupported"
    let some (.map keyTy _) := schema.lookup storage.getId.toString
      | throwErrorAt storage (mapError schema storage "missing requires a declared state map")
    let loweredKey ← checkedRootMapKey state storage key keyTy
    let term ← `(Noctium.Effect.requireAbsent
      $(stringTerm storage.getId.toString) $(← tyTerm keyTy) $loweredKey)
    state := {state with terms := state.terms.push term}
  | _ => throwErrorAt effect "unsupported Noctium state effect"
  pure state

private def hasNominalFieldRootRecordMapKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (keyFields : TSyntax `nlleaves) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let rootRecordMap := match schema.lookup storageName with
    | some (.tree (.recordMapKey ..)) | some (.tree (.recordMapComposite ..)) => _root_.Bool.true
    | _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.recordKeyFieldTypes.lookup storageName).getD []).any fun (_, sourceType) =>
      sourceType.nominalField.isSome
  return rootRecordMap && keyHasNominalField &&
    hasCircuitNominalFieldReference state.nominalFieldBindings keyFields.raw

private def hasNominalFieldRecordSetKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (parent : Option (TSyntax `nlexpr))
    (keyFields : TSyntax `nlleaves) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let recordSet := match schema.lookup storageName, parent with
    | some (.tree (.recordSet ..)), none => _root_.Bool.true
    | some (.tree (.map _ (.recordSet ..))), some owner =>
        !hasCircuitNominalFieldReference state.nominalFieldBindings owner.raw
    | _, _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.recordKeyFieldTypes.lookup storageName).getD []).any fun (_, sourceType) =>
      sourceType.nominalField.isSome
  return recordSet && keyHasNominalField &&
    hasCircuitNominalFieldReference state.nominalFieldBindings keyFields.raw

private def hasNominalFieldRootScalarSetKey (schema : List (String × StateKind))
    (state : EntryEffects) (storage : TSyntax `ident) (key : TSyntax `nlexpr) : _root_.Bool := Id.run do
  let storageName := storage.getId.toString
  let scalarSet := match schema.lookup storageName with
    | some (.tree (.set .native)) => _root_.Bool.true
    | _ => _root_.Bool.false
  let keyHasNominalField :=
    ((state.collectionNominals storage).pathFieldKeys.head?).join.isSome
  return scalarSet && keyHasNominalField &&
    hasCircuitNominalFieldReference state.nominalFieldBindings key.raw

private def hasNominalFieldRootScalarSetPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    hasNominalFieldRootScalarSetKey schema state storage key
  | _ => _root_.Bool.false

private def isRootScalarMap (schema : List (String × StateKind))
    (storage : TSyntax `ident) : _root_.Bool :=
  match schema.lookup storage.getId.toString with
  | some (.map ..) => _root_.Bool.true
  | _ => _root_.Bool.false

private def isTwoKeyScalarMap (schema : List (String × StateKind))
    (storage : TSyntax `ident) : _root_.Bool :=
  match schema.lookup storage.getId.toString with
  | some (.tree (.map _ (.map _ (.scalar _)))) => _root_.Bool.true
  | _ => _root_.Bool.false

private def hasNominalFieldRootScalarMapPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    isRootScalarMap schema storage &&
      hasCircuitNominalFieldReference state.nominalFieldBindings key.raw
  | _ => _root_.Bool.false

private def hasNominalFieldTwoKeyScalarMapPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $first:nlexpr ] [ $second:nlexpr ]) =>
    isTwoKeyScalarMap schema storage &&
      (state.collectionNominals storage).pathFieldKeys.length == 2 &&
      (hasCircuitNominalFieldReference state.nominalFieldBindings first.raw ||
        hasCircuitNominalFieldReference state.nominalFieldBindings second.raw)
  | _ => _root_.Bool.false

private def hasNominalFieldTwoKeyScalarMapParentPath (schema : List (String × StateKind))
    (state : EntryEffects) (path : TSyntax `nlpath) : _root_.Bool :=
  match path with
  | `(nlpath| $storage:ident [ $key:nlexpr ]) =>
    isTwoKeyScalarMap schema storage &&
      hasCircuitNominalFieldReference state.nominalFieldBindings key.raw
  | _ => _root_.Bool.false

private def hasOnlyCheckedNominalFieldPosition (schema : List (String × StateKind))
    (state : EntryEffects) (effect : TSyntax `nleffect) : _root_.Bool := Id.run do
  let fieldBindings := state.nominalFieldBindings
  let typedKey storage keyFields :=
    hasNominalFieldRootRecordMapKey schema state storage keyFields
  let typedRecordSetKey storage keyFields :=
    hasNominalFieldRecordSetKey schema state storage none keyFields
  let typedNestedRecordSetKey storage owner keyFields :=
    hasNominalFieldRecordSetKey schema state storage (some owner) keyFields
  let typedScalarSetPath := hasNominalFieldRootScalarSetPath schema state
  let typedScalarMapPath := hasNominalFieldRootScalarMapPath schema state
  let typedTwoKeyScalarMapPath := hasNominalFieldTwoKeyScalarMapPath schema state
  let typedTwoKeyScalarMapParentPath :=
    hasNominalFieldTwoKeyScalarMapParentPath schema state
  match effect with
  | `(nleffect| write $_:ident := $_:nlexpr) => _root_.Bool.true
  | `(nleffect| when $condition:nlexpr write $_:ident := $value:nlexpr) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        hasCircuitNominalFieldReference fieldBindings value.raw
  | `(nleffect| write $_:ident := $payload:nlleaves) =>
      hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| write $_:ident [ $key:nlexpr ] := $payload:nlleaves)
  | `(nleffect| insert $_:ident [ $key:nlexpr ] := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings key.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| write $_:ident [ $first:nlexpr ] [ $second:nlexpr ] := $payload:nlleaves)
  | `(nleffect| insert $_:ident [ $first:nlexpr ] [ $second:nlexpr ] := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings first.raw &&
        !hasCircuitNominalFieldReference fieldBindings second.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| write $storage:ident [ $_first:nlexpr ] [ $_second:nlexpr ] := $_value:nlexpr)
  | `(nleffect| insert $storage:ident [ $_first:nlexpr ] [ $_second:nlexpr ] := $_value:nlexpr) =>
      isTwoKeyScalarMap schema storage
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      (typedKey storage keyFields ||
        !hasCircuitNominalFieldReference fieldBindings keyFields.raw) &&
        (hasCircuitNominalFieldReference fieldBindings payload.raw ||
          hasCircuitNominalFieldReference fieldBindings keyFields.raw)
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedKey storage keyFields ||
          !hasCircuitNominalFieldReference fieldBindings keyFields.raw) &&
        (hasCircuitNominalFieldReference fieldBindings payload.raw ||
          hasCircuitNominalFieldReference fieldBindings keyFields.raw)
  | `(nleffect| insert $storage:ident [ $_key:nlexpr ] := $_value:nlexpr) =>
      isRootScalarMap schema storage
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $_key:nlexpr ] := $_value:nlexpr) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        isRootScalarMap schema storage
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ] := $_:nlexpr) =>
      typedKey storage keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ] := $_:nlexpr) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        typedKey storage keyFields
  | `(nleffect| insert $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ])
  | `(nleffect| remove $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ])
  | `(nleffect| member $storage:ident [ $owner:nlexpr ] [ $keyFields:nlleaves ] as $_:ident) =>
      typedNestedRecordSetKey storage owner keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr remove $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr member $storage:ident [ $owner:nlexpr ]
      [ $keyFields:nlleaves ] as $_:ident) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        typedNestedRecordSetKey storage owner keyFields
  | `(nleffect| insert $storage:ident [ $keyFields:nlleaves ])
  | `(nleffect| remove $storage:ident [ $keyFields:nlleaves ]) =>
      typedRecordSetKey storage keyFields
  | `(nleffect| when $condition:nlexpr insert $storage:ident [ $keyFields:nlleaves ])
  | `(nleffect| when $condition:nlexpr remove $storage:ident [ $keyFields:nlleaves ]) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        typedRecordSetKey storage keyFields
  | `(nleffect| insert $path:nlpath) => typedScalarSetPath path
  | `(nleffect| insert $storage:ident [ $key:nlexpr ] := emptyMap) =>
      isTwoKeyScalarMap schema storage &&
        hasCircuitNominalFieldReference fieldBindings key.raw
  | `(nleffect| remove $path:nlpath) =>
      typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| member $path:nlpath as $_:ident) =>
      typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| read $path:nlpath as $_:ident) =>
      typedScalarMapPath path || typedTwoKeyScalarMapPath path
  | `(nleffect| when $condition:nlexpr insert $path:nlpath) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw && typedScalarSetPath path
  | `(nleffect| when $condition:nlexpr remove $path:nlpath) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| when $condition:nlexpr member $path:nlpath as $_:ident) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedScalarSetPath path || typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| when $condition:nlexpr read $path:nlpath as $_:ident) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedScalarMapPath path || typedTwoKeyScalarMapPath path)
  | `(nleffect| insertDefault $path:nlpath) =>
      typedScalarMapPath path || typedTwoKeyScalarMapPath path ||
        typedTwoKeyScalarMapParentPath path
  | `(nleffect| when $condition:nlexpr insertDefault $path:nlpath) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedScalarMapPath path || typedTwoKeyScalarMapPath path ||
          typedTwoKeyScalarMapParentPath path)
  | `(nleffect| assert missing($storage:ident [ $key:nlexpr ]), $_:str) =>
      isRootScalarMap schema storage && hasCircuitNominalFieldReference fieldBindings key.raw
  | `(nleffect| read $storage:ident [ $keyFields:nlleaves ] as $_:ident)
  | `(nleffect| member $storage:ident [ $keyFields:nlleaves ] as $_:ident) =>
      typedKey storage keyFields || typedRecordSetKey storage keyFields
  | `(nleffect| when $condition:nlexpr read $storage:ident [ $keyFields:nlleaves ] as $_:ident)
  | `(nleffect| when $condition:nlexpr member $storage:ident [ $keyFields:nlleaves ] as $_:ident) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        (typedKey storage keyFields || typedRecordSetKey storage keyFields)
  | `(nleffect| insert $_:ident [ $outerKey:nlexpr ] [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings outerKey.raw &&
        !hasCircuitNominalFieldReference fieldBindings keyFields.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| when $condition:nlexpr insert $_:ident [ $outerKey:nlexpr ]
      [ $keyFields:nlleaves ] := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        !hasCircuitNominalFieldReference fieldBindings outerKey.raw &&
        !hasCircuitNominalFieldReference fieldBindings keyFields.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| insert $path:nlrecordmapkeypath := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings path.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| when $condition:nlexpr insert $path:nlrecordmapkeypath := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        !hasCircuitNominalFieldReference fieldBindings path.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| pushFront $path:nlpath := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings path.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | `(nleffect| when $condition:nlexpr pushFront $path:nlpath := $payload:nlleaves) =>
      !hasCircuitNominalFieldReference fieldBindings condition.raw &&
        !hasCircuitNominalFieldReference fieldBindings path.raw &&
        hasCircuitNominalFieldReference fieldBindings payload.raw
  | _ => _root_.Bool.false

private structure CoinStore where
  storage : TSyntax `ident
  condition : Option (TSyntax `nlexpr) := none
  value : TSyntax `nlexpr
  plain : TSyntax `nlleaves → CommandElabM (TSyntax `nleffect)
  usedKey : Option (TSyntax `ident → CommandElabM (TSyntax `nleffect)) := none

private partial def indexedPath (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr)) :
    CommandElabM (TSyntax `nlpath) := do
  let mut path ← `(nlpath| $storage:ident)
  for key in keys do path ← `(nlpath| $path:nlpath [$key:nlexpr])
  pure path

private def keyedCoinStore (storage : TSyntax `ident) (keys : List (TSyntax `nlexpr))
    (condition : Option (TSyntax `nlexpr)) (value : TSyntax `nlexpr) : CommandElabM CoinStore := do
  let path ← indexedPath storage keys
  pure {
    storage, condition, value,
    plain := fun payload => `(nleffect| insert $path:nlpath := $payload:nlleaves),
    usedKey := some fun name => `(nleffect| member $path:nlpath as $name:ident)}

private def coinStore? (effect : TSyntax `nleffect) : CommandElabM (Option CoinStore) := do
  match effect with
  | `(nleffect| write $storage:ident := $value:nlexpr) => pure (some {
      storage, value,
      plain := fun payload => `(nleffect| write $storage:ident := $payload:nlleaves)})
  | `(nleffect| when $condition:nlexpr write $storage:ident := $value:nlexpr) =>
    pure (some {
      storage, value, condition := some condition,
      plain := fun payload => `(nleffect| write $storage:ident := $payload:nlleaves)})
  | `(nleffect| pushFront $path:nlpath := $value:nlexpr) => do
    pure (some {
      storage := (← sourcePathParts path).1, value,
      plain := fun payload => `(nleffect| pushFront $path:nlpath := $payload:nlleaves)})
  | `(nleffect| when $condition:nlexpr pushFront $path:nlpath := $value:nlexpr) => do
    pure (some {
      storage := (← sourcePathParts path).1, value, condition := some condition,
      plain := fun payload => `(nleffect| pushFront $path:nlpath := $payload:nlleaves)})
  | `(nleffect| insert $storage:ident [$key:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [key] none value))
  | `(nleffect| when $condition:nlexpr insert $storage:ident [$key:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [key] (some condition) value))
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [first, second] none value))
  | `(nleffect| insert $storage:ident [$first:nlexpr] [$second:nlexpr] [$third:nlexpr] := $value:nlexpr) =>
    pure (some (← keyedCoinStore storage [first, second, third] none value))
  | `(nleffect| insert $path:nlpath := $value:nlexpr) => do
    let (storage, keys) ← sourcePathParts path
    pure (some (← keyedCoinStore storage keys none value))
  | `(nleffect| insert $storage:ident [$key:nlleaves] := $value:nlexpr) => pure (some {
      storage, value,
      plain := fun payload => `(nleffect| insert $storage:ident [$key:nlleaves] := $payload:nlleaves),
      usedKey := some fun name => `(nleffect| member $storage:ident [$key:nlleaves] as $name:ident)})
  | `(nleffect| insert $storage:ident [$owner:nlexpr] [$key:nlleaves] := $value:nlexpr) =>
    pure (some {
      storage, value,
      plain := fun payload =>
        `(nleffect| insert $storage:ident [$owner:nlexpr] [$key:nlleaves] := $payload:nlleaves),
      usedKey := some fun name =>
        `(nleffect| member $storage:ident [$owner:nlexpr] [$key:nlleaves] as $name:ident)})
  | `(nleffect| insert $path:nlrecordmapkeypath := $value:nlexpr) => do
    pure (some {
      storage := (← recordMapPathParts path).1, value,
      plain := fun payload => `(nleffect| insert $path:nlrecordmapkeypath := $payload:nlleaves),
      usedKey := some fun name => `(nleffect| member $path:nlrecordmapkeypath as $name:ident)})
  | _ => pure none

private def requireUnusedKey (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (usedKey : TSyntax `ident → CommandElabM (TSyntax `nleffect)) : CommandElabM EntryEffects := do
  let (used, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
    "noctium_coin_key_"
  let state := {state with nextLocal, usedLocalNames := used :: state.usedLocalNames}
  let name := mkIdent (Name.mkSimple used)
  let state ← elaborateEffect schema parent depth state (← usedKey name)
  elaborateEffect schema parent depth state (← `(nleffect| assert eq($name:ident, false), "coin key already used"))

private def elaborateCoinStore (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) (store : CoinStore) : CommandElabM EntryEffects := do
  let `(nlexpr| $name:ident) := store.value
    | throwErrorAt store.value "'{store.storage.getId}' stores a Coin. Give the name of a coin that the contract holds"
  let (state, _) ← state.takeCoin name store.condition
  let parent ← match ← effectGuardTerm state parent effect with
    | `(term| none) => pure none
    | `(term| some $condition) => pure (some condition)
    | _ => throwErrorAt effect "invalid coin storage guard"
  let state ← match store.usedKey with
    | some usedKey => requireUnusedKey schema parent depth state usedKey
    | none => pure state
  elaborateEffect schema parent depth state (← store.plain (← coinPayload name.getId.toString))

private inductive CoinSetOperation where
  | insert
  | remove
  | member (destination : TSyntax `ident)

private def coinSetOperation? (effect : TSyntax `nleffect) :
    Option (TSyntax `nlpath × CoinSetOperation) :=
  match effect with
  | `(nleffect| insert $path:nlpath)
  | `(nleffect| when $_:nlexpr insert $path:nlpath) => some (path, .insert)
  | `(nleffect| remove $path:nlpath)
  | `(nleffect| when $_:nlexpr remove $path:nlpath) => some (path, .remove)
  | `(nleffect| member $path:nlpath as $destination:ident)
  | `(nleffect| when $_:nlexpr member $path:nlpath as $destination:ident) =>
    some (path, .member destination)
  | _ => none

private def elaborateCoinSet (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) (path : TSyntax `nlpath) (operation : CoinSetOperation) :
    CommandElabM (Option EntryEffects) := do
  let (storage, keys) ← sourcePathParts path
  let some last := keys.getLast? | return none
  let parents := keys.dropLast
  let selected ← lowerTreePath state.env (← treeStateSchema schema storage) parents
  let .recordSet .. := selected.2 | return none
  let `(nlexpr| $name:ident) := last
    | throwErrorAt last "a member of '{storage.getId}' is a Coin. Give the name of a coin that the contract holds"
  let (used, _) ← state.takeCoin name (← whenCondition? effect)
  let guard ← effectGuardTerm state parent effect
  let kept := match operation with
    | .insert => used
    | .remove | .member _ => state
  let state := {kept with
    spans := kept.spans.push (← spanTerm effect)
    guards := kept.guards.push guard}
  let (keyTerms, _, values) ←
    recordSetKeyValuesAt schema storage parents (← coinPayload name.getId.toString) state
  let storage := stringTerm storage.getId.toString
  match operation with
  | .insert =>
    let term ← `(Noctium.Effect.setInsertRecord $storage $keyTerms $values)
    pure (some {state with terms := state.terms.push term})
  | .remove =>
    let term ← `(Noctium.Effect.removeRecordSet $storage $keyTerms $values)
    pure (some {state with terms := state.terms.push term})
  | .member destination =>
    let (readName, updated) ← freshReadName depth state destination
    let term ← `(Noctium.Effect.memberRecordSet $storage $(stringTerm readName) $keyTerms $values)
    some <$> bindReadName {updated with terms := updated.terms.push term}
      destination.getId.toString readName .bool

private def coinRead? (effect : TSyntax `nleffect) :
    CommandElabM (Option (TSyntax `ident × TSyntax `ident × Option String)) := do
  match effect with
  | `(nleffect| read $path:nlpath as $name:ident) =>
    pure (some ((← sourcePathParts path).1, name, none))
  | `(nleffect| read $storage:ident [$_:nlleaves] as $name:ident)
  | `(nleffect| read $storage:ident [$_:nlexpr] [$_:nlleaves] as $name:ident) =>
    pure (some (storage, name, none))
  | `(nleffect| read $path:nlrecordmapkeypath as $name:ident) => do
    pure (some ((← recordMapPathParts path).1, name, none))
  | `(nleffect| headOrDefault $path:nlpath as ($present:ident, $name:ident)) => do
    pure (some ((← sourcePathParts path).1, name, some present.getId.toString))
  | `(nleffect| $operation:ident $path:nlpath as $name:ident) => do
    if operation.getId == `head then pure (some ((← sourcePathParts path).1, name, none))
    else pure none
  | _ => pure none

private def keepsCoinType (effect : TSyntax `nleffect) : _root_.Bool :=
  match effect with
  | `(nleffect| remove $_:nlpath) | `(nleffect| when $_:nlexpr remove $_:nlpath)
  | `(nleffect| remove $_:ident [$_:nlleaves])
  | `(nleffect| when $_:nlexpr remove $_:ident [$_:nlleaves])
  | `(nleffect| remove $_:ident [$_:nlexpr] [$_:nlleaves])
  | `(nleffect| when $_:nlexpr remove $_:ident [$_:nlexpr] [$_:nlleaves])
  | `(nleffect| remove $_:nlrecordmapkeypath)
  | `(nleffect| when $_:nlexpr remove $_:nlrecordmapkeypath)
  | `(nleffect| member $_:nlpath as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:nlpath as $_:ident)
  | `(nleffect| member $_:ident [$_:nlleaves] as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:ident [$_:nlleaves] as $_:ident)
  | `(nleffect| member $_:ident [$_:nlexpr] [$_:nlleaves] as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:ident [$_:nlexpr] [$_:nlleaves] as $_:ident)
  | `(nleffect| member $_:nlrecordmapkeypath as $_:ident)
  | `(nleffect| when $_:nlexpr member $_:nlrecordmapkeypath as $_:ident)
  | `(nleffect| popFront $_:nlpath) | `(nleffect| when $_:nlexpr popFront $_:nlpath)
  | `(nleffect| reset $_:nlpath) | `(nleffect| when $_:nlexpr reset $_:nlpath) => _root_.Bool.true
  | `(nleffect| $operation:ident $_:nlpath as $_:ident)
  | `(nleffect| when $_:nlexpr $operation:ident $_:nlpath as $_:ident) => operation.getId != `head
  | _ => _root_.Bool.false

private def elaborateCoinState (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let storesCoins := fun (storage : TSyntax `ident) =>
    state.coinState.contains storage.getId.toString
  if let some store ← coinStore? effect then
    if storesCoins store.storage then
      return ← elaborateCoinStore schema parent depth state effect store
  if let some (path, operation) := coinSetOperation? effect then
    if storesCoins (← sourcePathParts path).1 then
      if let some updated ← elaborateCoinSet schema parent depth state effect path operation then
        return updated
  match effect with
  | `(nleffect| insert $storage:ident [$owner:nlexpr] := emptyMap) =>
    if storesCoins storage then
      let state ← requireUnusedKey schema parent depth state fun name =>
        `(nleffect| member $storage:ident [$owner:nlexpr] as $name:ident)
      return ← elaborateEffect schema parent depth state effect
  | _ => pure ()
  if let some (storage, name, present) ← coinRead? effect then
    if storesCoins storage then
      let state ← state.addCoin name {owned := _root_.Bool.true, present} _root_.Bool.false
      return ← elaborateEffect schema parent depth state effect
  if !keepsCoinType effect && (syntaxIdentifiers effect.raw).any state.coinState.contains then
    throwErrorAt effect "a Coin state supports insert, write, pushFront, read, head, member, remove, popFront, reset and size tests. Read a coin under a condition inside `if`"
  elaborateEffect schema parent depth state effect

private def elaborateEntryEffect (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat) (state : EntryEffects)
    (effect : TSyntax `nleffect) : CommandElabM EntryEffects := do
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  let span ← spanTerm effect
  match effect with
  | `(nleffect| receiveCoin($offered:nlledgervalue, $color:nlexpr) as $result:ident) =>
    elaborateReceiveCoin state span guard offered color result
  | `(nleffect| sendCoin($coin:ident, $recipient:nlcoinrecipient, $amount:nlexpr)
      as ($sent:ident, $change:ident)) =>
    elaborateSendCoin state span guard coin recipient amount sent change
  | `(nleffect| mergeCoins($first:ident, $second:ident) as $result:ident) =>
    elaborateMergeCoins state span guard first second result
  | `(nleffect| mintCoin($domain:nlexpr, $amount:nlexpr, $nonce:nlexpr) as $result:ident) =>
    elaborateMintCoin state span guard domain amount nonce none result
  | `(nleffect| mintCoinTo($domain:nlexpr, $amount:nlexpr, $nonce:nlexpr,
      $recipient:nlcoinrecipient) as $result:ident) =>
    elaborateMintCoin state span guard domain amount nonce (some recipient) result
  | `(nleffect| knownCoin($record:nlleaves) as $result:ident) =>
    state.bindCoin result (← plainCoinTerms state.env state.addressTraces (← leafExpressions record) record)
      {owned := _root_.Bool.true} _root_.Bool.false
  | `(nleffect| $word:ident $coin:ident) =>
    unless word.getId == `discard do throwErrorAt word "unknown statement '{word.getId}'"
    let key := coin.getId.toString
    let some binding := state.coins.lookup key | throwErrorAt coin "'{key}' is not a Coin"
    let coins := (key, {binding with discarded := _root_.Bool.true}) ::
      state.coins.filter (·.1 != key)
    pure {state.dropUnused key with coins}
  | _ => elaborateCoinState schema parent depth state effect

private def bindLedgerLocal (state : EntryEffects) (parent : Option (TSyntax `term))
    (id : Ident) (source : TSyntax `nlexpr) : CommandElabM EntryEffects := do
  ensureFresh state.env id
  let name := id.getId.toString
  let interface ← checkedContractRef state.contractRefBindings source
  let (ty, value, ordinal, field) ←
    if hasCircuitNominalFieldReference state.nominalFieldBindings source.raw then do
      let (ty, value, field) ← circuitFieldExpression state.env state.nominalUIntBindings
        state.nominalFieldBindings source
      pure (ty, value, none, field)
    else do
      let (ty, value, ordinal) ← circuitSourceExpression state.env state.nominalUIntBindings source
      pure (ty, value, ordinal, none)
  let (trace, _) ← leafTrace (namedTraces state.env state.addressTraces) source
  let bound := {state with
    env := (name, ty, value) :: state.env
    nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name ordinal
    nominalFieldBindings := (name, field) :: state.nominalFieldBindings
    traces := (name, trace) :: state.traces
    contractRefBindings := bindContractRef state.contractRefBindings name interface}
  unless hasPartialScalar source do return bound
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  let check ← `(Noctium.Effect.require
    (Noctium.Expr.letE $(stringTerm name) $value (Noctium.Expr.bool Bool.true)))
  return bound.pushEffect (← spanTerm source) guard check

private def ledgerLoop? (state : EntryEffects) (statement : TSyntax `nlstatement) :
    CommandElabM (Option (Ident × Array (Nat ⊕ String) × Array (TSyntax `nlstatement))) := do
  let limit := ({} : Helpers.Limits).maxSourceNodes
  match statement with
  | `(nlstatement| for $id:ident in $lo:num ..< $hi:num do $body:nlstatement* end) =>
    if lo.getNat > hi.getNat then throwErrorAt statement "finite range start exceeds its stop"
    if hi.getNat ≥ 2 ^ 248 then throwErrorAt hi "finite range endpoint exceeds 248 bits"
    let count := hi.getNat - lo.getNat
    if state.iterations + count > limit then throwErrorAt statement "ledger iteration budget exceeded"
    let values := (Array.range count).map fun i => Sum.inl (lo.getNat + i)
    return some (id, values, body)
  | `(nlstatement| for $id:ident in $xs:ident do $body:nlstatement* end) =>
    let some view := state.sequences.find? (·.name == xs.getId.toString)
      | throwErrorAt xs "expected an aggregate circuit input"
    let values := view.fields.toArray.map fun (field, _) => Sum.inr field
    return some (id, values, body)
  | _ => return none

private def bindLedgerIteration (state : EntryEffects) (id : Ident) (item : Nat ⊕ String) :
    CommandElabM EntryEffects := do
  ensureFresh state.env id
  let name := id.getId.toString
  match item with
  | .inl index =>
    let term ← `(Noctium.Expr.native $(natTerm index))
    return {state with env := (name, .native, term) :: state.env}
  | .inr field =>
    let some (_, ty, term) := state.env.find? (·.1 == field)
      | throwErrorAt id "ledger loop requires a readable input field"
    let ordinal := (state.nominalUIntBindings.lookup field).join
    let nominal := (state.nominalFieldBindings.lookup field).join
    let trace := (state.addressTraces.lookup field).getD .raw
    return {state with
      env := (name, ty, term) :: state.env
      nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name ordinal
      nominalFieldBindings := (name, nominal) :: state.nominalFieldBindings
      contractRefBindings := bindContractRef state.contractRefBindings name (state.contractRefBindings.lookup field)
      traces := (name, trace) :: state.traces}

private def constructorStatementAction (source : Syntax) (term guard : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  match term with
  | `(Noctium.Effect.counterAdjust $name (([] : List Noctium.PathKey) : List Noctium.PathKey)
      Bool.false $amount) =>
    `(Noctium.ConstructorAction.counterIncrement
      (Noctium.ConstructorCounterIncrement.mk $name $amount $guard))
  | `(Noctium.Effect.writeMap $name $kt $vt $key $value) =>
    `(Noctium.ConstructorAction.mapInsert
      (Noctium.ConstructorOrderedMapInsert.mk $name (Noctium.PathKey.mk $kt $key) $vt $value $guard))
  | `(Noctium.Effect.merkleTreeInsertHashIndex $name $hash $index) => do
    let `(none) := guard |
      throwErrorAt source "conditional constructor Merkle inserts are unsupported"
    `(Noctium.ConstructorAction.merkleInsert $name $hash (some $index))
  | `(Noctium.Effect.merkleTreeInsertHash $name $hash) => do
    let `(none) := guard |
      throwErrorAt source "conditional constructor Merkle inserts are unsupported"
    `(Noctium.ConstructorAction.merkleInsert $name $hash none)
  | `(Noctium.Effect.counterAdjust $_ $_ Bool.true $_)
  | `(Noctium.Effect.counterRead $_ $_ $_)
  | `(Noctium.Effect.counterReset $_ $_)
  | `(Noctium.Effect.require $_)
  | `(Noctium.Effect.readCell $_ $_ $_)
  | `(Noctium.Effect.readMap $_ $_ $_ $_ $_)
  | `(Noctium.Effect.readMember $_ $_ $_ $_ $_)
  | `(Noctium.Effect.memberPath $_ $_ $_)
  | `(Noctium.Effect.removePath $_ $_)
  | `(Noctium.Effect.setInsert $_ $_)
  | `(Noctium.Effect.emptyMapPath $_ $_) =>
    `(Noctium.ConstructorAction.step $term $guard)
  | _ => throwErrorAt source "unsupported constructor operation"

private def elaborateCall (state : EntryEffects) (parent : Option (TSyntax `term))
    (statement : TSyntax `nlstatement) (destination : Option Ident) (path : Ident)
    (args : Array (TSyntax `nlexpr)) : CommandElabM EntryEffects := do
  if state.constructing then throwErrorAt statement "contract calls are forbidden in constructors"
  if state.rawClaim then throwErrorAt statement "cannot mix raw claims and typed calls"
  let .str (.str .anonymous target) operation := path.getId
    | throwErrorAt path "expected a typed target and method"
  let some interfaceName := state.contractRefBindings.lookup target
    | throwErrorAt path "call requires a typed contract reference"
  let some method := (← interfaceMethods interfaceName).find? (·.operation == operation)
    | throwErrorAt path s!"contract interface '{interfaceName}' has no entry '{operation}'"
  unless method.argumentViews.isEmpty do
    throwErrorAt statement "call requires scalar arguments. Use callCommitment for grouped arguments"
  let group := method.singleGroup?
  unless group.isSome || (method.resultViews.isEmpty && method.resultFields.length ≤ 1) do
    throwErrorAt statement "call requires one flat group of scalar or opaque fields, one scalar or unit. Use callCommitment for other layouts"
  unless method.argumentNominalFields.isEmpty && method.resultNominalFields.isEmpty do
    throwErrorAt statement "call does not support nominal Field values"
  unless args.size == method.argumentFields.length do
    throwErrorAt statement "call argument count does not match the interface"
  let span ← spanTerm statement
  let guard ← match parent with
    | none => `(none)
    | some condition => `(some $condition)
  let address ← checkedExpression state.env (← `(nlexpr| $(mkIdent (.mkSimple target)):ident)) (.bytes 32)
  let mut arguments := #[]
  for ((name, ty), source) in method.argumentFields.zip args.toList do
    let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
      source {type := ty, contractRef := method.argumentContractRefs.lookup name, nominalUInt := method.argumentNominalUInts.lookup name} state.nominalFieldBindings
    arguments := arguments.push (← `({name := $(stringTerm name), ty := $(← tyTerm ty), value := $value, span := $span : Noctium.Output}))
  let (opening, next) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal "noctium_opening_"
  let mut bound := {state with nextLocal := next, usedLocalNames := opening :: state.usedLocalNames}
  let mut results := #[]
  let mut wires := #[]
  if method.resultFields.isEmpty && destination.isSome then
    throwErrorAt statement s!"'{operation}' returns unit. Write 'call {path.getId}(arguments)' without let"
  if let some id := destination then
    ensureFresh state.env id
  for (name, ty) in method.resultFields do
    let some id := destination
      | throwErrorAt statement s!"bind the result with 'let receipt := call {path.getId}(arguments)'"
    let localName := if group.isSome then s!"{id.getId}.{name}" else id.getId.toString
    if group.isSome then ensureFresh bound.env (mkIdentFrom id (.mkSimple localName))
    let (wire, next) := chooseBranchLocalName bound.env bound.usedLocalNames bound.nextLocal "noctium_result_"
    results := results.push (← `(($(stringTerm name), $(← tyTerm ty))))
    wires := wires.push (stringTerm wire)
    let env ← addReferenceAs bound.env localName wire ty
    let answers := if mentionsValue state.callerValues address then
        env.filterMap fun (name, _, value) => if name == localName then some value else none
      else []
    bound := {bound with
      env
      callerValues := answers ++ bound.callerValues
      nextLocal := next
      usedLocalNames := wire :: bound.usedLocalNames
      contractRefBindings := bindContractRef bound.contractRefBindings localName (method.resultContractRefs.lookup name)
      nominalUIntBindings := bindCircuitNominal bound.nominalUIntBindings localName (method.resultNominalUInts.lookup name)}
  let resultNominals ← method.resultNominalUInts.toArray.mapM fun (field, nominal) =>
    `(($(stringTerm field), $(stringTerm nominal.name)))
  let resultGroup ← match group with
    | some name => `(some $(stringTerm name))
    | none => `(none)
  let site ← `({
    span := $span, index := $(natTerm state.terms.size), guard := $guard,
    target := $address, interfaceName := $(stringTerm interfaceName.toString),
    method := $(stringTerm operation), arguments := [$arguments,*], results := [$results,*],
    resultGroup := $resultGroup, resultNominals := [$resultNominals,*],
    opening := $(stringTerm opening), wires := [$wires,*] : Noctium.CallContinuation})
  return {(bound.pushEffect span guard (← `(Noctium.CallContinuation.claim $site))) with sites := state.sites.push site}

private partial def elaborateStatements (schema : List (String × StateKind))
    (parent : Option (TSyntax `term)) (depth : Nat)
    (statements : Array (TSyntax `nlstatement)) (initial : EntryEffects)
    (functions : List LedgerFunction) :
    CommandElabM EntryEffects := do
  let mut state := initial
  for statement in statements do
    if let some (id, values, body) ← ledgerLoop? state statement then
      let empty := values.isEmpty
      let values := if empty then #[Sum.inl 0] else values
      for value in values do
        if state.iterations ≥ ({} : Helpers.Limits).maxSourceNodes then
          throwErrorAt statement "ledger iteration budget exceeded"
        let scope ← bindLedgerIteration state id value
        let after ← elaborateStatements schema parent (depth + 1) body
          {scope with iterations := scope.iterations + 1} functions
        unless after.coins.map Prod.fst == state.coins.map Prod.fst do
          throwErrorAt statement "a ledger loop cannot introduce a coin binding"
        if empty then state := {state with iterations := after.iterations}
        else
          state := {after with
            env := state.env
            nominalUIntBindings := state.nominalUIntBindings
            nominalFieldBindings := state.nominalFieldBindings
            contractRefBindings := state.contractRefBindings
            traces := state.traces
            optionalRecordHeads := state.optionalRecordHeads}
      continue
    match statement with
    | `(nlstatement| let $id:ident := call $path:ident($args:nlexpr,*)) =>
      state ← elaborateCall state parent statement (some id) path args.getElems
    | `(nlstatement| $word:ident $path:ident ($args:nlexpr,*)) =>
      unless word.getId == `call do throwErrorAt word "expected call"
      state ← elaborateCall state parent statement none path args.getElems
    | `(nlstatement| let $id:ident := $value:nlexpr) =>
      if state.constructing && hasPartialScalar value then
        throwErrorAt value "a constructor local requires a total expression"
      state ← bindLedgerLocal state parent id value
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions value.raw).toArray}
    | `(nlstatement| $id:ident($args:ident,*)) =>
      let some fn := functions.find? (·.name == id.getId)
        | throwErrorAt id "unknown ledger function"
      unless args.getElems.size == fn.parameters.length do
        throwErrorAt id "ledger function argument count mismatch"
      let mut bindings := []
      let mut traces := []
      for ((param, ty), arg) in fn.parameters.zip args.getElems.toList do
        let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
          (← `(nlexpr| $arg:ident)) ty state.nominalFieldBindings
        bindings := (param, ty.type, value) :: bindings
        traces := (param, (state.addressTraces.lookup arg.getId.toString).getD .raw) :: traces
      let after ← elaborateStatements schema parent (depth + 1) fn.body {state with
        env := bindings
        sequences := []
        nominalUIntBindings := fn.parameters.map fun (n, ty) => (n, ty.nominalUInt)
        nominalFieldBindings := fn.parameters.map fun (n, ty) => (n, ty.nominalField)
        contractRefBindings := []
        traces
        optionalRecordHeads := []} []
      state := {after with
        env := state.env
        sequences := state.sequences
        nominalUIntBindings := state.nominalUIntBindings
        nominalFieldBindings := state.nominalFieldBindings
        contractRefBindings := state.contractRefBindings
        traces := state.traces
        optionalRecordHeads := state.optionalRecordHeads}
    | `(nlstatement| $effect:nleffect) =>
      if hasCircuitNominalFieldReference state.nominalFieldBindings effect.raw &&
          !hasOnlyCheckedNominalFieldPosition schema state effect then
        throwErrorAt effect "nominal Field effects require a direct scalar Cell write"
      let before := state.terms.size
      state ← elaborateEntryEffect schema parent depth state effect
      if state.constructing then
        unless state.terms.size == before + 1 do throwErrorAt effect "unsupported constructor operation"
        let action ← constructorStatementAction effect state.terms.back! state.guards.back!
        state := {state with terms := state.terms.pop.push action}
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions effect.raw).toArray}
    | `(nlstatement| if $condition:nlexpr then { $thenStatements:nlstatement* }
        else { $elseStatements:nlstatement* }) => do
      state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions condition.raw).toArray}
      let present? := match condition with
        | `(nlexpr| $id:ident) => some id.getId.toString
        | _ => none
      let condition ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings condition
        {type := .bool} state.nominalFieldBindings
      let parentExpression ← match parent with
        | some expression => pure expression
        | none => `(Noctium.Expr.bool Bool.true)
      let thenPath : Option (TSyntax `term) := some (←
        `(Noctium.Backend.Impact.activityGuardWithin
          $parentExpression $condition))
      let negated ← `(Noctium.Expr.eq $condition (Noctium.Expr.bool Bool.false))
      let elsePath : Option (TSyntax `term) := some (←
        `(Noctium.Backend.Impact.activityGuardWithin
          $parentExpression $negated))
      let branchEnv := state.env
      let branchNominalUIntBindings := state.nominalUIntBindings
      let branchNominalFieldBindings := state.nominalFieldBindings
      let branchContractRefs := state.contractRefBindings
      let branchTraces := state.traces
      let branchOptionalRecordHeads := state.optionalRecordHeads
      let branchCoins := state.coins
      let branchPresent := state.presentCoins
      let branchUnused := state.unusedCoins
      let checkArm := fun (after : EntryEffects) => unusedCoinError
        (after.unusedCoins.filter fun name => (branchCoins.lookup name.getId.toString).isNone)
      let afterThen ← elaborateStatements schema thenPath (depth + 1) thenStatements
        {state with presentCoins := present?.toList ++ branchPresent} functions
      checkArm afterThen
      let notHere := branchUnused.filter fun name =>
        ((branchCoins.lookup name.getId.toString).bind (·.condition)).isSome &&
          ((branchCoins.lookup name.getId.toString).bind (·.condition)) == present?
      let afterElse ← elaborateStatements schema elsePath (depth + 1) elseStatements
        {afterThen with
          coins := branchCoins
          presentCoins := branchPresent
          unusedCoins := branchUnused.filter fun name => !notHere.any (·.getId == name.getId)
          env := branchEnv
          nominalUIntBindings := branchNominalUIntBindings
          nominalFieldBindings := branchNominalFieldBindings
          contractRefBindings := branchContractRefs
          traces := branchTraces
          optionalRecordHeads := branchOptionalRecordHeads} functions
      checkArm afterElse
      let joinedCoins := branchCoins.map fun (name, coin) =>
        let arms := [afterThen, afterElse].filterMap (·.coins.lookup name)
        (name, {coin with
          beforeCheckpoint := arms.any (·.beforeCheckpoint)
          discarded := arms.any (·.discarded)})
      state := {afterElse with
        coins := joinedCoins
        presentCoins := branchPresent
        unusedCoins := branchUnused.filter fun name =>
          (afterThen.unusedCoins ++ afterElse.unusedCoins).any (·.getId == name.getId)
        env := branchEnv
        nominalUIntBindings := branchNominalUIntBindings
        nominalFieldBindings := branchNominalFieldBindings
        contractRefBindings := branchContractRefs
        traces := branchTraces
        optionalRecordHeads := branchOptionalRecordHeads}
    | _ => throwErrorAt statement "unsupported Noctium state statement"
  pure state

private def maybeReturnBinding (environment : Bindings) (name : String) :
    Option (Ty × TSyntax `term) := do
  let (_, ty, expression) ← environment.find? (fun binding => binding.1 == name)
  pure (ty, expression)

private def sourceSpanValueTerm (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  `({ file := $(stringTerm span.file), line := $(natTerm span.line),
      column := $(natTerm span.column) : Noctium.SourceSpan })

private def maybeCompositeTypeTerm (type : Types.CompositeType) : CommandElabM (TSyntax `term) := do
  match type with
  | .scalar ty => `(Noctium.Types.CompositeType.scalar $(← tyTerm ty))
  | .structure id => `(Noctium.Types.CompositeType.structure $(stringTerm id))
  | .bytes length => `(Noctium.Types.CompositeType.bytes $(natTerm length))
  | _ => throwError "returnMaybe nested records only support scalar leaves, fixed bytes, and named structs"

private def returnMaybeListFieldTySupported : Ty → _root_.Bool
  | .native => _root_.Bool.true
  | .bool => _root_.Bool.true
  | .uint _ => _root_.Bool.true
  | _ => _root_.Bool.false

private def flatMaybeRecordId (head : OptionalRecordHead) : Option String := do
  let .structure typeId := head.type | none
  let declaration ← head.environment.structures.find? (·.id == typeId)
  guard (!declaration.fields.isEmpty)
  let fields := head.fieldPaths.map fun (_, name, ty) => (name, ty)
  guard (!fields.isEmpty)
  guard (fields.all fun (_, ty) => returnMaybeListFieldTySupported ty)
  guard (head.fields == fields)
  pure typeId

private def maybeRecordTypeId (contractName recordId : String) : CommandElabM String := do
  let recordName := (recordId.splitOn ".").getLast!
  let typeId := s!"{contractName}.Maybe{recordName}"
  unless Types.validDeclId typeId do
    throwError "generated record Maybe type id is invalid"
  pure typeId

private def recordMaybeEnvironment (environment : Types.CompositeEnv) (recordId typeId : String)
    (span : SourceSpan) : CommandElabM (TSyntax `term) := do
  unless environment.structures.any (·.id == recordId) do
    throwError s!"List record declaration '{recordId}' is missing"
  let expectedFields : List (String × Types.CompositeType) := [
    ("is_some", .scalar .bool),
    ("value", .structure recordId)
  ]
  if environment.enumerations.any (·.id == typeId) then
    throwError s!"generated record Maybe type id '{typeId}' collides with an enum"
  if environment.structures.any (·.id == typeId) then
    throwError s!"generated record Maybe type id '{typeId}' collides with another structure"
  let sourceStructures ← environment.structures.toArray.mapM fun declaration => do
    let sourceFields ← declaration.fields.toArray.mapM fun field => do
      let name := stringTerm field.name
      let fieldType ← maybeCompositeTypeTerm field.type
      let fieldSpan ← sourceSpanValueTerm field.span
      `(Noctium.Types.Field.mk $name $fieldType $fieldSpan)
    let id := stringTerm declaration.id
    let declarationSpan ← sourceSpanValueTerm declaration.span
    `(Noctium.Types.StructDecl.mk $id [$sourceFields,*] $declarationSpan)
  let generated : Types.StructDecl := {
    id := typeId
    fields := expectedFields.map fun (name, type) => {name, type, span}
    span
  }
  let extended : Types.CompositeEnv := {
    environment with structures := environment.structures ++ [generated]
  }
  match Types.compileType extended (.structure typeId) with
    | .ok _ => pure ()
    | .error diagnostic => throwError diagnostic.message
  let typeIdTerm := stringTerm typeId
  let recordIdTerm := stringTerm recordId
  let isSomeName := stringTerm "is_some"
  let isSomeType ← `(Noctium.Types.CompositeType.scalar $(← tyTerm .bool))
  let isSomeSpan ← sourceSpanValueTerm span
  let isSomeField ← `(Noctium.Types.Field.mk $isSomeName $isSomeType $isSomeSpan)
  let valueName := stringTerm "value"
  let valueType ← `(Noctium.Types.CompositeType.structure $recordIdTerm)
  let valueSpan ← sourceSpanValueTerm span
  let valueField ← `(Noctium.Types.Field.mk $valueName $valueType $valueSpan)
  let generatedSpan ← sourceSpanValueTerm span
  let generatedTerm ← `(Noctium.Types.StructDecl.mk $typeIdTerm [$isSomeField, $valueField] $generatedSpan)
  let allStructures := sourceStructures.push generatedTerm
  let term ← `(Noctium.Types.CompositeEnv.mk [$allStructures,*]
    ([] : List Noctium.Types.EnumDecl))
  pure term

private def elaborateRecordMaybeReturn (contractName : String) (label : TSyntax `ident)
    (presentExpression : TSyntax `term)
    (statement : TSyntax `nlreturn) (state : EntryEffects) (head : OptionalRecordHead) :
    CommandElabM EntryEffects := do
  let some recordId := flatMaybeRecordId head
    | throwErrorAt statement
      "returnMaybe record payload must be a checked Native, Bool, or UInt List record"
  let labelName := label.getId.toString
  let typeId ← maybeRecordTypeId contractName recordId
  let compositeType ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
  let span ← spanTerm statement
  let file ← getFileName
  let fileMap ← getFileMap
  let position := fileMap.toPosition (statement.raw.getPos?.getD 0)
  let spanValue : SourceSpan := {
    file
    line := position.line
    column := position.column + 1
  }
  let environmentTerm ←
    recordMaybeEnvironment head.environment recordId typeId spanValue
  let isSomeReturnName := s!"{labelName}_is_some"
  let valueReturnNames := head.fieldPaths.map fun (_, field, _) => s!"{labelName}_value_{field}"
  let physicalNames := isSomeReturnName :: valueReturnNames
  let physicalNameTerms := physicalNames.toArray.map stringTerm
  for returnName in physicalNames do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isSomeReturn ← `(Noctium.Output.mk $(stringTerm isSomeReturnName) Noctium.Ty.native
    (Noctium.Expr.cast Noctium.Ty.native $presentExpression) $span)
  let mut returnTerms := #[isSomeReturn]
  for ((_, fieldName, fieldTy), returnName) in head.fieldPaths.zip valueReturnNames do
    let bindingName := s!"{head.recordName}_{fieldName}"
    let expectedNominalUInt := head.nominalUIntFields.lookup fieldName
    let actualNominalUInt := (state.nominalUIntBindings.lookup bindingName).join
    unless actualNominalUInt == expectedNominalUInt do
      throwErrorAt statement
        s!"returnMaybe record field '{bindingName}' does not match its declared nominal UInt identity"
    let some (bindingTy, fieldExpression) := maybeReturnBinding state.env bindingName
      | throwErrorAt statement s!"returnMaybe record field '{bindingName}' is not a typed binding"
    unless bindingTy == fieldTy do
      throwErrorAt statement s!"returnMaybe record field '{bindingName}' has the wrong type"
    -- Keep the physical ledger ABI Native. The logical return view restores the
    -- checked Bool or UInt field type for host reconstruction.
    let canonicalField ← if fieldTy == .native then pure fieldExpression else
      `(Noctium.Expr.cast Noctium.Ty.native $fieldExpression)
    let fieldReturn ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native
      $canonicalField $span)
    returnTerms := returnTerms.push fieldReturn
  let orderedNominalUIntFields := head.fieldPaths.filterMap fun (fieldPath, fieldName, _) =>
    (head.nominalUIntFields.lookup fieldName).map fun nominalUInt => (fieldPath, nominalUInt)
  let nominalUIntFieldTerms ← orderedNominalUIntFields.toArray.mapM fun (fieldPath, nominalUInt) => do
    let name := stringTerm nominalUInt.name
    let maximum := natTerm nominalUInt.maximum
    let nominalUIntTerm ← `({name := $name, maximum := $maximum : Noctium.NominalUIntType})
    let path := (#[(stringTerm "value")] ++ fieldPath.toArray.map stringTerm)
    `(Noctium.NominalUIntReturnField.mk [$path,*] $nominalUIntTerm)
  let view ← `({
    name := $(stringTerm labelName)
    environment := $environmentTerm
    type := $compositeType
    fields := [$physicalNameTerms,*]
    nominalUIntFields := [$nominalUIntFieldTerms,*]
    : Noctium.ReturnView })
  pure {state with
    returns := state.returns ++ returnTerms
    returnViews := state.returnViews.push view
  }

private def elaborateMaybeReturn (contractName : String) (label : TSyntax `ident)
    (presentName payloadName : TSyntax `ident) (statement : TSyntax `nlreturn)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let labelName := label.getId.toString
  let presentBindingName := presentName.getId.toString
  let payloadBindingName := payloadName.getId.toString
  let some (.bool, presentExpression) := maybeReturnBinding state.env presentBindingName
    | throwErrorAt presentName "returnMaybe tag must reference a Bool binding"
  if let some head := state.optionalRecordHeads.find? fun candidate =>
      candidate.presentName == presentBindingName && candidate.recordName == payloadBindingName then
    return ← elaborateRecordMaybeReturn contractName label presentExpression
      statement state head
  let some (payloadType, payloadExpression) := maybeReturnBinding state.env payloadBindingName
    | throwErrorAt payloadName "returnMaybe payload must reference a scalar binding"
  let zeroWidthBytes := payloadType == .bytes 0
  let typedPayload : Option (String × Types.CompositeType) := match payloadType with
    | .bytes 0 => some ("MaybeBytes0", .bytes 0)
    | .bytes length => some (s!"MaybeBytes{length}", .bytes length)
    | .opaqueBytes => some ("MaybeOpaqueBytes", .scalar .opaqueBytes)
    | .opaqueString => some ("MaybeOpaqueString", .scalar .opaqueString)
    | .jubjubScalar => some ("MaybeJubjubScalar", .scalar .jubjubScalar)
    | .jubjubPoint => some ("MaybeJubjubPoint", .scalar .jubjubPoint)
    | .foreign kind =>
      some (s!"Maybe{kind.sourceName}", .scalar (.foreign kind))
    | _ => none
  let typeId ← match typedPayload with
  | some (suffix, _) => do
      let id := s!"{contractName}.{suffix}"
      unless Types.validDeclId id do
        throwErrorAt statement "generated Maybe type id is invalid"
      pure id
  | none =>
    match Noctium.Types.Maybe.scalarTypeId contractName payloadType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let typeIdTerm := stringTerm typeId
  let span ← spanTerm statement
  let fieldTypes ← match typedPayload with
    | some (_, type) => pure [("is_some", Types.CompositeType.scalar .bool), ("value", type)]
    | none => do
      let fields ← match Noctium.Types.Maybe.scalarFieldTypes payloadType with
        | .ok value => pure value
        | .error message => throwErrorAt statement message
      pure (fields.map fun (name, ty) => (name, Types.CompositeType.scalar ty))
  let mut fieldTerms := #[]
  for (fieldName, fieldType) in fieldTypes do
    let fieldNameTerm := stringTerm fieldName
    let fieldTypeTerm ← maybeCompositeTypeTerm fieldType
    fieldTerms := fieldTerms.push (← `({ name := $fieldNameTerm, type := $fieldTypeTerm, span := $span : Noctium.Types.Field }))
  let structureTerm ← `({ id := $typeIdTerm, fields := [$fieldTerms,*], span := $span : Noctium.Types.StructDecl })
  let environmentTerm ← `({ structures := [$structureTerm] : Noctium.Types.CompositeEnv })
  let environment : Types.CompositeEnv := {
    structures := [{id := typeId, fields := fieldTypes.map fun (name, type) => {name, type, span := {}}}]
  }
  match Types.compileType environment (.structure typeId) with
  | .ok _ => pure ()
  | .error diagnostic => throwErrorAt statement diagnostic.message
  -- Bytes0 has one typed value and no payload lanes. Keep its output so its
  -- expression assertions survive, while the logical return view maps only
  -- the Bool tag to a physical return field.
  let canonicalPayload ← if zeroWidthBytes || payloadType.isJubjub then
      pure payloadExpression
    else do
    let payloadDefault ← match payloadType with
      | .native => `(Noctium.Expr.native 0)
      | .bool => `(Noctium.Expr.bool Bool.false)
      | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) 0)
      | .bytes length => do
        if length > maxByteLiteralLength then
          throwErrorAt statement "byte default exceeds the materialization budget"
        let zeros ← natListTerm (List.replicate length 0)
        `(Noctium.Expr.bytesLiteral $(natTerm length) $zeros)
      | .opaqueBytes => `(Noctium.Expr.opaqueBytesEmpty)
      | .opaqueString => `(Noctium.Expr.opaqueStringEmpty)
      | .foreign kind => do
        let curve ← foreignCurveTerm kind.curve
        match kind with
        | .base _ => `(Noctium.Expr.foreignBase $curve 0)
        | .scalar _ => `(Noctium.Expr.foreignScalar $curve 0)
        | .point _ => `(Noctium.Expr.foreignIdentity $curve)
      | _ => throwErrorAt statement "returnMaybe payload must be a scalar"
    `(Noctium.Expr.select $presentExpression $payloadExpression $payloadDefault)
  let isSomeReturnName := s!"{labelName}_is_some"
  let payloadReturnName := s!"{labelName}_value"
  let jubjubPointReturnNames := if payloadType == .jubjubPoint then
      [s!"{payloadReturnName}_x", s!"{payloadReturnName}_y"]
    else []
  let curveReturnNames := match payloadType with
    | .jubjubScalar => [payloadReturnName]
    | .jubjubPoint => jubjubPointReturnNames
    | .foreign kind =>
      let suffixes := match kind with
        | .base _ | .scalar _ => ["low", "high"]
        | .point _ => ["x_low", "x_high", "y_low", "y_high", "identity"]
      (suffixes.take kind.encodedFieldCount).map fun suffix => s!"{payloadReturnName}_{suffix}"
    | _ => []
  let legacyPhysicalReturnNames := if zeroWidthBytes then [isSomeReturnName]
    else [isSomeReturnName, payloadReturnName]
  let packedByteLength := match payloadType with
    | .bytes length => if length > 0 then some length else none
    | _ => none
  let packedByteReturnNames : Option (List String) := packedByteLength.map fun length =>
    (List.range ((length + 30) / 31)).map fun index => s!"{payloadReturnName}_chunk_{index}"
  let physicalReturnNames := if !curveReturnNames.isEmpty then
      isSomeReturnName :: curveReturnNames
    else match packedByteReturnNames with
      | some names => isSomeReturnName :: names
      | none => legacyPhysicalReturnNames
  let collisionReturnNames := if !curveReturnNames.isEmpty then
      isSomeReturnName :: curveReturnNames
    else match packedByteReturnNames with
      | some names => isSomeReturnName :: names
      | none => [isSomeReturnName, payloadReturnName]
  for returnName in collisionReturnNames do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isSomeReturn ← `({ name := $(stringTerm isSomeReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $presentExpression), span := $span : Noctium.Output })
  let mut returnTerms := #[isSomeReturn]
  if payloadType == .jubjubScalar then
    let nativePayload ← `(Noctium.Expr.jubjubScalarToNative $payloadExpression)
    let zero ← `(Noctium.Expr.native 0)
    let canonicalNative ← `(Noctium.Expr.select $presentExpression $nativePayload $zero)
    let payloadReturn ← `(Noctium.Output.mk $(stringTerm payloadReturnName) Noctium.Ty.native $canonicalNative $span)
    returnTerms := returnTerms.push payloadReturn
  else if payloadType == .jubjubPoint then
    let x ← `(Noctium.Expr.jubjubCoordinate $payloadExpression 0)
    let y ← `(Noctium.Expr.jubjubCoordinate $payloadExpression 1)
    let xZero ← `(Noctium.Expr.native 0)
    let yIdentity ← `(Noctium.Expr.native 1)
    let canonicalX ← `(Noctium.Expr.select $presentExpression $x $xZero)
    let canonicalY ← `(Noctium.Expr.select $presentExpression $y $yIdentity)
    let xName := stringTerm (jubjubPointReturnNames[0]!)
    let yName := stringTerm (jubjubPointReturnNames[1]!)
    let xReturn ← `(Noctium.Output.mk $xName Noctium.Ty.native $canonicalX $span)
    let yReturn ← `(Noctium.Output.mk $yName Noctium.Ty.native $canonicalY $span)
    returnTerms := returnTerms.push xReturn |>.push yReturn
  else if let .foreign kind := payloadType then
    let kindTerm ← foreignKindTerm kind
    for (returnName, index) in curveReturnNames.zipIdx do
      let value ← `(Noctium.Expr.foreignEncodedField
        (kind := $kindTerm)
        $canonicalPayload $(natTerm index))
      let foreignReturn ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native $value $span)
      returnTerms := returnTerms.push foreignReturn
  else
    for (returnName, index) in (packedByteReturnNames.getD []).zipIdx do
      let chunk ← `(Noctium.Output.mk $(stringTerm returnName) Noctium.Ty.native
        (Noctium.Expr.bytesField $canonicalPayload $(natTerm index)) $span)
      returnTerms := returnTerms.push chunk
  if packedByteReturnNames.isNone && curveReturnNames.isEmpty then
    let payloadReturn ← if typedPayload.isSome then
        `({ name := $(stringTerm payloadReturnName), ty := $(← tyTerm payloadType), value := $canonicalPayload, span := $span : Noctium.Output })
      else
        `({ name := $(stringTerm payloadReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalPayload), span := $span : Noctium.Output })
    returnTerms := returnTerms.push payloadReturn
  let compositeType ← `(Noctium.Types.CompositeType.structure $typeIdTerm)
  let physicalReturnNameTerms := physicalReturnNames.toArray.map stringTerm
  let packedByteFieldListTerm ← match packedByteLength, packedByteReturnNames with
    | some length, some names => do
      let fieldNameTerms := names.map stringTerm
      let fieldNames ← stringListTerm fieldNameTerms
      let chunkWidths ← natListTerm ((List.range ((length + 30) / 31)).reverse.map
        fun index => Noctium.bytesChunkWidth length index)
      let packedField ← `(Noctium.PackedBytesReturnField.mk 1 $(natTerm length) $fieldNames $chunkWidths)
      `([$packedField])
    | _, _ => `(([] : List Noctium.PackedBytesReturnField))
  let view ← `({ name := $(stringTerm labelName), environment := $environmentTerm, type := $compositeType, fields := [$physicalReturnNameTerms,*], packedBytesFields := $packedByteFieldListTerm : Noctium.ReturnView })
  pure {state with
    returns := state.returns ++ returnTerms.toList
    returnViews := state.returnViews.push view}

private def scalarDefault (payloadType : Ty) : CommandElabM (TSyntax `term) := do
  match payloadType with
  | .native => `(Noctium.Expr.native 0)
  | .bool => `(Noctium.Expr.bool Bool.false)
  | .uint maximum => `(Noctium.Expr.uint $(natTerm maximum) 0)
  | _ => throwError "scalar tagged return payload must be Native, Bool, or UInt"

private def elaborateEitherReturn (contractName : String) (label : TSyntax `ident)
    (isLeftName leftName rightName : TSyntax `ident) (statement : TSyntax `nlreturn)
    (state : EntryEffects) : CommandElabM EntryEffects := do
  let labelName := label.getId.toString
  let isLeftBindingName := isLeftName.getId.toString
  let leftBindingName := leftName.getId.toString
  let rightBindingName := rightName.getId.toString
  let some (.bool, isLeftExpression) := maybeReturnBinding state.env isLeftBindingName
    | throwErrorAt isLeftName "returnEither tag must reference a Bool binding"
  let some (leftType, leftExpression) := maybeReturnBinding state.env leftBindingName
    | throwErrorAt leftName "returnEither left value must reference a scalar binding"
  let some (rightType, rightExpression) := maybeReturnBinding state.env rightBindingName
    | throwErrorAt rightName "returnEither right value must reference a scalar binding"
  let typeId ← match Noctium.Types.Either.scalarTypeId contractName leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let _environment ← match Noctium.Types.Either.scalarEnvironment typeId leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let fieldTypes ← match Noctium.Types.Either.scalarFieldTypes leftType rightType with
    | .ok value => pure value
    | .error message => throwErrorAt statement message
  let typeIdTerm := stringTerm typeId
  let span ← spanTerm statement
  let mut fieldTerms := #[]
  for (fieldName, fieldTy) in fieldTypes do
    let fieldNameTerm := stringTerm fieldName
    let fieldType ← `(Noctium.Types.CompositeType.scalar $(← tyTerm fieldTy))
    fieldTerms := fieldTerms.push (← `({ name := $fieldNameTerm, type := $fieldType, span := $span : Noctium.Types.Field }))
  let structureTerm ← `({ id := $typeIdTerm, fields := [$fieldTerms,*], span := $span : Noctium.Types.StructDecl })
  let environmentTerm ← `({ structures := [$structureTerm] : Noctium.Types.CompositeEnv })
  let leftDefault ← scalarDefault leftType
  let rightDefault ← scalarDefault rightType
  let canonicalLeft ← `(Noctium.Expr.select $isLeftExpression $leftExpression $leftDefault)
  let canonicalRight ← `(Noctium.Expr.select $isLeftExpression $rightDefault $rightExpression)
  let isLeftReturnName := s!"{labelName}_is_left"
  let leftReturnName := s!"{labelName}_left"
  let rightReturnName := s!"{labelName}_right"
  for returnName in [isLeftReturnName, leftReturnName, rightReturnName] do
    if state.env.any (fun binding => binding.1 == returnName) then
      throwErrorAt label s!"structured return field '{returnName}' collides with an input or read binding"
  let isLeftReturn ← `({ name := $(stringTerm isLeftReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $isLeftExpression), span := $span : Noctium.Output })
  let leftReturn ← `({ name := $(stringTerm leftReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalLeft), span := $span : Noctium.Output })
  let rightReturn ← `({ name := $(stringTerm rightReturnName), ty := Noctium.Ty.native, value := (Noctium.Expr.cast Noctium.Ty.native $canonicalRight), span := $span : Noctium.Output })
  let compositeType ← `(Noctium.Types.CompositeType.structure $typeIdTerm)
  let view ← `({ name := $(stringTerm labelName), environment := $environmentTerm, type := $compositeType, fields := [$(stringTerm isLeftReturnName), $(stringTerm leftReturnName), $(stringTerm rightReturnName)] : Noctium.ReturnView })
  pure {state with
    returns := state.returns.push isLeftReturn |>.push leftReturn |>.push rightReturn
    returnViews := state.returnViews.push view}

private def returnCoin (state : EntryEffects) (label : TSyntax `ident) (span : TSyntax `term)
    (binding : CoinBinding) : CommandElabM EntryEffects := do
  let name := label.getId.toString
  if binding.discarded && binding.ownWhen.isNone then
    throwErrorAt label "coin '{name}' was discarded"
  let field := fun (part : String) => do
    let some (_, _, value) := state.env.find? (·.1 == s!"{name}_{part}")
      | throwErrorAt label "coin '{name}' is not in scope"
    pure value
  let coin : ShieldedCoinTerms := ⟨← field "nonce", ← field "color", ← field "value", .raw, .raw,
    .raw⟩
  let present ← binding.present.mapM fun present => do
    let some (_, _, value) := state.env.find? (·.1 == present)
      | throwErrorAt label "coin '{name}' is not in scope"
    pure value
  let state := if binding.ownWhen.isSome then state else state.dropUnused name
  shieldedReturn state label span coin present

private def elaborateReturns (contractName : String) (statements : Array (TSyntax `nlreturn))
    (info : CircuitInfo) (initial : EntryEffects)
    (allowNominalField : _root_.Bool := _root_.Bool.false) : CommandElabM EntryEffects := do
  let mut state := initial
  let mut labels : List String := []
  for statement in statements do
    state := {state with diagnostics := state.diagnostics ++ (← sourceAssertions statement.raw).toArray}
    match statement with
    | `(nlreturn| returnMaybe $label:ident as ($present:ident, $payload:ident)) => do
      if state.nominalFieldBindings.any (·.2.isSome) then
        throwErrorAt label "nominal Field values are only supported in scalar contract returns"
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      state ← elaborateMaybeReturn contractName label present payload statement state
      labels := labelName :: labels
    | `(nlreturn| returnEither $label:ident as ($isLeft:ident, $left:ident, $right:ident)) => do
      if state.nominalFieldBindings.any (·.2.isSome) then
        throwErrorAt label "nominal Field values are only supported in scalar contract returns"
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      state ← elaborateEitherReturn contractName label isLeft left right statement state
      labels := labelName :: labels
    | `(nlreturn| return $label:ident : $returnTy:nltype := $value:nlexpr) => do
      let labelName := label.getId.toString
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      labels := labelName :: labels
      let sourceType ← readCircuitSourceType returnTy allowNominalField _root_.Bool.true
      let ty := sourceType.type
      let value ← checkedSourceValue state.env state.nominalUIntBindings state.contractRefBindings
        value sourceType state.nominalFieldBindings
      let span ← spanTerm statement
      state := {state with
        returns := state.returns.push (← `({
        name := $(stringTerm labelName), ty := $(← tyTerm ty), value := $value,
        span := $span : Noctium.Output }))
        returnContractRefs := match sourceType.contractRef with
          | some interface => state.returnContractRefs ++ [(labelName, interface)]
          | none => state.returnContractRefs
        returnNominalUInts := match sourceType.nominalUInt with
          | some nominalUInt => state.returnNominalUInts ++ [(labelName, nominalUInt)]
          | none => state.returnNominalUInts
        returnNominalFields := match sourceType.nominalField with
          | some nominalField => state.returnNominalFields ++ [(labelName, nominalField)]
          | none => state.returnNominalFields
      }
    | `(nlreturn| return $label:ident) => do
      let labelName := label.getId.toString
      if let some binding := state.coins.lookup labelName then
        if labels.contains labelName then
          throwErrorAt label "duplicate entry return label '{labelName}'"
        if info.aggregateOutputs.any (·.1 == labelName) then
          throwErrorAt label "'{labelName}' is both a coin and a circuit output. Rename one"
        labels := labelName :: labels
        state ← returnCoin state label (← spanTerm statement) binding
        continue
      let some (_, schema, sourceFields) := info.aggregateOutputs.find? (·.1 == labelName)
        | throwErrorAt label "unknown aggregate circuit output '{labelName}'"
      if sourceFields.any fun field => info.nominalFieldOutputs.any (·.1 == field) then
        throwErrorAt label "aggregate contract returns do not retain nominal Field output identity"
      if labels.contains labelName then
        throwErrorAt label "duplicate entry return label '{labelName}'"
      if state.env.any (fun binding => binding.1 == labelName) then
        throwErrorAt label "entry return label '{labelName}' collides with an input or read binding"
      labels := labelName :: labels
      let span ← spanTerm statement
      let mut fields := #[]
      for name in sourceFields do
        let some outputType := info.outputs.lookup name
          | throwErrorAt label "aggregate return field has no circuit output"
        unless outputType == .native || outputType == .opaqueBytes || outputType == .opaqueString do
          throwErrorAt label "aggregate return requires Native or opaque fields"
        let outputTypeTerm ← tyTerm outputType
        let (physical, nextLocal) := chooseBranchLocalName state.env state.usedLocalNames state.nextLocal
        let field := stringTerm physical
        let returnTerm ← `({
          name := $field
          ty := $outputTypeTerm
          value := @Noctium.Expr.ref $outputTypeTerm $(stringTerm name)
          span := $span : Noctium.Output })
        state := {
          state with
          nextLocal
          usedLocalNames := physical :: state.usedLocalNames
          returns := state.returns.push returnTerm
        }
        fields := fields.push field
      let view ← `({ $(mkIdent schema) with fields := [$fields,*] : Noctium.ReturnView })
      state := {state with returnViews := state.returnViews.push view}
    | _ => throwErrorAt statement "unsupported Noctium entry return"
  pure state

private partial def readMerkleCompositeField (rootId path : String)
    (field : TSyntax `nlmerkleafield) :
    CommandElabM (Types.Field × List Types.StructDecl × List (String × Ty)) := do
  match field with
  | `(nlmerkleafield| $fieldName:ident : $fieldType:nltype) => do
    let name := fieldName.getId.toString
    let ty ← readTy fieldType
    let compositeType := match ty with
      | .bytes length => Types.CompositeType.bytes length
      | _ => Types.CompositeType.scalar ty
    let leafName := if path.isEmpty then name else path ++ "." ++ name
    pure ({name, type := compositeType}, [], [(leafName, ty)])
  | `(nlmerkleafield| $fieldName:ident : struct $recordName:ident { $fields:nlmerkleafield* }) => do
    let name := fieldName.getId.toString
    let fieldPath := if path.isEmpty then name else path ++ "." ++ name
    let nestedId := rootId ++ "." ++ fieldPath ++ "." ++ recordName.getId.toString
    let mut nestedFields : Array Types.Field := #[]
    let mut nestedDeclarations : Array Types.StructDecl := #[]
    let mut leafFields : Array (String × Ty) := #[]
    for nestedField in fields do
      let (layoutField, declarations, leaves) ←
        readMerkleCompositeField rootId fieldPath nestedField
      nestedFields := nestedFields.push layoutField
      for declaration in declarations do
        nestedDeclarations := nestedDeclarations.push declaration
      for leaf in leaves do
        leafFields := leafFields.push leaf
    let declaration : Types.StructDecl := {
      id := nestedId
      fields := nestedFields.toList
    }
    let parent : Types.Field := {name, type := .structure nestedId}
    pure (parent, declaration :: nestedDeclarations.toList, leafFields.toList)
  | _ => throwErrorAt field "expected a scalar or nested struct MerkleTree field"

private partial def elaborateTypedLedgerFields (parentId pathPrefix : String)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax)
    (allowNominalField : _root_.Bool := _root_.Bool.false) :
    CommandElabM (Array (TSyntax `term) × List Types.Field × Array (TSyntax `term) ×
      List Types.StructDecl × List (String × CircuitSourceType)) := do
  let mut fieldTerms : Array (TSyntax `term) := #[]
  let mut fieldValues : List Types.Field := []
  let mut nestedTerms : Array (TSyntax `term) := #[]
  let mut nestedValues : List Types.StructDecl := []
  let mut fieldTypes : List (String × CircuitSourceType) := []
  for field in recordFields do
    match field with
    | `(nlcompositefield| $fieldName:ident : $fieldType:nltype) => do
      let name := fieldName.getId.toString
      let sourceType ← readCircuitSourceType fieldType (allowNominalField && pathPrefix.isEmpty) _root_.Bool.true
      let fieldTy := sourceType.type
      let physicalName := if pathPrefix.isEmpty then name else s!"{pathPrefix}_{name}"
      if sourceType.contractRef.isSome || sourceType.nominalUInt.isSome ||
          sourceType.nominalField.isSome then
        fieldTypes := fieldTypes ++ [(physicalName, sourceType)]
      fieldValues := fieldValues ++ [{name, type := .scalar fieldTy}]
      let fieldTypeTerm ← `(Noctium.Types.CompositeType.scalar $(← tyTerm fieldTy))
      let fieldSpan ← spanTerm field
      fieldTerms := fieldTerms.push (← `({ name := $(stringTerm name), type := $fieldTypeTerm, span := $fieldSpan : Noctium.Types.Field }))
    | `(nlcompositefield| $fieldName:ident : struct $record:ident { $children:nlcompositefield* }) => do
      let name := fieldName.getId.toString
      let path := if pathPrefix.isEmpty then name else s!"{pathPrefix}_{name}"
      let nestedId := s!"{parentId}.{path}.{record.getId}"
      let (childTerms, childFields, descendantTerms, descendants, childTypes) ←
        elaborateTypedLedgerFields nestedId path children owner allowNominalField
      let structSpan ← spanTerm field
      let nestedTerm ← `({ id := $(stringTerm nestedId), fields := [$childTerms,*], span := $structSpan : Noctium.Types.StructDecl })
      let structureFieldType ← `(Noctium.Types.CompositeType.structure $(stringTerm nestedId))
      let fieldSpan ← spanTerm field
      fieldTerms := fieldTerms.push (← `({ name := $(stringTerm name), type := $structureFieldType, span := $fieldSpan : Noctium.Types.Field }))
      fieldValues := fieldValues ++ [{name, type := .structure nestedId}]
      nestedTerms := nestedTerms ++ descendantTerms
      nestedTerms := nestedTerms.push nestedTerm
      nestedValues := nestedValues ++ descendants ++ [{id := nestedId, fields := childFields}]
      fieldTypes := fieldTypes ++ childTypes
    | _ => throwErrorAt field "expected a scalar or nested named ledger record field"
  pure (fieldTerms, fieldValues, nestedTerms, nestedValues, fieldTypes)

private def nestedRecordFieldCount (recordFields : Array (TSyntax `nlcompositefield)) : Nat :=
  recordFields.foldl (fun count field =>
    match field with
    | `(nlcompositefield| $_:ident : struct $_:ident { $_:nlcompositefield* }) => count + 1
    | _ => count) 0

private def elaborateTypedLedgerRecord (contractName : Name) (record : TSyntax `ident)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax)
    (allowNested : _root_.Bool := _root_.Bool.false)
    (allowNominalField : _root_.Bool := _root_.Bool.false) :
    CommandElabM ((Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) ×
      List (String × CircuitSourceType)) := do
  if !allowNested && nestedRecordFieldCount recordFields > 0 then
    throwErrorAt owner "nested named records require a root List or one-owner Bytes32 List"
  let typeId := contractName.toString ++ "." ++ record.getId.toString
  let (fieldTerms, fieldValues, nestedTerms, nestedValues, fieldTypes) ←
    elaborateTypedLedgerFields typeId "" recordFields owner allowNominalField
  let structSpan ← spanTerm owner
  let structureTerm ← `({ id := $(stringTerm typeId), fields := [$fieldTerms,*], span := $structSpan : Noctium.Types.StructDecl })
  let allTerms := #[structureTerm] ++ nestedTerms
  let environmentTerm ← `({ structures := [$allTerms,*] : Noctium.Types.CompositeEnv })
  let compositeType := Types.CompositeType.structure typeId
  let compositeTypeTerm ← `(Noctium.Types.CompositeType.structure $(stringTerm typeId))
  let environment : Types.CompositeEnv := {
    structures := [{id := typeId, fields := fieldValues}] ++ nestedValues
  }
  pure ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes)

private def elaborateNamedRecord (contractName : Name) (record : TSyntax `ident)
    (recordFields : Array (TSyntax `nlcompositefield)) (owner : Syntax) :
    CommandElabM (Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) := do
  let (layout, fieldTypes) ← elaborateTypedLedgerRecord contractName record recordFields owner
  if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
    throwErrorAt owner "typed contract reference fields are unsupported for this ledger layout"
  if fieldTypes.any (fun (_, field) => field.nominalField.isSome) then
    throwErrorAt owner "nominal Field record fields are unsupported for this ledger layout"
  unless fieldTypes.isEmpty do
    throwErrorAt owner "nominal UInt record fields are unsupported for this ledger layout"
  pure layout

private structure ConstructorPatternProjection where
  binding : TSyntax `ident
  index : Nat
  type : Ty

private def constructorPatternLeaf (site : Syntax) (binding : TSyntax `ident)
    (layout : Types.Layout) (index : Nat) (leafTypes : List Ty) :
    CommandElabM ConstructorPatternProjection := do
  let .scalar _ := layout
    | throwErrorAt site "constructor pattern bindings must select scalar leaves"
  let some type := leafTypes[index]?
    | throwErrorAt site "constructor pattern leaf index is outside the checked payload"
  unless (match type with
      | .native | .bool | .uint _ => _root_.Bool.true
      | _ => _root_.Bool.false) do
    throwErrorAt site "constructor pattern bindings require Native, Bool, or UInt leaves"
  pure {binding, index, type}

private partial def constructorPatternProjections
    (pattern : TSyntax `noctium_bind_pattern) (layout : Types.Layout)
    (offset : Nat) (leafTypes : List Ty) :
    CommandElabM (List ConstructorPatternProjection) := do
  match pattern with
  | `(noctium_bind_pattern| $id:ident) =>
    return [← constructorPatternLeaf pattern id layout offset leafTypes]
  | `(noctium_bind_pattern| _) => pure []
  | `(noctium_bind_pattern| [$items,*]) => do
    let .tuple layouts := layout
      | throwErrorAt pattern "tuple constructor pattern requires a tuple payload value"
    unless items.getElems.size == layouts.length do
      throwErrorAt pattern s!"tuple constructor pattern requires exactly {layouts.length} positions"
    let mut projections := []
    let mut index := offset
    for (item, child) in items.getElems.toList.zip layouts do
      projections := projections ++ (← constructorPatternProjections item child index leafTypes)
      index := index + child.leafCount
    pure projections
  | `(noctium_bind_pattern| {$fields,*}) => do
    let .structure _ layouts := layout
      | throwErrorAt pattern "record constructor pattern requires a named record payload value"
    let mut seen : List String := []
    let mut projections := []
    for field in fields.getElems do
      let `(noctium_bind_field| $name:ident $[:= $nested:noctium_bind_pattern]?) := field
        | throwErrorAt field "invalid constructor record pattern field"
      let key := name.getId.toString
      if seen.contains key then
        throwErrorAt name s!"duplicate constructor record pattern field '{key}'"
      let some fieldIndex := layouts.findIdx? (·.1 == key)
        | throwErrorAt name s!"unknown constructor record pattern field '{key}'"
      let some (_, child) := layouts[fieldIndex]?
        | throwErrorAt name "checked constructor record field index is missing"
      let childOffset := offset + (layouts.take fieldIndex).foldl
        (fun total item => total + item.2.leafCount) 0
      let selected ← match nested with
        | none => pure [← constructorPatternLeaf name.raw name child childOffset leafTypes]
        | some nestedPattern =>
          constructorPatternProjections nestedPattern child childOffset leafTypes
      seen := seen ++ [key]
      projections := projections ++ selected
    pure projections
  | _ => throwErrorAt pattern "constructor pattern must use a name, wildcard, record, or tuple pattern"

private def elaborateScalarListDecl (keys : List (TSyntax `nltype)) (elementTy : Ty) :
    CommandElabM (StateKind × TSyntax `term) := do
  let mut valueSchema := LedgerValueType.«list» {} (.scalar elementTy)
  let mut valueTerm ← `(Noctium.LedgerValueType.«list» {}
    (Noctium.Types.CompositeType.scalar $(← tyTerm elementTy)))
  for key in keys.reverse do
    let keyTy ← readTy key
    valueSchema := .map keyTy valueSchema
    valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy) $valueTerm)
  pure (.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))

/-- Reuse registered typed witness control. The constructor supplies public
parameters by name. Only the circuit's disclosed scalar output becomes a local. -/
private unsafe def constructorWitnessTerm (source : TSyntax `ident)
    (parameters : List (String × CircuitSourceType)) (name : String) (resultType : CircuitSourceType) :
    CommandElabM (TSyntax `term) := do
  let ty := resultType.type
  let circuitName ← liftCoreM <| resolveGlobalConstNoOverload source
  let some info := (witnessRegistry.getState (← getEnv)).find? (·.circuitName == circuitName)
    | throwErrorAt source "constructor witness requires a registered witness circuit"
  let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let some exported := program.exports.find? (·.name == info.exportName)
    | throwErrorAt source "missing constructor witness export"
  let some declaration := program.declarations.find? (·.id == exported.target)
    | throwErrorAt source "missing constructor witness declaration"
  let some registered := (circuitRegistry.getState (← getEnv)).find? (·.declName == circuitName)
    | throwErrorAt source "missing typed constructor witness signature"
  -- Authored UInt identity lives on the circuit, explicit programs attach
  -- identity to their declaration. Neither label survives as a native Ty.
  let resultUInt := registered.nominalUIntOutputs.head?.map Prod.snd <|> declaration.nominalUIntResult
  unless declaration.result == .scalar ty && resultUInt == resultType.nominalUInt &&
      (registered.outputTraces.isEmpty || !ty.isBytes) && registered.contractRefBindings.isEmpty &&
      registered.nominalEnumOutputs.isEmpty &&
      declaration.nominalFieldResult == resultType.nominalField.map (·.name) &&
      resultType.contractRef.isNone && resultType.nominalEnum.isNone do
    throwErrorAt source "constructor witness result type mismatch"
  unless exported.compositeInputs.isEmpty && exported.inputs.length == declaration.parameters.length do
    throwErrorAt source "constructor witness requires matching public scalar parameters"
  for (input, formal) in exported.inputs.zip declaration.parameters do
    let some actual := parameters.lookup input.name
      | throwErrorAt source "constructor witness requires matching public scalar parameters"
    let inputUInt := registered.nominalUIntInputs.lookup input.name <|>
      declaration.nominalUIntParameters.lookup formal.name
    unless input.visibility == .«public» && actual.type == input.ty &&
        inputUInt == actual.nominalUInt && (registered.nominalEnumInputs.lookup input.name).isNone &&
        declaration.nominalFieldParameters.lookup formal.name == actual.nominalField.map (·.name) &&
        actual.nominalEnum.isNone && actual.contractRef.isNone do
      throwErrorAt source "constructor witness requires matching public scalar parameters"
  let compiled ← match Witness.compile program info.exportName circuitName.toString info.outputName with
    | .ok compiled => pure compiled
    | .error diagnostic => throwErrorAt source diagnostic.message
  let [result] := compiled.circuit.outputs
    | throwErrorAt source "constructor witness must return one disclosed scalar"
  unless result.ty == ty do throwErrorAt source "constructor witness result type mismatch"
  `(some (Noctium.ConstructorWitness.mk $(stringTerm name) $(← tyTerm ty)
    $(stringTerm compiled.plan.compress)))

-- The caller is always absent at deployment. Resolve the four components
-- locally so the deployer cannot supply them as constructor arguments.
private def constructorCallerBindings? (initializer : TSyntax `nlconstructorinit)
    (parameters : List String) (bindings : Bindings) : CommandElabM (Option Bindings) := do
  let `(nlconstructorinit| readCaller as ($present:ident, $isContract:ident,
      $contractId:ident, $userId:ident)) := initializer | return none
  let missingCaller ← `(Noctium.Expr.bool Bool.false)
  let zero ← `(Noctium.Expr.bytes32Literal (List.replicate 32 0))
  let mut extended := bindings
  for (id, ty, value) in [(present, Ty.bool, missingCaller), (isContract, .bool, missingCaller),
      (contractId, .bytes 32, zero), (userId, .bytes 32, zero)] do
    let name := id.getId.toString
    if parameters.contains name || extended.any (·.1 == name) then
      throwErrorAt id s!"duplicate constructor binding '{name}'"
    extended := (name, ty, value) :: extended
  return some extended

private def constructorStatement? (step : TSyntax `nlconstructorinit) :
    CommandElabM (Option (TSyntax `nlstatement)) := do
  match step with
  | `(nlconstructorinit| read $p:nlpath as $id:ident) =>
    return some (← `(nlstatement| read $p:nlpath as $id:ident))
  | `(nlconstructorinit| member $p:nlpath as $id:ident) =>
    return some (← `(nlstatement| member $p:nlpath as $id:ident))
  | `(nlconstructorinit| assert $v:nlexpr, $msg:str) =>
    return some (← `(nlstatement| assert $v:nlexpr, $msg:str))
  | `(nlconstructorinit| remove $p:nlpath) =>
    return some (← `(nlstatement| remove $p:nlpath))
  | `(nlconstructorinit| reset $p:nlpath) =>
    return some (← `(nlstatement| reset $p:nlpath))
  | `(nlconstructorinit| decrement $p:nlpath by $v:nlexpr) =>
    return some (← `(nlstatement| decrement $p:nlpath by $v:nlexpr))
  | `(nlconstructorinit| for $id:ident in $lo:num ..< $hi:num do $body:nlstatement* end) =>
    return some (← `(nlstatement| for $id:ident in $lo:num ..< $hi:num do $body* end))
  | `(nlconstructorinit| let $id:ident := $value:nlexpr) =>
    return some (← `(nlstatement| let $id:ident := $value:nlexpr))
  | `(nlconstructorinit| $id:ident($args:ident,*)) =>
    return some (← `(nlstatement| $id:ident($args,*)))
  | `(nlconstructorinit| if $test:nlexpr then { $yes:nlstatement* } else { $no:nlstatement* }) =>
    return some (← `(nlstatement| if $test:nlexpr then { $yes* } else { $no* }))
  | _ => pure none

private def constructorMerkleAction? (state : EntryEffects) (step : TSyntax `nlconstructorinit) :
    CommandElabM (Option (TSyntax `term)) := do
  let finish := fun (id : TSyntax `ident) (hash : TSyntax `term) (index : Option (TSyntax `nlexpr)) => do
    unless (state.merkleLeafTypes.lookup id.getId.toString).isSome do
      throwErrorAt id "constructor insert requires a declared MerkleTree"
    let position ← match index with
      | none => `(none)
      | some expr => `(some $(← checkedExpression state.env expr (.uint (2 ^ 64 - 1))))
    return some (← `(Noctium.ConstructorAction.merkleInsert $(stringTerm id.getId.toString) $hash $position))
  let typed := fun (id : TSyntax `ident) (value : Option (TSyntax `nlledgervalue))
      (index : Option (TSyntax `nlexpr)) (fieldOnly : _root_.Bool) => do
    let some ty := state.merkleLeafTypes.lookup id.getId.toString
      | throwErrorAt id "constructor insert requires a declared MerkleTree"
    if fieldOnly && ty != .scalar .native then
      throwErrorAt id "insertField requires a Native MerkleTree leaf"
    finish id (← merkleLeafHash (← merkleLeafValues state ty value)) index
  match step with
  | `(nlconstructorinit| insertHash $id:ident := $value:nlexpr) =>
    finish id (← checkedExpression state.env value (.bytes 32)) none
  | `(nlconstructorinit| insertHashIndex $id:ident at $index:nlexpr := $value:nlexpr) =>
    finish id (← checkedExpression state.env value (.bytes 32)) (some index)
  | `(nlconstructorinit| insertField $id:ident := $value:nlexpr) =>
    typed id (some (← `(nlledgervalue| $value:nlexpr))) none Bool.true
  | `(nlconstructorinit| insertFieldIndex $id:ident at $index:nlexpr := $value:nlexpr) =>
    typed id (some (← `(nlledgervalue| $value:nlexpr))) (some index) Bool.true
  | `(nlconstructorinit| insertLeaf $id:ident := $value:nlledgervalue) =>
    typed id (some value) none Bool.false
  | `(nlconstructorinit| insertLeafIndex $id:ident at $index:nlexpr := $value:nlledgervalue) =>
    typed id (some value) (some index) Bool.false
  | `(nlconstructorinit| insertLeafDefault $id:ident at $index:nlexpr) =>
    typed id none (some index) Bool.false
  | _ => pure none

private def cellReads (source : Syntax) : List String := Id.run do
  let mut names := []
  for node in source.topDown do
    if let `(Noctium.Effect.readCell $name:str $_ $_) := node then
      names := name.getString :: names
  return names

private def duplicateInitializer (destination : String) (isRecord : _root_.Bool := _root_.Bool.false) : String :=
  let help := if isRecord then
    s!"Combine both initial values in one 'initialize {destination}' statement."
    else s!"Keep only one 'initialize {destination}' statement."
  s!"The constructor sets '{destination}' twice.\nhelp: {help}"

set_option maxHeartbeats 1000000 in
private unsafe def elaborateConstructor (source : TSyntax `nlstate)
    (schema : List (String × StateKind))
    (nominalUIntCells : List (String × NominalUIntType))
    (nominalFieldCells : List (String × NominalFieldType))
    (nominalUIntLists : List (String × NominalUIntType))
    (nominalCollections : List (String × CollectionNominals))
    (contractRefState : List (String × Name))
    (recordFieldTypes recordKeyFieldTypes : List (String × List (String × CircuitSourceType)))
    (merkleLeafTypes : List (String × MerkleLeafType)) (functions : List LedgerFunction) :
    CommandElabM (TSyntax `term) := do
  let `(nlstate| constructor($parameters:nlconstructorparam,*) where $initializers:nlconstructorinit* end) := source
    | throwErrorAt source "invalid Noctium constructor declaration"
  let mut iterations := 0
  let mut nextLocal := 0
  let needsOrderedCounters := initializers.any fun initializer =>
    match initializer with
    | `(nlconstructorinit| for $_:ident in $_:num ..< $_:num do $_:nlstatement* end)
    | `(nlconstructorinit| if $_:nlexpr then { $_:nlstatement* } else { $_:nlstatement* })
    | `(nlconstructorinit| $_:ident($_:ident,*))
    | `(nlconstructorinit| read $_:nlpath as $_:ident)
    | `(nlconstructorinit| member $_:nlpath as $_:ident)
    | `(nlconstructorinit| assert $_:nlexpr, $_:str)
    | `(nlconstructorinit| remove $_:nlpath)
    | `(nlconstructorinit| reset $_:nlpath)
    | `(nlconstructorinit| decrement $_:nlpath by $_:nlexpr)
    | `(nlconstructorinit| initializeCounter $_:ident from $_:ident) => _root_.Bool.true
    | _ => _root_.Bool.false
  let mut publicScalars : List (String × CircuitSourceType) := []
  let mut parameterTerms : Array (TSyntax `term) := #[]
  let mut scalarBindings : Bindings := []
  let mut nominalUIntBindings : CircuitNominalEnv := []
  let mut nominalFieldBindings : List (String × Option NominalFieldType) := []
  let mut contractRefs : List (String × Name) := []
  let mut opaqueParameters : List String := []
  let mut parameterNames : List String := []
  for parameter in parameters.getElems.toList do
    let (name, parameterType, typeTerm, bytePattern, aggregateProjections) ← match parameter with
      | `(nlconstructorparam| $id:ident : $sourceTy:nltype as [$patterns,*]) => do
        let name := id.getId.toString
        let sourceType ← readCircuitSourceType sourceTy
        let ty := sourceType.type
        if ty != .opaqueString then publicScalars := (name, sourceType) :: publicScalars
        nominalUIntBindings := bindCircuitNominal nominalUIntBindings name sourceType.nominalUInt
        contractRefs := bindContractRef contractRefs name sourceType.contractRef
        if ty == .opaqueString then
          throwErrorAt parameter "byte constructor patterns require a fixed Bytes parameter"
        let .bytes length := ty
          | throwErrorAt parameter "byte constructor patterns require a fixed Bytes parameter"
        let pattern := patterns.getElems.toList.map fun item =>
          if item.raw.isIdent then some item.raw.getId.toString else none
        unless pattern.length == length do
          throwErrorAt parameter s!"byte constructor pattern requires exactly {length} items"
        pure (name, ConstructorParameterType.scalar ty,
          ← `(Noctium.ConstructorParameterType.scalar $(← tyTerm ty)), some (length, pattern), [])
      | `(nlconstructorparam| $id:ident : Payload $codecName:ident as $pattern:noctium_bind_pattern) => do
        let name := id.getId.toString
        let codecSource ← liftCoreM <| resolveGlobalConstNoOverload codecName
        let codec ← Evaluation.evalComplete Helpers.Wire.Codec ``Helpers.Wire.Codec codecSource
        let (checked, leafTypes) ← match ConstructorParameterType.checkedAggregateLeafTypes
            codec.composites codec.payload with
          | .ok value => pure value
          | .error message => throwErrorAt codecName message
        let aggregateProjections ← constructorPatternProjections pattern checked.value 0 leafTypes
        let projectionTerms ← aggregateProjections.mapM fun projection => do
          `(Noctium.ConstructorProjection.mk
            $(stringTerm projection.binding.getId.toString)
            $(natTerm projection.index) $(← tyTerm projection.type))
        let projectionTerms := projectionTerms.toArray
        let projectionsTerm ←
          `(([$projectionTerms,*] : List Noctium.ConstructorProjection))
        let codecTerm : TSyntax `term := ⟨mkCIdent codecSource⟩
        let environmentTerm ← `(Noctium.Helpers.Wire.Codec.composites $codecTerm)
        let payloadTerm ← `(Noctium.Helpers.Wire.Codec.payload $codecTerm)
        let typeTerm ← `(Noctium.ConstructorParameterType.aggregate
          $environmentTerm $payloadTerm $projectionsTerm)
        pure (name, ConstructorParameterType.aggregate codec.composites codec.payload
          (aggregateProjections.map fun projection => {
            name := projection.binding.getId.toString,
            index := projection.index,
            type := projection.type
          }), typeTerm, none, aggregateProjections)
      | `(nlconstructorparam| $id:ident : $sourceTy:nltype) => do
        let name := id.getId.toString
        let sourceType ← readCircuitSourceType sourceTy _root_.Bool.true _root_.Bool.true
        let ty := sourceType.type
        if ty != .opaqueString then publicScalars := (name, sourceType) :: publicScalars
        nominalUIntBindings := bindCircuitNominal nominalUIntBindings name sourceType.nominalUInt
        if sourceType.nominalField.isSome then
          nominalFieldBindings := (name, sourceType.nominalField) :: nominalFieldBindings
        contractRefs := bindContractRef contractRefs name sourceType.contractRef
        if ty == .opaqueString then
          pure (name, ConstructorParameterType.opaqueString,
            ← `(Noctium.ConstructorParameterType.opaqueString), none, [])
        else
          pure (name, ConstructorParameterType.scalar ty,
            ← `(Noctium.ConstructorParameterType.scalar $(← tyTerm ty)), none, [])
      | _ => throwErrorAt parameter "unsupported constructor parameter"
    if parameterNames.contains name then throwErrorAt parameter s!"duplicate constructor parameter '{name}'"
    parameterNames := name :: parameterNames
    match parameterType with
    | .opaqueString =>
      opaqueParameters := name :: opaqueParameters
    | .scalar ty => do
      let reference ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))
      scalarBindings := (name, ty, reference) :: scalarBindings
      if let some (_, pattern) := bytePattern then
        for (binding?, index) in pattern.zipIdx do
          match binding? with
          | none => pure ()
          | some binding =>
            if parameterNames.contains binding then
              throwErrorAt parameter s!"duplicate constructor parameter or byte binding '{binding}'"
            parameterNames := binding :: parameterNames
            let byteReference ← `(Noctium.Expr.bytesAt $(reference) $(natTerm index))
            scalarBindings := (binding, .uint 255, byteReference) :: scalarBindings
    | .aggregate _ _ _ =>
      for projection in aggregateProjections do
        let binding := projection.binding.getId.toString
        if parameterNames.contains binding then
          throwErrorAt projection.binding
            s!"duplicate constructor parameter or aggregate binding '{binding}'"
        parameterNames := binding :: parameterNames
        let reference ← `(@Noctium.Expr.ref $(← tyTerm projection.type) $(stringTerm binding))
        scalarBindings := (binding, projection.type, reference) :: scalarBindings
    parameterTerms := parameterTerms.push (← `(Noctium.ConstructorParameter.mk $(stringTerm name) $typeTerm))
  let mut witnessTerm ← `(none)
  let mut remaining := initializers.toList
  if let first :: rest := remaining then
    if let `(nlconstructorinit| let $id:ident : $sourceTy:nltype := witness $circuit:ident) := first then
      let name := id.getId.toString
      if parameterNames.contains name then throwErrorAt id "duplicate constructor witness binding"
      let resultType ← readCircuitSourceType sourceTy _root_.Bool.true
      let ty := resultType.type
      witnessTerm ← constructorWitnessTerm circuit publicScalars name resultType
      nominalUIntBindings := bindCircuitNominal nominalUIntBindings name resultType.nominalUInt
      nominalFieldBindings := (name, resultType.nominalField) :: nominalFieldBindings
      let reference ← `(@Noctium.Expr.ref $(← tyTerm ty) $(stringTerm name))
      scalarBindings := (name, ty, reference) :: scalarBindings
      remaining := rest
  let mut initializerTerms : Array (TSyntax `term) := #[]
  let mut mapInsertTerms : Array (TSyntax `term) := #[]
  let mut orderedActionTerms : Array (TSyntax `term) := #[]
  let mut hasOrderedActions : _root_.Bool := _root_.Bool.false
  let mut counterIncrementTerms : Array (TSyntax `term) := #[]
  let mut listPushTerms : Array (TSyntax `term) := #[]
  let mut setInsertTerms : Array (TSyntax `term) := #[]
  let mut initializedNames : List String := []
  let isNominalFieldScalarSet (storage : TSyntax `ident) : _root_.Bool :=
    match schema.lookup storage.getId.toString with
    | some (.tree (.set .native)) =>
      ((nominalCollections.lookup storage.getId.toString).getD {}).pathFieldKeys.head?.join.isSome
    | _ => _root_.Bool.false
  let mut traces : List (String × LeafTrace) := []
  for initializer in remaining do
    if let some extended ← constructorCallerBindings? initializer parameterNames scalarBindings then
      scalarBindings := extended
      continue
    let bindings : EntryEffects := {
      env := scalarBindings, nominalUIntBindings, nominalFieldBindings,
      contractRefBindings := contractRefs, recordFieldTypes, recordKeyFieldTypes, traces
    }
    if let some statement ← constructorStatement? initializer then
      let result ← elaborateStatements schema none 0 #[statement] {bindings with
        constructing := Bool.true, iterations, nextLocal, nominalUIntCells, nominalFieldCells,
        nominalUIntLists, nominalCollections, contractRefState, merkleLeafTypes} functions
      nextLocal := result.nextLocal
      iterations := result.iterations
      scalarBindings := result.env
      nominalUIntBindings := result.nominalUIntBindings
      nominalFieldBindings := result.nominalFieldBindings
      contractRefs := result.contractRefBindings
      traces := result.traces
      if !result.terms.isEmpty then
        orderedActionTerms := orderedActionTerms ++ result.terms
        hasOrderedActions := Bool.true
      continue
    let hasUncheckedNominalField := match initializer with
      | `(nlconstructorinit| initialize $_:ident := $_:nlexpr)
      | `(nlconstructorinit| insert $_:ident[$_:nlleaves]) => _root_.Bool.false
      | `(nlconstructorinit| when $condition:nlexpr insert $_:ident[$_:nlleaves]) =>
        hasCircuitNominalFieldReference nominalFieldBindings condition.raw
      | `(nlconstructorinit| insert $storage:ident [ $key:nlexpr ]) =>
        hasCircuitNominalFieldReference nominalFieldBindings key.raw &&
          !isNominalFieldScalarSet storage
      | `(nlconstructorinit| when $condition:nlexpr insert $storage:ident [ $key:nlexpr ]) =>
        hasCircuitNominalFieldReference nominalFieldBindings condition.raw ||
          (hasCircuitNominalFieldReference nominalFieldBindings key.raw &&
            !isNominalFieldScalarSet storage)
      | `(nlconstructorinit| insert $storage:ident [ $_:nlexpr ] := $_:nlexpr) =>
        !isRootScalarMap schema storage &&
          hasCircuitNominalFieldReference nominalFieldBindings initializer.raw
      | `(nlconstructorinit| when $condition:nlexpr insert $storage:ident [ $_:nlexpr ] := $_:nlexpr) =>
        hasCircuitNominalFieldReference nominalFieldBindings condition.raw ||
          (!isRootScalarMap schema storage &&
            hasCircuitNominalFieldReference nominalFieldBindings initializer.raw)
      | `(nlconstructorinit| initializeMember $_:ident from $storage:ident [ $key:nlexpr ]) =>
        !isRootScalarMap schema storage &&
          hasCircuitNominalFieldReference nominalFieldBindings key.raw
      | _ => hasCircuitNominalFieldReference nominalFieldBindings initializer.raw
    if hasUncheckedNominalField then
      throwErrorAt initializer
        "nominal Field constructor values require a direct scalar Cell initializer or checked collection value"
    if let some action ← constructorMerkleAction? {bindings with merkleLeafTypes} initializer then
      hasOrderedActions := Bool.true
      orderedActionTerms := orderedActionTerms.push action
      continue
    match initializer with
    | `(nlconstructorinit| initialize $stateName:ident := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.composite environment type)) := schema.lookup destination
        | throwErrorAt stateName "constructor fields initialization requires a root record Cell"
      if initializedNames.contains destination then
        throwErrorAt initializer (duplicateInitializer destination _root_.Bool.true)
      let fields ← match LedgerValueType.cellRecordFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt payload message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((recordFieldTypes.lookup destination).getD [])
      initializedNames := destination :: initializedNames
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.initializeRecordCell $(stringTerm destination) $values))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$key:nlexpr] := $payload:nlleaves)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$key:nlexpr] := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.composite environment type))) := schema.lookup destination
        | throwErrorAt stateName "constructor fields insert requires a Bytes32-keyed record Map"
      let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
        {type := .bytes 32}
      let key ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $keyExpression)
      let fields ← match LedgerValueType.mapRecordFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt payload message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((recordFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordMap $(stringTerm destination) $key $values $guard))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$keyPayload:nlleaves] := $payload:nlleaves)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$keyPayload:nlleaves] := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordMapComposite keyEnvironment keyType valueEnvironment valueType)) :=
          schema.lookup destination
        | throwErrorAt stateName
            "constructor fields insert requires a root record-valued record-key Map"
      let .structure valueTypeId := valueType
        | throwErrorAt stateName "constructor record Map values require a named structure"
      let checkedKeyFields ← match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let keyValues ← elaborateRecordMapKeyFields bindings stateName keyPayload checkedKeyFields
      let valueFields ← match LedgerValueType.ledgerRecordFields valueEnvironment valueType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let valueValues ← elaborateLedgerFieldValues bindings payload valueFields
        ((recordFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
      let valueType ← `(Noctium.Types.CompositeType.structure $(stringTerm valueTypeId))
      let value ← `(Noctium.ConstructorRecordKeyMapValue.record $valueType $valueValues)
      let insertion ← `(Noctium.ConstructorRecordKeyMapInsert.mk
        $(stringTerm destination) $keyValues $value $guard)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordKeyMap $insertion))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$keyFields:nlleaves] := $value:nlexpr)
    | `(nlconstructorinit|
        when $_:nlexpr insert $stateName:ident[$keyFields:nlleaves] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordMapKey environment recordType valueTy)) := schema.lookup destination
        | throwErrorAt stateName
            "constructor fields insert requires a root scalar-valued record-key Map"
      let fields ← match LedgerValueType.recordMapKeyFields environment recordType with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let values ← elaborateRecordMapKeyFields bindings stateName keyFields fields
      let nominal := (bindings.nominalCollections.lookup destination).getD {}
      let value ← checkedSourceValue bindings.env bindings.nominalUIntBindings
        bindings.contractRefBindings value {type := valueTy, nominalUInt := nominal.scalarValue}
      let valueType ← tyTerm valueTy
      let guard ← constructorGuardTerm bindings.env bindings.nominalUIntBindings initializer
      let recordKeyMapValue ← `(Noctium.ConstructorRecordKeyMapValue.scalar
        $valueType $value)
      let insertion ← `(Noctium.ConstructorRecordKeyMapInsert.mk
        $(stringTerm destination) $values $recordKeyMapValue $guard)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordKeyMap $insertion))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $condition:nlexpr insert $stateName:ident[$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .map keyTy valueTy) => do
        let conditionExpression ← checkedCircuitSourceExpression scalarBindings
          nominalUIntBindings condition {type := .bool}
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
          {type := valueTy, nominalUInt := nominal.scalarValue, nominalField := nominal.scalarFieldValue}
          nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let valueType ← tyTerm valueTy
        let orderedInsert ← `(Noctium.ConstructorOrderedMapInsert.mk $(stringTerm destination)
          $key $valueType $valueExpression (some $conditionExpression))
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.mapInsert $orderedInsert))
        hasOrderedActions := _root_.Bool.true
      | some _ => throwErrorAt stateName "constructor insert requires a Map"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Map '{destination}'"
    | `(nlconstructorinit| initializeMember $stateName from $mapNameStx[$key:nlexpr]) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let mapName := mapNameStx.getId.toString
      match schema.find? (·.1 == destination), schema.find? (·.1 == mapName) with
      | some (_, .cell .bool), some (_, .map keyTy _) => do
        let nominal := (nominalCollections.lookup mapName).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let mapMemberInitializer ← `(Noctium.ConstructorMapMemberInitializer.mk
          $(stringTerm destination) $(stringTerm mapName) $key)
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.initializeCellFromMapMember $mapMemberInitializer))
        hasOrderedActions := _root_.Bool.true
      | some (_, .cell _), some (_, .map ..) =>
        throwErrorAt stateName "Map membership constructor initialization requires a Bool cell"
      | some _, some _ => throwErrorAt mapNameStx "constructor membership read requires a Map"
      | none, _ => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
      | _, none => throwErrorAt mapNameStx s!"constructor reads unknown Map '{mapName}'"
    | `(nlconstructorinit| initializeCounter $stateName:ident from $counterName:ident) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let counterState := counterName.getId.toString
      unless (nominalUIntCells.lookup destination).isNone do
        throwErrorAt stateName "counter snapshot requires a plain UInt64 Cell"
      match schema.find? (·.1 == destination), schema.find? (·.1 == counterState) with
      | some (_, .cell (.uint maximum)), some (_, .tree .counter) => do
        unless maximum == 2 ^ 64 - 1 do
          throwErrorAt stateName "counter snapshot requires a UInt64 Cell"
        if initializedNames.contains destination then
          throwErrorAt initializer (duplicateInitializer destination)
        initializedNames := destination :: initializedNames
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.initializeCellFromCounter
            $(stringTerm destination) $(stringTerm counterState)))
        hasOrderedActions := _root_.Bool.true
      | some _, some _ => throwErrorAt stateName "counter snapshot requires a root Counter and a UInt64 Cell"
      | none, _ => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
      | _, none => throwErrorAt counterName s!"constructor reads unknown Counter '{counterState}'"
    | `(nlconstructorinit| when $_:nlexpr pushFront $stateName:ident := $payload:nlleaves)
    | `(nlconstructorinit| pushFront $stateName:ident := $payload:nlleaves) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let action ← elaborateConstructorRecordListPush schema bindings initializer stateName payload
      orderedActionTerms := orderedActionTerms.push
        action
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $_:nlexpr insert $stateName:ident[$payload:nlleaves])
    | `(nlconstructorinit| insert $stateName:ident[$payload:nlleaves]) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.recordSet environment type)) := schema.lookup destination
        | throwErrorAt stateName "constructor fields insert requires a root record Set"
      let fields ← match LedgerValueType.recordSetKeyFields environment type with
        | .ok fields => pure fields
        | .error message => throwErrorAt stateName message
      let values ← elaborateLedgerFieldValues bindings payload fields
        ((bindings.recordKeyFieldTypes.lookup destination).getD [])
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertRecordSet $(stringTerm destination) $values $guard))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| when $_:nlexpr insert $stateName:ident [ $key:nlexpr ])
    | `(nlconstructorinit| insert $stateName:ident [ $key:nlexpr ]) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .tree (.set keyTy)) => do
        let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        if needsOrderedCounters then
          hasOrderedActions := Bool.true
          orderedActionTerms := orderedActionTerms.push
            (← `(Noctium.ConstructorAction.step (Noctium.Effect.setInsert $(stringTerm destination) [$key]) $guard))
        else
          setInsertTerms := setInsertTerms.push
            (← `(Noctium.ConstructorSetInsert.mk $(stringTerm destination) $key $guard))
      | some _ => throwErrorAt stateName "constructor insert requires a root Set"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Set '{destination}'"
    | `(nlconstructorinit| insert $stateName:ident[$owner:nlexpr] := emptyMap) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.map .native (.scalar .native)))) := schema.lookup destination
        | throwErrorAt stateName "constructor emptyMap requires a Bytes32 owner and Field scalar Map"
      let ownerExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs owner
        {type := .bytes 32}
      let ownerKey ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $ownerExpression)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.initializeNestedMap $(stringTerm destination) $ownerKey))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$owner:nlexpr][$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let some (.tree (.map (.bytes 32) (.map .native (.scalar .native)))) := schema.lookup destination
        | throwErrorAt stateName "constructor nested insert requires a Bytes32 owner and Field scalar Map"
      let ownerExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs owner
        {type := .bytes 32}
      let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
        {type := .native}
      let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
        {type := .native}
      let ownerKey ← `(Noctium.PathKey.mk (Noctium.Ty.bytes 32) $ownerExpression)
      let childKey ← `(Noctium.PathKey.mk Noctium.Ty.native $keyExpression)
      orderedActionTerms := orderedActionTerms.push
        (← `(Noctium.ConstructorAction.insertNestedScalarMap $(stringTerm destination)
          $ownerKey $childKey Noctium.Ty.native $valueExpression))
      hasOrderedActions := _root_.Bool.true
    | `(nlconstructorinit| insert $stateName:ident[$key:nlexpr] := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      match schema.find? (·.1 == destination) with
      | some (_, .map keyTy valueTy) => do
        let nominal := (nominalCollections.lookup destination).getD {}
        let keyExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs key
          {type := keyTy, nominalUInt := nominal.pathKeys.head?.join,
            nominalField := nominal.pathFieldKeys.head?.join} nominalFieldBindings
        let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
          {type := valueTy, nominalUInt := nominal.scalarValue, nominalField := nominal.scalarFieldValue}
          nominalFieldBindings
        let key ← `(Noctium.PathKey.mk $(← tyTerm keyTy) $keyExpression)
        let valueType ← tyTerm valueTy
        mapInsertTerms := mapInsertTerms.push
          (← `(Noctium.ConstructorMapInsert.mk $(stringTerm destination) $key $valueType $valueExpression))
        let orderedInsert ← `(Noctium.ConstructorOrderedMapInsert.mk $(stringTerm destination)
          $key $valueType $valueExpression none)
        orderedActionTerms := orderedActionTerms.push
          (← `(Noctium.ConstructorAction.mapInsert $orderedInsert))
      | some _ => throwErrorAt stateName "constructor insert requires a Map"
      | none => throwErrorAt stateName s!"constructor inserts into unknown Map '{destination}'"
    | `(nlconstructorinit| when $_:nlexpr increment $stateName:ident by $amount:nlexpr)
    | `(nlconstructorinit| increment $stateName:ident by $amount:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let amountExpression ← match amount with
        | `(nlexpr| $literal:num) => do
          let maximum := 2 ^ 32 - 1
          unless literal.getNat ≤ maximum do
            throwErrorAt amount "Counter adjustment exceeds the native u32 immediate"
          `(Noctium.Expr.uint $(natTerm maximum) $(natTerm literal.getNat))
        | _ => do
          let value ← checkedExpression scalarBindings amount (.uint (2 ^ 16 - 1))
          `(Noctium.Expr.cast $(← tyTerm (.uint (2 ^ 32 - 1))) $value)
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      match schema.find? (·.1 == destination) with
      | some (_, .tree .counter) => do
        let incrementTerm ← `(Noctium.ConstructorCounterIncrement.mk $(stringTerm destination)
          $amountExpression $guard)
        if needsOrderedCounters then
          orderedActionTerms := orderedActionTerms.push
            (← `(Noctium.ConstructorAction.counterIncrement $incrementTerm))
          hasOrderedActions := _root_.Bool.true
        else
          counterIncrementTerms := counterIncrementTerms.push incrementTerm
      | some _ => throwErrorAt stateName "constructor increment requires a root Counter"
      | none => throwErrorAt stateName s!"constructor increments unknown Counter '{destination}'"
    | `(nlconstructorinit| when $_:nlexpr pushFront $stateName:ident := $value:nlexpr)
    | `(nlconstructorinit| pushFront $stateName:ident := $value:nlexpr) => do
      if orderedActionTerms.size + counterIncrementTerms.size + listPushTerms.size +
          setInsertTerms.size >= 64 then
        throwErrorAt initializer "constructor collection action limit exceeded"
      let destination := stateName.getId.toString
      let guard ← constructorGuardTerm scalarBindings nominalUIntBindings initializer
      match schema.find? (·.1 == destination) with
      | some (_, .tree (.«list» _ (.scalar valueTy))) => do
        let contractRef := contractRefState.lookup destination
        let nominalUInt := nominalUIntLists.lookup destination
        let valueExpression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
          {type := valueTy, nominalUInt, contractRef}
        listPushTerms := listPushTerms.push
          (← `(Noctium.ConstructorListPush.mk $(stringTerm destination)
            $(← tyTerm valueTy) $valueExpression $guard))
      | some _ => throwErrorAt stateName "constructor pushFront requires a root scalar List"
      | none => throwErrorAt stateName s!"constructor pushes to unknown List '{destination}'"
    | _ => do
      let (destination, typeTerm, valueTerm) ← match initializer with
        | `(nlconstructorinit| initialize $stateName:ident := $value:nlexpr) => do
          let destination := stateName.getId.toString
          match schema.find? (·.1 == destination) with
          | some (_, .opaqueString) | some (_, .cell .opaqueString) =>
            match value with
            | `(nlexpr| $parameter:ident) =>
              let parameterName := parameter.getId.toString
              unless opaqueParameters.contains parameterName do
                throwErrorAt value "OpaqueString initializer must reference an OpaqueString parameter or literal"
              let typeTerm ← `(Noctium.ConstructorType.opaqueString)
              let valueTerm ← `(Noctium.ConstructorValue.opaqueStringParameter $(stringTerm parameterName))
              pure (destination, typeTerm, valueTerm)
            | _ => throwErrorAt value "OpaqueString initializer must reference an OpaqueString parameter or literal"
          | some (_, .cell ty) => do
            let nominalUInt := nominalUIntCells.lookup destination
            let nominalField := nominalFieldCells.lookup destination
            let contractRef := contractRefState.lookup destination
            let expression ← checkedSourceValue scalarBindings nominalUIntBindings contractRefs value
              {type := ty, nominalUInt, nominalField, contractRef} nominalFieldBindings
            let typeTerm ← `(Noctium.ConstructorType.scalar $(← tyTerm ty))
            let valueTerm ← `(Noctium.ConstructorValue.scalar $expression)
            pure (destination, typeTerm, valueTerm)
          | some (_, .map ..) =>
            throwErrorAt stateName s!"'initialize' needs a cell. '{destination}' is a map.\nhelp: Set one map entry with 'insert {destination}[key] := value'."
          | some _ => throwErrorAt stateName "constructor initializers must target cells"
          | none =>
            let cells := schema.filterMap fun
              | (name, .cell _) | (name, .opaqueString) => some name
              | _ => none
            let hint := spellingHint destination cells
            let help := if hint.isEmpty then "\nhelp: Match the name after 'initialize' to a cell declaration." else hint
            throwErrorAt stateName s!"Unknown constructor cell '{destination}'.{help}"
        | `(nlconstructorinit| initialize $stateName:ident := $literal:str) => do
          let destination := stateName.getId.toString
          match schema.find? (·.1 == destination) with
          | some (_, .opaqueString) | some (_, .cell .opaqueString) => do
            let typeTerm ← `(Noctium.ConstructorType.opaqueString)
            let valueTerm ← `(Noctium.ConstructorValue.opaqueStringLiteral $(stringTerm literal.getString))
            pure (destination, typeTerm, valueTerm)
          | some _ => throwErrorAt literal "string literals initialize only OpaqueString cells"
          | none => throwErrorAt stateName s!"constructor initializes unknown state '{destination}'"
        | _ => throwErrorAt initializer "unsupported constructor initializer"
      if initializedNames.contains destination then
        throwErrorAt initializer (duplicateInitializer destination)
      if orderedActionTerms.any fun term => (cellReads term.raw).contains destination then
        throwErrorAt initializer s!"a step above reads '{destination}', but `initialize {destination}` runs before every step, so that step sees the new value. Put `initialize {destination}` above the step that reads it"
      initializedNames := destination :: initializedNames
      initializerTerms := initializerTerms.push
        (← `(Noctium.ConstructorInitializer.mk $(stringTerm destination) $typeTerm $valueTerm))
  let parameters := parameterTerms
  let initializers := initializerTerms
  let mapInserts := if hasOrderedActions then #[] else mapInsertTerms
  let actions := if hasOrderedActions then orderedActionTerms else #[]
  let counterIncrements := counterIncrementTerms
  let listPushes := listPushTerms
  let setInserts := setInsertTerms
  `(some (Noctium.Constructor.mk [$parameters,*] [$initializers,*] [$mapInserts,*]
    [$counterIncrements,*] [$listPushes,*] [$setInserts,*] [$actions,*] $witnessTerm))

private def checkMerkleLeafWidth (source : Syntax) (fields : List Ty) : CommandElabM Unit := do
  let widths ← fields.mapM fun ty =>
    match merkleLeafWidth ty with
    | some width => pure width
    | none => throwErrorAt source "MerkleTree leaves require Native, Bool, bounded UInt, fixed Bytes, JubjubPoint or a foreign curve value"
  unless widths.sum + 6 ≤ Noctium.maxByteOperationLength do
    throwErrorAt source s!"MerkleTree leaf exceeds the maximum preimage length of {Noctium.maxByteOperationLength}"

private def readMerkleSpec (spec : TSyntax `nlmerklespec) : CommandElabM (Nat × MerkleLeafType) := do
  let (depth, leaf) ← match spec with
    | `(nlmerklespec| $depth:num $[of $leaf:nltype]?) => do
      let leafType ← match leaf with
        | none => pure (MerkleLeafType.scalar Ty.native)
        | some source => do
          let enumeration? ← match source with
            | `(nltype| $enumName:ident) => do
              let registry := noctiumNominalEnumTypeRegistry.getState (← getEnv)
              let current := ((← getCurrNamespace) ++ enumName.getId).toString
              pure ((registry.find? (·.1 == current) <|>
                registry.find? (·.1 == enumName.getId.toString)).map Prod.snd)
            | _ => pure none
          match enumeration? with
          | some enumeration => do
            unless enumeration.maximum < 256 do
              throwErrorAt source "MerkleTree fieldless enum leaves require a one-byte ordinal"
            checkMerkleLeafWidth spec [enumeration.valueType]
            pure (.enumeration enumeration)
          | none => do
            let ty ← readTy source
            checkMerkleLeafWidth spec [ty]
            pure (.scalar ty)
      pure (depth.getNat, leafType)
    | `(nlmerklespec| $depth:num of struct $name:ident { $fields:nlmerkleafield* }) => do
      let id := name.getId.toString
      let mut layoutFields : Array Types.Field := #[]
      let mut nestedDeclarations : Array Types.StructDecl := #[]
      let mut leafFields : Array (String × Ty) := #[]
      for field in fields do
        let (layoutField, nested, leaves) ← readMerkleCompositeField id "" field
        layoutFields := layoutFields.push layoutField
        for declaration in nested do
          nestedDeclarations := nestedDeclarations.push declaration
        for leaf in leaves do
          leafFields := leafFields.push leaf
      let flattenedFields := leafFields.toList
      checkMerkleLeafWidth spec (flattenedFields.map Prod.snd)
      let environment : Types.CompositeEnv := {
        structures := {id, fields := layoutFields.toList} :: nestedDeclarations.toList
      }
      match Types.checkedLayout Types.defaultLimits environment (.structure id) with
      | .ok _ => pure (depth.getNat, MerkleLeafType.record flattenedFields)
      | .error diagnostic => throwErrorAt spec diagnostic.message
    | _ => throwErrorAt spec "expected a MerkleTree depth and optional leaf type"
  unless 2 ≤ depth && depth ≤ 32 do
    throwErrorAt spec "MerkleTree depth must be between 2 and 32"
  pure (depth, leaf)

private def merkleDeclaration? (state : TSyntax `nlstate) :
    Option (TSyntax `ident × List (TSyntax `nltype) × TSyntax `nlmerklespec × _root_.Bool) :=
  match state with
  | `(nlstate| merkleTree $id:ident : $spec:nlmerklespec) => some (id, [], spec, Bool.false)
  | `(nlstate| historicMerkleTree $id:ident : $spec:nlmerklespec) => some (id, [], spec, Bool.true)
  | `(nlstate| tree $id:ident : $key:nltype => MerkleTree $spec:nlmerklespec) =>
    some (id, [key], spec, Bool.false)
  | `(nlstate| tree $id:ident : $key:nltype => HistoricMerkleTree $spec:nlmerklespec) =>
    some (id, [key], spec, Bool.true)
  | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => MerkleTree $spec:nlmerklespec) =>
    some (id, [outer, inner], spec, Bool.false)
  | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => HistoricMerkleTree $spec:nlmerklespec) =>
    some (id, [outer, inner], spec, Bool.true)
  | _ => none

private def elaborateMerkleState (keys : List (TSyntax `nltype)) (depth : Nat)
    (historic : _root_.Bool) : CommandElabM (StateKind × TSyntax `term) := do
  if keys.isEmpty then
    if historic then
      return (.historicMerkleTree depth, ← `(Noctium.StateKind.historicMerkleTree $(natTerm depth)))
    return (.merkleTree depth, ← `(Noctium.StateKind.merkleTree $(natTerm depth)))
  let historyTerm ← if historic then `(Bool.true) else `(Bool.false)
  let mut schema := LedgerValueType.merkleTree depth historic
  let mut term ← `(Noctium.LedgerValueType.merkleTree $(natTerm depth) $historyTerm)
  for key in keys.reverse do
    let keyTy ← readTy key
    schema := .map keyTy schema
    term ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy) $term)
  pure (.tree schema, ← `(Noctium.StateKind.tree $term))

private def coinRecordFields : CommandElabM (TSyntaxArray `nlcompositefield) := do
  let nonce := mkIdent `nonce
  let color := mkIdent `color
  let value := mkIdent `value
  pure #[← `(nlcompositefield| $nonce:ident : Bytes32), ← `(nlcompositefield| $color:ident : Bytes32),
    ← `(nlcompositefield| $value:ident : UInt 128)]

private partial def expandCoinRecordTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlmaprecordtail → CommandElabM (Option (TSyntax `nlmaprecordtail))
  | `(nlmaprecordtail| $coin:ident) => do
    unless coin.getId == `Coin do
      throwErrorAt coin "expected 'Coin' or 'struct {coin.getId} \{ ... }' as the Map value"
    some <$> `(nlmaprecordtail| struct $coin:ident { $fields* })
  | `(nlmaprecordtail| $kind:ident $coin:ident) => do
    unless coin.getId == `Coin do throwErrorAt coin "expected 'Coin' as the collection element"
    some <$> `(nlmaprecordtail| $kind:ident struct $coin:ident { $fields* })
  | `(nlmaprecordtail| $key:nltype => $tail:nlmaprecordtail) => do
    (← expandCoinRecordTail fields tail).mapM fun tail =>
      `(nlmaprecordtail| $key:nltype => $tail:nlmaprecordtail)
  | _ => pure none

private partial def expandCoinSetTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlmapsettail → CommandElabM (Option (TSyntax `nlmapsettail))
  | `(nlmapsettail| Set $coin:ident) => do
    unless coin.getId == `Coin do throwErrorAt coin "expected 'Coin' as the Set element"
    some <$> `(nlmapsettail| Set struct $coin:ident { $fields* })
  | `(nlmapsettail| $key:nltype => $tail:nlmapsettail) => do
    (← expandCoinSetTail fields tail).mapM fun tail =>
      `(nlmapsettail| $key:nltype => $tail:nlmapsettail)
  | _ => pure none

private partial def expandCoinKeyTail (fields : TSyntaxArray `nlcompositefield) :
    TSyntax `nlrecordmaptail → CommandElabM (Option (TSyntax `nlrecordmaptail))
  | `(nlrecordmaptail| struct $record:ident { $keys:nlcompositefield* } => $value:nltype) => do
    if isNamedType `Coin value then
      let coin := mkIdentFrom value `Coin
      some <$> `(nlrecordmaptail| struct $record:ident { $keys* } => struct $coin:ident { $fields* })
    else pure none
  | `(nlrecordmaptail| $key:nltype => $tail:nlrecordmaptail) => do
    (← expandCoinKeyTail fields tail).mapM fun tail =>
      `(nlrecordmaptail| $key:nltype => $tail:nlrecordmaptail)
  | _ => pure none

private def ledgerAggregateFields (source : TSyntax `nltype)
    (parentName : String := "") (fuel : Nat := Types.defaultLimits.maxExpandedNodes) :
    CommandElabM (Array (Ident × TSyntax `nltype)) := do
  let remaining + 1 := fuel | throwErrorAt source "ledger aggregate exceeds the node limit"
  let indexed := fun (items : Array (TSyntax `nltype)) =>
    items.zipIdx.map fun (item, i) => (s!"item{i}", item)
  let children ← match source with
    | `(nltype| Vector($length:num, $element:nltype)) => do
      unless 0 < length.getNat && length.getNat ≤ Types.defaultLimits.maxExpandedLeaves do
        throwErrorAt length s!"ledger vector length must be between 1 and {Types.defaultLimits.maxExpandedLeaves}"
      pure (indexed (Array.replicate length.getNat element))
    | `(nltype| [$items:nltype,*]) => do
      if items.getElems.isEmpty then throwErrorAt source "ledger tuples require at least one element"
      pure (indexed items.getElems)
    | `(nltype| Maybe($item:nltype)) => pure #[("is_some", ← `(nltype| Bool)), ("value", item)]
    | `(nltype| Either($a:nltype, $b:nltype)) =>
      pure #[("is_left", ← `(nltype| Bool)), ("left", a), ("right", b)]
    | _ => return if parentName.isEmpty then #[] else #[(mkIdentFrom source (.mkSimple parentName), source)]
  let mut fields := #[]
  for (label, ty) in children do
    let path := if parentName.isEmpty then label else parentName ++ "_" ++ label
    fields := fields ++ (← ledgerAggregateFields ty path remaining)
    if fields.size > Types.defaultLimits.maxExpandedLeaves then
      throwErrorAt source "ledger aggregate exceeds the field limit"
  return fields
termination_by structural fuel

private def expandLedgerAggregate (state : TSyntax `nlstate) : CommandElabM (TSyntax `nlstate) := do
  let record := fun (id : Ident) (suffix : String) =>
    mkIdentFrom id (.mkSimple (id.getId.toString ++ suffix))
  let fields := fun (source : TSyntax `nltype) => do
    (← ledgerAggregateFields source).mapM fun (label, ty) =>
      `(nlcompositefield| $label:ident : $ty:nltype)
  let leaf := fun (id : Ident) (depth : TSyntax `num) (source : TSyntax `nltype) => do
    let items ← (← ledgerAggregateFields source).mapM fun (label, ty) =>
      `(nlmerkleafield| $label:ident : $ty:nltype)
    if items.isEmpty then return none
    return some (← `(nlmerklespec| $depth:num of struct $(record id "Leaf"):ident { $items* }))
  match state with
  | `(nlstate| cell $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| cell $id:ident : struct $(record id "Value"):ident { $fs* })
  | `(nlstate| sealed cell $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| sealed cell $id:ident : struct $(record id "Value"):ident { $fs* })
  | `(nlstate| set $_:ident : Vector($_:num, Native)) => return state
  | `(nlstate| set $id:ident : $ty:nltype) =>
    let fs ← fields ty
    if fs.isEmpty then return state
    `(nlstate| set $id:ident : struct $(record id "Key"):ident { $fs* })
  | `(nlstate| map $id:ident : $k:nltype => $v:nltype) =>
    let vs ← fields v
    if let `(nltype| Vector($_:num, Native)) := k then
      if vs.isEmpty then return state
      return ← `(nlstate| map $id:ident : $k:nltype => struct $(record id "Value"):ident { $vs* })
    let ks ← fields k
    let key := record id "Key"
    let value := record id "Value"
    if ks.isEmpty && vs.isEmpty then return state
    if ks.isEmpty then return ← `(nlstate| tree $id:ident : $k:nltype => struct $value:ident { $vs* })
    if vs.isEmpty then return ← `(nlstate| tree $id:ident : struct $key:ident { $ks* } => $v:nltype)
    `(nlstate| tree $id:ident : struct $key:ident { $ks* } => struct $value:ident { $vs* })
  | `(nlstate| merkleTree $id:ident : $depth:num of $ty:nltype) =>
    let some spec ← leaf id depth ty | return state
    `(nlstate| merkleTree $id:ident : $spec:nlmerklespec)
  | `(nlstate| historicMerkleTree $id:ident : $depth:num of $ty:nltype) =>
    let some spec ← leaf id depth ty | return state
    `(nlstate| historicMerkleTree $id:ident : $spec:nlmerklespec)
  | _ => return state

private def expandCoinState (state : TSyntax `nlstate) :
    CommandElabM (TSyntax `nlstate × Option String) := do
  let fields ← coinRecordFields
  let coin := mkIdent `Coin
  let isCoin := isNamedType `Coin
  let expanded : Option (TSyntax `ident × TSyntax `nlstate) ← match state with
    | `(nlstate| cell $id:ident : $value:nltype) =>
      if isCoin value then pure (some (id, ← `(nlstate| cell $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| set $id:ident : $value:nltype) =>
      if isCoin value then pure (some (id, ← `(nlstate| set $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| $kind:ident $id:ident : $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| $kind:ident $id:ident : struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $kind:ident $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => $kind:ident struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => Set $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $key:nltype => Set struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $kind:ident $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $kind:ident struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => Set $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => Set struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype =>
          struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $tail:nlmaprecordtail) => do
      (← expandCoinRecordTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $c:nltype => $tail:nlmaprecordtail))
    | `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $tail:nlmapsettail) => do
      (← expandCoinSetTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $a:nltype => $b:nltype => $tail:nlmapsettail))
    | `(nlstate| tree $id:ident : struct $record:ident { $keys:nlcompositefield* } => $value:nltype) =>
      if isCoin value then
        pure (some (id, ← `(nlstate| tree $id:ident : struct $record:ident { $keys* } =>
          struct $coin:ident { $fields* })))
      else pure none
    | `(nlstate| tree $id:ident : $key:nltype => $tail:nlrecordmaptail) => do
      (← expandCoinKeyTail fields tail).mapM fun tail => do
        pure (id, ← `(nlstate| tree $id:ident : $key:nltype => $tail:nlrecordmaptail))
    | _ => pure none
  match expanded with
  | some (id, expandedState) =>
    pure (⟨expandedState.raw.setInfo state.raw.getHeadInfo⟩, some id.getId.toString)
  | none => pure (state, none)

private def nestedRecordSetSchema (keyTy : Ty)
    (environment : Types.CompositeEnv) (recordType : Types.CompositeType)
    (environmentTerm recordTypeTerm : TSyntax `term) (source : TSyntax `nlstate) :
    CommandElabM (LedgerValueType × TSyntax `term) := do
  match LedgerValueType.recordSetKeyFields environment recordType with
  | .error message => throwErrorAt source message
  | .ok _ => pure ()
  let keyTerm ← tyTerm keyTy
  let schema := LedgerValueType.map keyTy (.recordSet environment recordType)
  let term ← `(Noctium.LedgerValueType.map $keyTerm
    (Noctium.LedgerValueType.recordSet $environmentTerm $recordTypeTerm))
  pure (schema, term)

private partial def readMapRecordTail (tail : TSyntax `nlmaprecordtail) :
    CommandElabM (List Ty × _root_.Bool × TSyntax `ident × Array (TSyntax `nlcompositefield)) := do
  match tail with
  | `(nlmaprecordtail| struct $record:ident { $recordFields:nlcompositefield* }) =>
    pure ([], _root_.Bool.false, record, recordFields)
  | `(nlmaprecordtail| $kind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
    unless kind.getId.toString == "List" do
      throwErrorAt kind "unsupported recursive tree value declaration"
    pure ([], _root_.Bool.true, record, recordFields)
  | `(nlmaprecordtail| $key:nltype => $rest:nlmaprecordtail) => do
    let keyTy ← readTy key
    let (restTypes, asList, record, recordFields) ← readMapRecordTail rest
    pure (keyTy :: restTypes, asList, record, recordFields)
  | _ => throwErrorAt tail "expected a nested Map key or record leaf"

private inductive RecordMapTailValue where
  | scalar (source : TSyntax `nltype)
  | composite (record : TSyntax `ident) (fields : Array (TSyntax `nlcompositefield))

private partial def readRecordMapTail (tail : TSyntax `nlrecordmaptail) :
    CommandElabM (List (TSyntax `nltype) × TSyntax `ident ×
      Array (TSyntax `nlcompositefield) × RecordMapTailValue) := do
  match tail with
  | `(nlrecordmaptail| struct $record:ident { $recordFields:nlcompositefield* }
      => $valueType:nltype) =>
    pure ([], record, recordFields, .scalar valueType)
  | `(nlrecordmaptail| struct $keyRecord:ident { $keyFields:nlcompositefield* }
      => struct $valueRecord:ident { $valueFields:nlcompositefield* }) =>
    pure ([], keyRecord, keyFields, .composite valueRecord valueFields)
  | `(nlrecordmaptail| $key:nltype => $rest:nlrecordmaptail) => do
    let (parentTypes, record, recordFields, value) ← readRecordMapTail rest
    pure (key :: parentTypes, record, recordFields, value)
  | _ => throwErrorAt tail "expected a nested Map key followed by a record key and value"

private def readCollectionScalarSourceType (source : TSyntax `nltype)
    (allowNominalField : _root_.Bool := _root_.Bool.false) : CommandElabM CircuitSourceType := do
  let sourceType ← readCircuitSourceType source allowNominalField _root_.Bool.true
  unless sourceType.contractRef.isNone do
    throwErrorAt source "typed contract references are not supported in scalar Maps or Sets"
  pure sourceType

private partial def readMapSetTail (tail : TSyntax `nlmapsettail) :
    CommandElabM (List Ty × TSyntax `ident × Array (TSyntax `nlcompositefield)) := do
  match tail with
  | `(nlmapsettail| Set struct $record:ident { $recordFields:nlcompositefield* }) =>
    pure ([], record, recordFields)
  | `(nlmapsettail| $key:nltype => $rest:nlmapsettail) => do
    let keyTy ← readTy key
    let (restTypes, record, recordFields) ← readMapSetTail rest
    pure (keyTy :: restTypes, record, recordFields)
  | _ => throwErrorAt tail "expected a nested Map key or record Set leaf"

private def checkedRootNativeVectorKeyLayout (length : Nat) (source : TSyntax `nlstate)
    (label : String) :
    CommandElabM (Types.CompositeEnv × Types.CompositeType × TSyntax `term × TSyntax `term) := do
  unless 0 < length && length ≤ Types.defaultLimits.maxVectorLength do
    throwErrorAt source
      s!"root {label} length must be between 1 and {Types.defaultLimits.maxVectorLength}"
  let environment : Types.CompositeEnv := {}
  let compositeType : Types.CompositeType := .vector length (.scalar .native)
  let environmentTerm ← `(({} : Noctium.Types.CompositeEnv))
  let nativeType ← tyTerm .native
  let compositeTypeTerm ← `(Noctium.Types.CompositeType.vector $(natTerm length)
    (Noctium.Types.CompositeType.scalar $nativeType))
  match LedgerValueType.ledgerRecordFields environment compositeType with
  | .error message => throwErrorAt source message
  | .ok fields =>
    unless fields.length == length && fields.all (fun field => field.2 == .native) do
      throwErrorAt source s!"root {label} layout does not match its Native width"
  pure (environment, compositeType, environmentTerm, compositeTypeTerm)

private def importedModuleTypeInfo? (source : TSyntax `nltype) : CommandElabM
    (Option (Name × Modules.TypeInfo)) := do
  let `(nltype| $alias:ident) := source | return none
  let name := alias.getId.eraseMacroScopes
  let current := (← getCurrNamespace) ++ name
  let registry := noctiumImportedModuleTypeRegistry.getState (← getEnv)
  if let some (_, info) := registry.find? (·.1 == current.toString) then
    return some (current, info)
  return (registry.find? (·.1 == name.toString)).map fun (_, info) => (name, info)

private def importedRecordSetSchema? (source : TSyntax `nltype) : CommandElabM
    (Option (LedgerValueType × TSyntax `term × List (String × CircuitSourceType))) := do
  let some (alias, info) ← importedModuleTypeInfo? source | return none
  let .structure _ := info.value | return none
  let fields ← match LedgerValueType.recordSetKeyFields info.environment info.value with
    | .ok fields => pure fields
    | .error message => throwErrorAt source message
  let sourceFields := fields.map fun (fieldName, fieldType) =>
    let nominalField := (info.nominalFieldPaths.lookup [fieldName]).map fun identity =>
      {name := identity}
    (fieldName, {type := fieldType, nominalField})
  let typeInfo := mkIdent alias
  let environmentTerm ← `(($typeInfo).environment)
  let typeTerm ← `(($typeInfo).value)
  let valueSchema := LedgerValueType.recordSet info.environment info.value
  let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $typeTerm)
  return some (valueSchema, valueTerm, sourceFields)

private def checkEntryName (names : List Name) (id : Ident) : CommandElabM Unit := do
  if names.contains id.getId then
    throwErrorAt id s!"Entry '{id.getId}' is already declared.\nhelp: Give each entry a unique name and update its callers."

/-- Source checks and the emitted entry use the same resolved circuit. -/
private def entryCircuit (circuit : Ident) : CommandElabM CircuitInfo := do
  let name ← try liftCoreM <| resolveGlobalConstNoOverload circuit
    catch _ => throwErrorAt circuit "entrypoint requires a registered Noctium circuit"
  let some info := (circuitRegistry.getState (← getEnv)).find? (·.declName == name)
    | throwErrorAt circuit "entrypoint requires a registered Noctium circuit"
  unless info.stateNominalFieldCells.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal Field Cell circuit to its contract"
  unless info.stateNominalFieldMapKeys.isEmpty && info.stateNominalFieldMapValues.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal Field Map circuit to its contract"
  unless info.stateNominalUIntCells.isEmpty && info.stateNominalUIntMaps.isEmpty do
    throwErrorAt circuit "use 'entry from' to bind a structured nominal UInt circuit to its contract"
  return info

private def checkLedgerFunctionBody (body : Array (TSyntax `nlstatement)) : CommandElabM Unit := do
  for statement in body do
    for step in statement.raw.topDown do
      match step with
      | `(nlstatement| $_:ident($_:ident,*)) =>
        throwErrorAt step "nested ledger function calls are unsupported"
      | `(nlstatement| $effect:nleffect) =>
        match effect with
        | `(nleffect| read $_:nlpath as $_:ident)
        | `(nleffect| write $_:ident := $_:nlexpr)
        | `(nleffect| increment $_:nlpath by $_:nlexpr)
        | `(nleffect| $_:ident $_:nlpath to $_:nlexpr)
        | `(nleffect| decrement $_:nlpath by $_:nlexpr)
        | `(nleffect| assert $_:nlexpr, $_:str) => pure ()
        | _ => throwErrorAt step "unsupported ledger function operation"
      | _ => pure ()

@[command_elab contractCommand] unsafe def elabContract : CommandElab := fun stx => elaborateDeclaration stx do
  match stx with
  | `(noctium_contract $name:ident where $states:nlstate* $entries:nlentry* end) =>
    let expandedStates ← states.mapM fun state => do expandCoinState (← expandLedgerAggregate state)
    let states : TSyntaxArray `nlstate := expandedStates.map (·.1)
    let coinState := expandedStates.toList.filterMap (·.2)
    let mut stateTerms : Array (TSyntax `term) := #[]
    let mut schema : List (String × StateKind) := []
    let mut nominalUIntCells : List (String × NominalUIntType) := []
    let mut nominalFieldCells : List (String × NominalFieldType) := []
    let mut nominalUIntLists : List (String × NominalUIntType) := []
    let mut nominalCollections : List (String × CollectionNominals) := []
    let mut contractRefState : List (String × Name) := []
    let mut recordFieldTypes : List (String × List (String × CircuitSourceType)) := []
    let mut recordKeyFieldTypes : List (String × List (String × CircuitSourceType)) := []
    let mut merkleLeafTypes : List (String × MerkleLeafType) := []
    let mut concreteSchema : List StateDecl := []
    let mut stateDeclarations : Array (TSyntax `nlstate) := #[]
    let mut constructorSyntax? : Option (TSyntax `nlstate) := none
    for state in states do
      match state with
      | `(nlstate| constructor from $_:ident entry $_:str)
      | `(nlstate| constructor($_:nlconstructorparam,*) where $_:nlconstructorinit* end) =>
        if constructorSyntax?.isSome then throwErrorAt state "duplicate constructor declaration"
        constructorSyntax? := some state
      | _ => stateDeclarations := stateDeclarations.push state
    for state in stateDeclarations do
      let merkle ← (merkleDeclaration? state).mapM fun (id, keys, spec, historic) => do
        let (depth, ty) ← readMerkleSpec spec
        let (kind, term) ← elaborateMerkleState keys depth historic
        pure (id, kind, term, ty)
      if let some (id, _, _, ty) := merkle then
        merkleLeafTypes := (id.getId.toString, ty) :: merkleLeafTypes
      let (id, kind, term) ← if let some (id, kind, term, _) := merkle then pure (id, kind, term) else match state with
        | `(nlstate| set $id:ident : Vector($length:num, $element:nltype)) => do
          let element ← readCircuitSourceType element
          unless element.type == .native && element.nominalUInt.isNone do
            throwErrorAt state "root Set vectors require Native elements"
          let length := length.getNat
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Set vector"
          let valueSchema := LedgerValueType.recordSet environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| set $id:ident : struct $record:ident { $recordFields:nlcompositefield* })
        | `(nlstate| sealed set $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), sourceFields) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if sourceFields.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if sourceFields.any (fun (_, field) => field.nominalUInt.isSome) then
            throwErrorAt state "nominal UInt record fields are unsupported for this ledger layout"
          match LedgerValueType.recordSetKeyFields environment compositeType with
          | .ok _ =>
            unless sourceFields.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, sourceFields) :: recordKeyFieldTypes
            let valueSchema := LedgerValueType.recordSet environment compositeType
            let valueTerm ← `(Noctium.LedgerValueType.recordSet $environmentTerm $compositeTypeTerm)
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          | .error message => throwErrorAt state message
        | `(nlstate| tree $id:ident : struct $record:ident { $recordFields:nlcompositefield* } => $valueType:nltype) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          match LedgerValueType.recordMapKeyFields environment compositeType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          let valueSource ← readCircuitSourceType valueType
          let valueTy := valueSource.type
          if let some interface := valueSource.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if valueSource.nominalUInt.isSome then
            nominalCollections := (id.getId.toString, {scalarValue := valueSource.nominalUInt}) ::
              nominalCollections
          let valueSchema := LedgerValueType.recordMapKey environment compositeType valueTy
          let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
            $environmentTerm $compositeTypeTerm $(← tyTerm valueTy))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : struct $keyRecord:ident { $keyFields:nlcompositefield* } =>
            struct $valueRecord:ident { $valueFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName keyRecord keyFields state
              _root_.Bool.false _root_.Bool.true
          let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm), sourceValues) ←
            elaborateTypedLedgerRecord contractName valueRecord valueFields state
              _root_.Bool.false _root_.Bool.true
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          unless sourceValues.isEmpty do
            recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
          match LedgerValueType.recordMapKeyFields keyEnvironment keyType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          match LedgerValueType.mapRecordFields valueEnvironment valueType with
          | .error message => throwErrorAt state message
          | .ok _ => pure ()
          let valueSchema := LedgerValueType.recordMapComposite
            keyEnvironment keyType valueEnvironment valueType
          let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
            $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| cell $id:ident : struct $record:ident { $recordFields:nlcompositefield* })
        | `(nlstate| sealed cell $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.true _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          match LedgerValueType.cellRecordFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          let valueSchema := LedgerValueType.composite environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| sealed cell $id:ident : $ty:nltype) => do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntCells := nominalUIntCells ++ [(id.getId.toString, nominalUInt)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldCells := (id.getId.toString, nominalField) :: nominalFieldCells
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if t == .opaqueString then
            pure (id, StateKind.opaqueString, ← `(Noctium.StateKind.opaqueString))
          else
            pure (id, StateKind.cell t, ← `(Noctium.StateKind.cell $(← tyTerm t)))
        | `(nlstate| cell $id:ident : $ty:nltype) => do
          let sourceType ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          let t := sourceType.type
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntCells := nominalUIntCells ++ [(id.getId.toString, nominalUInt)]
          if let some nominalField := sourceType.nominalField then
            nominalFieldCells := (id.getId.toString, nominalField) :: nominalFieldCells
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          pure (id, StateKind.cell t, ← `(Noctium.StateKind.cell $(← tyTerm t)))
        | `(nlstate| map $id:ident : Vector($length:num, $element:nltype) =>
            struct $record:ident { $recordFields:nlcompositefield* }) => do
          let elementSource ← readCircuitSourceType element
          unless elementSource.type == .native && elementSource.nominalUInt.isNone do
            throwErrorAt state "root Map vector keys require Native elements"
          let length := length.getNat
          let (keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Map vector key"
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm),
              sourceValues) ← elaborateTypedLedgerRecord contractName record recordFields state
                _root_.Bool.false _root_.Bool.true
          unless sourceValues.isEmpty do
            recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
          match LedgerValueType.mapRecordFields valueEnvironment valueType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          let valueSchema := LedgerValueType.recordMapComposite
            keyEnvironment keyType valueEnvironment valueType
          let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
            $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| map $id:ident : Vector($length:num, $element:nltype) => $valueType:nltype) => do
          let elementSource ← readCircuitSourceType element
          unless elementSource.type == .native && elementSource.nominalUInt.isNone do
            throwErrorAt state "root Map vector keys require Native elements"
          let length := length.getNat
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            checkedRootNativeVectorKeyLayout length state "Map vector key"
          let valueSource ← readCircuitSourceType valueType
          let valueTy := valueSource.type
          if let some interface := valueSource.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          if valueSource.nominalUInt.isSome then
            nominalCollections := (id.getId.toString, {scalarValue := valueSource.nominalUInt}) ::
              nominalCollections
          let valueSchema := LedgerValueType.recordMapKey environment compositeType valueTy
          let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
            $environmentTerm $compositeTypeTerm $(← tyTerm valueTy))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| sealed map $id:ident : $key:nltype => $value:nltype)
        | `(nlstate| map $id:ident : $key:nltype => $value:nltype) => do
          let key ← readCollectionScalarSourceType key _root_.Bool.true
          let value ← readCollectionScalarSourceType value _root_.Bool.true
          let nominal : CollectionNominals := {
            pathKeys := [key.nominalUInt]
            pathFieldKeys := [key.nominalField]
            scalarValue := value.nominalUInt
            scalarFieldValue := value.nominalField}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          pure (id, StateKind.map key.type value.type,
            ← `(Noctium.StateKind.map $(← tyTerm key.type) $(← tyTerm value.type)))
        | `(nlstate| sealed counter $id:ident) =>
          pure (id, StateKind.tree .counter,
            ← `(Noctium.StateKind.tree Noctium.LedgerValueType.counter))
        | `(nlstate| sealed set $id:ident : $key:nltype)
        | `(nlstate| set $id:ident : $key:nltype) => do
          if let some (recordSchema, term, fieldTypes) ← importedRecordSetSchema? key then
            unless fieldTypes.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
            pure (id, StateKind.tree recordSchema, ← `(Noctium.StateKind.tree $term))
          else
            let memberSource ← readCollectionScalarSourceType key _root_.Bool.true
            let nominal : CollectionNominals := {
              pathKeys := [memberSource.nominalUInt]
              pathFieldKeys := [memberSource.nominalField]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let keyTy := memberSource.type
            pure (id, StateKind.tree (.set keyTy), ← `(Noctium.StateKind.tree
              (Noctium.LedgerValueType.set $(← tyTerm keyTy))))
        | `(nlstate| sealed $listKind:ident $id:ident : $element:nltype) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "expected a sealed scalar List declaration"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          let (kind, term) ← elaborateScalarListDecl [] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $key:nltype => Set $memberType:nltype) => do
          let mapKey ← readCollectionScalarSourceType key
          let mapKeyTy := mapKey.type
          let mapKeyTerm ← tyTerm mapKeyTy
          if let some (memberSchema, memberTerm, fieldTypes) ←
              importedRecordSetSchema? memberType then
            unless fieldTypes.isEmpty do
              recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
            let nominal : CollectionNominals := {pathKeys := [mapKey.nominalUInt]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let valueSchema := LedgerValueType.map mapKeyTy memberSchema
            let valueTerm ← `(Noctium.LedgerValueType.map $mapKeyTerm $memberTerm)
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else
            let memberSource ← readCollectionScalarSourceType memberType
            let nominal : CollectionNominals := {
              pathKeys := [mapKey.nominalUInt, memberSource.nominalUInt]}
            unless nominal.isEmpty do
              nominalCollections := (id.getId.toString, nominal) :: nominalCollections
            let memberTy := memberSource.type
            let memberTerm ← tyTerm memberTy
            let valueSchema := LedgerValueType.map mapKeyTy (.set memberTy)
            let valueTerm ← `(Noctium.LedgerValueType.map $mapKeyTerm
              (Noctium.LedgerValueType.set $memberTerm))
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => Set $memberType:nltype) => do
          let outer ← readCollectionScalarSourceType outer
          let inner ← readCollectionScalarSourceType inner
          let memberSource ← readCollectionScalarSourceType memberType
          let nominal : CollectionNominals := {
            pathKeys := [outer.nominalUInt, inner.nominalUInt, memberSource.nominalUInt]}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          let outerTy := outer.type
          let innerTy := inner.type
          let memberTy := memberSource.type
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let memberTerm ← tyTerm memberTy
          let valueSchema := LedgerValueType.map outerTy (.map innerTy (.set memberTy))
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.set $memberTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| numberedSet $id:ident : $sourceTy:nltype) => do
          let ty ← readTy sourceTy
          pure (id, StateKind.tree (.numberedSet ty),
            ← `(Noctium.StateKind.tree (Noctium.LedgerValueType.numberedSet $(← tyTerm ty))))
        | `(nlstate| counter $id:ident) =>
          pure (id, StateKind.tree .counter, ← `(Noctium.StateKind.tree Noctium.LedgerValueType.counter))
        | `(nlstate| tree $id:ident : $key:nltype => Counter) => do
          let keyTy ← readTy key
          let keyTerm ← tyTerm keyTy
          let valueSchema := LedgerValueType.map keyTy .counter
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree
            (Noctium.LedgerValueType.map $keyTerm Noctium.LedgerValueType.counter)))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => Counter) => do
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueSchema := LedgerValueType.map outerTy (.map innerTy .counter)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree
            (Noctium.LedgerValueType.map $outerTerm
              (Noctium.LedgerValueType.map $innerTerm Noctium.LedgerValueType.counter))))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $third:nltype => $value:nltype) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let thirdTy ← readTy third
          let valueTy ← readTy value
          unless firstTy == .bytes 32 && secondTy == .bytes 32 &&
              thirdTy == .bytes 32 && valueTy == .opaqueString do
            throwErrorAt state "three-key scalar trees currently support only Bytes32 => Bytes32 => Bytes32 => OpaqueString"
          let valueSchema := LedgerValueType.map firstTy
            (.map secondTy (.map thirdTy (.scalar valueTy)))
          let firstTerm ← tyTerm firstTy
          let secondTerm ← tyTerm secondTy
          let thirdTerm ← tyTerm thirdTy
          let valueTerm ← tyTerm valueTy
          let schemaTerm ← `(Noctium.LedgerValueType.map $firstTerm
            (Noctium.LedgerValueType.map $secondTerm
              (Noctium.LedgerValueType.map $thirdTerm
                (Noctium.LedgerValueType.scalar $valueTerm))))
          pure (id, StateKind.tree valueSchema,
            ← `(Noctium.StateKind.tree $schemaTerm))
        | `(nlstate| tree $id:ident : $key:nltype => struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map keyTy (.composite environment compositeType)
          let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
            (Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => $value:nltype) => do
          let keyTy ← readTy key
          let valueTy ← readTy value
          unless keyTy == .bytes 32 && (valueTy == .opaqueBytes || valueTy == .opaqueString) do
            throwErrorAt state "single-key scalar trees currently support only Bytes32 => OpaqueBytes or OpaqueString"
          let valueSchema := LedgerValueType.map keyTy (.scalar valueTy)
          let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
            (Noctium.LedgerValueType.scalar $(← tyTerm valueTy)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => struct $record:ident { $recordFields:nlcompositefield* }) => do
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.composite environment compositeType))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $tail:nlmapsettail) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let (tailTypes, record, recordFields) ← readMapSetTail tail
          let keyTypes := [firstTy, secondTy] ++ tailTypes
          let some finalKey := keyTypes.getLast?
            | throwErrorAt state "nested record Set requires at least two Map keys"
          let contractName := (← getCurrNamespace) ++ name.getId
          let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
            elaborateNamedRecord contractName record recordFields state
          let (leafSchema, leafTerm) ← nestedRecordSetSchema finalKey environment compositeType
            environmentTerm compositeTypeTerm state
          let parentTypes := keyTypes.dropLast
          let valueSchema := parentTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) leafSchema
          let mut valueTerm := leafTerm
          for keyType in parentTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $first:nltype => $second:nltype =>
            $third:nltype => $tail:nlmaprecordtail) => do
          let firstTy ← readTy first
          let secondTy ← readTy second
          let thirdTy ← readTy third
          let (tailTypes, asList, record, recordFields) ← readMapRecordTail tail
          let keyTypes := [firstTy, secondTy, thirdTy] ++ tailTypes
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let leafSchema := if asList then LedgerValueType.«list» environment compositeType
            else .composite environment compositeType
          let valueSchema := keyTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) leafSchema
          let mut valueTerm ← if asList then
            `(Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)
          else
            `(Noctium.LedgerValueType.composite $environmentTerm $compositeTypeTerm)
          for keyType in keyTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $outer:nltype => $tail:nlrecordmaptail) => do
          let outerTy ← readTy outer
          let (restTypes, keyRecord, keyFields, valueDecl) ← readRecordMapTail tail
          let parentTypes ← restTypes.mapM readTy
          let parentTypes := outerTy :: parentTypes
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((keyEnvironment, keyType, keyEnvironmentTerm, keyTypeTerm), sourceKeys) ←
            elaborateTypedLedgerRecord contractName keyRecord keyFields state
          unless sourceKeys.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, sourceKeys) :: recordKeyFieldTypes
          let (recordValueSchema, recordValueTerm) ← match valueDecl with
            | .scalar valueType => do
              let valueSource ← readCircuitSourceType valueType
              if let some interface := valueSource.contractRef then
                contractRefState := (id.getId.toString, interface) :: contractRefState
              if valueSource.nominalUInt.isSome then
                nominalCollections := (id.getId.toString,
                  {scalarValue := valueSource.nominalUInt}) :: nominalCollections
              let valueSchema := LedgerValueType.recordMapKey
                keyEnvironment keyType valueSource.type
              let valueTy ← tyTerm valueSource.type
              let valueTerm ← `(Noctium.LedgerValueType.recordMapKey
                $keyEnvironmentTerm $keyTypeTerm $valueTy)
              pure (valueSchema, valueTerm)
            | .composite valueRecord valueFields => do
              let ((valueEnvironment, valueType, valueEnvironmentTerm, valueTypeTerm),
                  sourceValues) ← elaborateTypedLedgerRecord contractName valueRecord valueFields state
                    _root_.Bool.false _root_.Bool.true
              unless sourceValues.isEmpty do
                recordFieldTypes := (id.getId.toString, sourceValues) :: recordFieldTypes
              match LedgerValueType.mapRecordFields valueEnvironment valueType with
              | .ok _ => pure ()
              | .error message => throwErrorAt state message
              let valueSchema := LedgerValueType.recordMapComposite
                keyEnvironment keyType valueEnvironment valueType
              let valueTerm ← `(Noctium.LedgerValueType.recordMapComposite
                $keyEnvironmentTerm $keyTypeTerm $valueEnvironmentTerm $valueTypeTerm)
              pure (valueSchema, valueTerm)
          match LedgerValueType.recordMapKeyFieldsAtDepth keyEnvironment keyType parentTypes.length with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          let valueSchema := parentTypes.reverse.foldl
            (fun value keyType => LedgerValueType.map keyType value) recordValueSchema
          let mut valueTerm := recordValueTerm
          for keyType in parentTypes.reverse do
            let keyTerm ← tyTerm keyType
            valueTerm ← `(Noctium.LedgerValueType.map $keyTerm $valueTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => Set struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          if fieldTypes.any (fun (_, field) => field.contractRef.isSome) then
            throwErrorAt state "typed contract reference fields are unsupported for this ledger layout"
          if fieldTypes.any (fun (_, field) => field.nominalUInt.isSome) then
            throwErrorAt state "nominal UInt record fields are unsupported for this ledger layout"
          unless fieldTypes.isEmpty do
            recordKeyFieldTypes := (id.getId.toString, fieldTypes) :: recordKeyFieldTypes
          let (valueSchema, valueTerm) ← nestedRecordSetSchema keyTy environment compositeType
            environmentTerm compositeTypeTerm state
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| $listKind:ident $id:ident : struct $record:ident { $recordFields:nlcompositefield* }) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "unsupported recursive List state declaration"
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.true _root_.Bool.true
          match LedgerValueType.listElementFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.«list» environment compositeType
          let valueTerm ← `(Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| tree $id:ident : $key:nltype => $listKind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
          let keyTy ← readTy key
          let contractName := (← getCurrNamespace) ++ name.getId
          if listKind.getId.toString == "List" then
            let nestedCount := nestedRecordFieldCount recordFields
            if nestedCount > 0 then
              unless keyTy == .bytes 32 do
                throwErrorAt state "nested record Lists below one owner require a Bytes32 key"
              unless nestedCount == 1 do
                throwErrorAt state "one-owner record Lists support one nested named field"
            let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
              elaborateTypedLedgerRecord contractName record recordFields state
                _root_.Bool.true _root_.Bool.true
            match LedgerValueType.listElementFields environment compositeType with
            | .ok _ => pure ()
            | .error message => throwErrorAt state message
            if !fieldTypes.isEmpty then
              recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
            let valueSchema := LedgerValueType.map keyTy (.«list» environment compositeType)
            let valueTerm ← `(Noctium.LedgerValueType.map $(← tyTerm keyTy)
              (Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm))
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else if listKind.getId.toString == "Set" then
            let (environment, compositeType, environmentTerm, compositeTypeTerm) ←
              elaborateNamedRecord contractName record recordFields state
            let (valueSchema, valueTerm) ← nestedRecordSetSchema keyTy environment compositeType
              environmentTerm compositeTypeTerm state
            pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
          else
            throwErrorAt listKind "unsupported recursive tree value declaration"
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $listKind:ident struct $record:ident { $recordFields:nlcompositefield* }) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "unsupported recursive tree value declaration"
          let outerTy ← readTy outer
          let innerTy ← readTy inner
          let contractName := (← getCurrNamespace) ++ name.getId
          let ((environment, compositeType, environmentTerm, compositeTypeTerm), fieldTypes) ←
            elaborateTypedLedgerRecord contractName record recordFields state
              _root_.Bool.false _root_.Bool.true
          match LedgerValueType.listElementFields environment compositeType with
          | .ok _ => pure ()
          | .error message => throwErrorAt state message
          if !fieldTypes.isEmpty then
            recordFieldTypes := (id.getId.toString, fieldTypes) :: recordFieldTypes
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.«list» environment compositeType))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← `(Noctium.LedgerValueType.map $outerTerm
            (Noctium.LedgerValueType.map $innerTerm
              (Noctium.LedgerValueType.«list» $environmentTerm $compositeTypeTerm)))
          pure (id, StateKind.tree valueSchema, ← `(Noctium.StateKind.tree $valueTerm))
        | `(nlstate| $listKind:ident $id:ident : $element:nltype) => do
          unless listKind.getId.toString == "list" do
            throwErrorAt listKind "expected a scalar List declaration"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          if let some interface := sourceType.contractRef then
            contractRefState := (id.getId.toString, interface) :: contractRefState
          let (kind, term) ← elaborateScalarListDecl [] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $key:nltype => $listKind:ident $element:nltype) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "expected a List value in the recursive tree"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          unless sourceType.contractRef.isNone do
            throwErrorAt element "typed contract reference Lists require root storage"
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          let (kind, term) ← elaborateScalarListDecl [key] sourceType.type
          pure (id, kind, term)
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $listKind:ident $element:nltype) => do
          unless listKind.getId.toString == "List" do
            throwErrorAt listKind "expected a List value in the recursive tree"
          let sourceType ← readCircuitSourceType element _root_.Bool.false _root_.Bool.true
          unless sourceType.contractRef.isNone do
            throwErrorAt element "typed contract reference Lists require root storage"
          if let some nominalUInt := sourceType.nominalUInt then
            nominalUIntLists := nominalUIntLists ++ [(id.getId.toString, nominalUInt)]
          let (kind, term) ← elaborateScalarListDecl [outer, inner] sourceType.type
          pure (id, kind, term)
        | `(nlstate| sealed tree $id:ident : $outer:nltype => $inner:nltype => $value:nltype)
        | `(nlstate| tree $id:ident : $outer:nltype => $inner:nltype => $value:nltype) => do
          let outer ← readCollectionScalarSourceType outer _root_.Bool.true
          let inner ← readCollectionScalarSourceType inner _root_.Bool.true
          let value ← readCollectionScalarSourceType value _root_.Bool.true
          let nominal : CollectionNominals := {
            pathKeys := [outer.nominalUInt, inner.nominalUInt],
            pathFieldKeys := [outer.nominalField, inner.nominalField],
            scalarValue := value.nominalUInt
            scalarFieldValue := value.nominalField}
          unless nominal.isEmpty do
            nominalCollections := (id.getId.toString, nominal) :: nominalCollections
          let outerTy := outer.type
          let innerTy := inner.type
          let valueTy := value.type
          let valueSchema := LedgerValueType.map outerTy
            (.map innerTy (.scalar valueTy))
          let outerTerm ← tyTerm outerTy
          let innerTerm ← tyTerm innerTy
          let valueTerm ← tyTerm valueTy
          pure (id, StateKind.tree valueSchema, ←
            `(Noctium.StateKind.tree
              (Noctium.LedgerValueType.map $outerTerm
                (Noctium.LedgerValueType.map $innerTerm
                  (Noctium.LedgerValueType.scalar $valueTerm)))))
        | _ => throwErrorAt state "unsupported Noctium state declaration"
      if schema.any (fun p => p.1 == id.getId.toString) then
        throwErrorAt id s!"State '{id.getId}' is already declared.\nhelp: Give each state declaration a unique name and update its uses."
      schema := schema ++ [(id.getId.toString, kind)]
      let isSealed := startsWith "sealed" state
      concreteSchema := concreteSchema ++
        [{name := id.getId.toString, kind, «sealed» := isSealed}]
      let sealedTerm ← if isSealed then `(Bool.true) else `(Bool.false)
      stateTerms := stateTerms.push (← `(({
        name := $(stringTerm id.getId.toString), kind := $term, «sealed» := $sealedTerm,
        span := $(← spanTerm state)} : Noctium.StateDecl)))
    let entryNominalUIntMaps := directNominalUIntMaps schema nominalCollections
    let entryNominalFieldCells := nominalFieldCells.map fun (storage, field) => (storage, field.name)
    let entryNominalFieldMapKeys := directNominalFieldMapLabels schema nominalCollections
      (·.pathFieldKeys.head?.join)
    let entryNominalFieldMapValues := directNominalFieldMapLabels schema nominalCollections
      (·.scalarFieldValue)
    let bindHelper := fun (sourceName : Name) (program : Helpers.Program) => do
      let program := program.withNominalUIntState nominalUIntCells entryNominalUIntMaps
      let program := program.withNominalFieldState entryNominalFieldCells
      let program := program.withNominalFieldMapKeys entryNominalFieldMapKeys
      let program := program.withNominalFieldMapValues entryNominalFieldMapValues
      let sourceTerm := mkCIdent sourceName
      let quoteNominal (nominal : NominalUIntType) : CommandElabM (TSyntax `term) :=
        `(({name := $(stringTerm nominal.name), maximum := $(natTerm nominal.maximum)}
          : Noctium.NominalUIntType))
      let quoteOptionalNominal (nominal : Option NominalUIntType) :
          CommandElabM (TSyntax `term) :=
        match nominal with
        | none => `(none)
        | some label => do `(some $(← quoteNominal label))
      let nominalUIntCellTerms ← nominalUIntCells.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(← quoteNominal nominal)))
      let nominalUIntMapTerms ← entryNominalUIntMaps.toArray.mapM fun (storage, nominalMap) => do
        let key ← quoteOptionalNominal nominalMap.key
        let value ← quoteOptionalNominal nominalMap.value
        `(($(stringTerm storage), ({key := $key, value := $value} : Noctium.NominalUIntMap)))
      let nominalFieldCellTerms ← entryNominalFieldCells.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let nominalFieldMapKeyTerms ← entryNominalFieldMapKeys.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let nominalFieldMapValueTerms ← entryNominalFieldMapValues.toArray.mapM fun (storage, nominal) => do
        `(($(stringTerm storage), $(stringTerm nominal)))
      let taggedProgram ← `(Noctium.Helpers.Program.withNominalFieldMapValues
        (Noctium.Helpers.Program.withNominalFieldMapKeys
          (Noctium.Helpers.Program.withNominalFieldState
            (Noctium.Helpers.Program.withNominalUIntState $sourceTerm
              [$nominalUIntCellTerms,*] [$nominalUIntMapTerms,*])
            [$nominalFieldCellTerms,*])
          [$nominalFieldMapKeyTerms,*])
        [$nominalFieldMapValueTerms,*])
      pure (program, taggedProgram)
    let mut entryTerms : Array (TSyntax `term) := #[]
    let mut entryNames : List Name := []
    let mut interfaceSourceRefs : List CallInterfaceSourceRefs := []
    let mut functions : List LedgerFunction := []
    for entryStx in entries do
      match entryStx with
      | `(nlentry| noctium_function $id:ident ($params:nlfunctionparam,*) : Unit where $body:nlstatement* end) =>
        unless entryNames.isEmpty do throwErrorAt id "declare ledger functions before entries"
        if functions.any (·.name == id.getId) then throwErrorAt id "duplicate ledger function"
        let parameters ← params.getElems.toList.mapM fun (param : TSyntax `nlfunctionparam) => do
          let `(nlfunctionparam| $arg:ident : $ty:nltype) := param | throwUnsupportedSyntax
          let target ← readCircuitSourceType ty _root_.Bool.true _root_.Bool.true
          if target.contractRef.isSome then throwErrorAt ty "ledger functions require scalar parameters"
          pure (arg.getId.toString, target)
        unless uniqueNames (parameters.map Prod.fst) do throwErrorAt id "duplicate ledger function parameter"
        checkLedgerFunctionBody body
        let bindings ← addReferences [] (parameters.map fun (n, ty) => (n, ty.type))
        discard <| elaborateStatements schema none 1 body {
          env := bindings
          nominalUIntBindings := parameters.map fun (n, ty) => (n, ty.nominalUInt)
          nominalFieldBindings := parameters.map fun (n, ty) => (n, ty.nominalField)
          nominalUIntCells, nominalFieldCells, nominalUIntLists, nominalCollections
          contractRefState, recordFieldTypes, recordKeyFieldTypes, merkleLeafTypes, coinState
        } []
        functions := {name := id.getId, parameters, body} :: functions
      | `(nlentry| entry $id:ident uses $circuit:ident $argumentKeyword:ident [$args,*] where $statements:nlstatement* $returns:nlreturn* end) =>
        unless argumentKeyword.getId == `arguments do
          throwErrorAt argumentKeyword "expected 'arguments' before the call input list"
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let info ← entryCircuit circuit
        unless args.getElems.size ≤ 256 && uniqueNames (args.getElems.toList.map (·.getId.toString)) do
          throwErrorAt id "invalid logical call argument list"
        let mut callInputTerms : Array (TSyntax `term) := #[]
        let mut callInputViews : Array (TSyntax `term) := #[]
        for argument in args.getElems do
          let labelName := argument.getId.toString
          if let some view := info.aggregateInputs.find? (·.name == labelName) then
            let fields ← view.fields.mapM fun (field, ty) => do
              let typeTerm ← tyTerm ty
              `(($(stringTerm field), $typeTerm))
            let fields := fields.toArray
            callInputTerms := callInputTerms ++ (view.fields.map (stringTerm ∘ Prod.fst)).toArray
            callInputViews := callInputViews.push (← `(Noctium.CallInputView.mk $(stringTerm labelName) [$fields,*]))
          else
            if let some allowed := info.witnessCallArguments? then
              unless allowed.contains labelName do
                throwErrorAt argument "hosted call argument must name a scalar or private aggregate source parameter"
            callInputTerms := callInputTerms.push (stringTerm labelName)
        let env ← addReferences [] (info.readableInputs ++ info.outputs)
        let env ← addLogicalReferences env info.logicalOutputs
        let reserved := statements.toList.flatMap (fun statement => syntaxIdentifiers statement.raw) ++
          returns.toList.flatMap (fun statement => syntaxIdentifiers statement.raw)
        let initial : EntryEffects := {
          env := env
          nominalUIntBindings := circuitNominalEnvironment info
          nominalFieldBindings :=
            (info.nominalFieldInputs.map fun (field, nominalField) => (field, some nominalField)) ++
            (info.nominalFieldOutputs.map fun (field, nominalField) => (field, some nominalField))
          nominalUIntCells := nominalUIntCells
          nominalFieldCells := nominalFieldCells
          nominalUIntLists := nominalUIntLists
          nominalCollections := nominalCollections
          contractRefBindings := info.contractRefBindings
          contractRefState := contractRefState
          recordFieldTypes := recordFieldTypes
          recordKeyFieldTypes := recordKeyFieldTypes
          merkleLeafTypes := merkleLeafTypes
          usedLocalNames := reserved
          offeredCoins := info.offeredCoins
          coinState := coinState
          sequences := info.aggregateInputs
          callerValues := env.map (·.2.2)
          traces := info.outputTraces
        }
        let lowered ← elaborateStatements schema none 0 statements initial functions
        let lowered ← elaborateReturns ((← getCurrNamespace) ++ name.getId).toString returns info lowered
          _root_.Bool.true
        registerAssertions ((← getCurrNamespace) ++ name.getId) (some id.getId.toString)
          lowered.diagnostics.toList
        unusedCoinError lowered.unusedCoins
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := info.sourceProgram? <|> info.stateProgram?
          argumentContractRefs := info.contractRefBindings
          resultContractRefs := lowered.returnContractRefs
          argumentNominalUInts := info.nominalUIntInputs
          resultNominalUInts := lowered.returnNominalUInts
          argumentNominalFields := info.nominalFieldInputs
          resultNominalFields := lowered.returnNominalFields
        }]
        let circuitTerm := mkCIdentFrom circuit info.declName
        let circuitTerm ← `({$circuitTerm with inputs := ($circuitTerm).inputs ++ List.flatMap Noctium.CallContinuation.inputs [$lowered.sites,*]})
        let entryName := stringTerm id.getId.toString
        let entrySpan ← spanTerm entryStx
        entryTerms := entryTerms.push (← `(Noctium.Entrypoint.mk $entryName $circuitTerm
          [$callInputTerms,*] [$callInputViews,*] [$lowered.terms,*] [$lowered.returns,*] [$lowered.returnViews,*] $entrySpan
          [$lowered.spans,*] [$lowered.guards,*] [$lowered.sites,*]))
      | `(nlentry| entry $id:ident uses $circuit:ident where $statements:nlstatement* $returns:nlreturn* end) =>
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let info ← entryCircuit circuit
        let env ← addReferences [] (info.readableInputs ++ info.outputs)
        let env ← addLogicalReferences env info.logicalOutputs
        let reserved := statements.toList.flatMap (fun statement => syntaxIdentifiers statement.raw) ++
          returns.toList.flatMap (fun statement => syntaxIdentifiers statement.raw)
        let initial : EntryEffects := {
          env := env
          nominalUIntBindings := circuitNominalEnvironment info
          nominalFieldBindings :=
            (info.nominalFieldInputs.map fun (field, nominalField) => (field, some nominalField)) ++
            (info.nominalFieldOutputs.map fun (field, nominalField) => (field, some nominalField))
          nominalUIntCells := nominalUIntCells
          nominalFieldCells := nominalFieldCells
          nominalUIntLists := nominalUIntLists
          nominalCollections := nominalCollections
          contractRefBindings := info.contractRefBindings
          contractRefState := contractRefState
          recordFieldTypes := recordFieldTypes
          recordKeyFieldTypes := recordKeyFieldTypes
          merkleLeafTypes := merkleLeafTypes
          usedLocalNames := reserved
          offeredCoins := info.offeredCoins
          coinState := coinState
          sequences := info.aggregateInputs
          callerValues := env.map (·.2.2)
          traces := info.outputTraces
        }
        let lowered ← elaborateStatements schema none 0 statements initial functions
        let lowered ← elaborateReturns ((← getCurrNamespace) ++ name.getId).toString returns info lowered
          _root_.Bool.true
        registerAssertions ((← getCurrNamespace) ++ name.getId) (some id.getId.toString)
          lowered.diagnostics.toList
        unusedCoinError lowered.unusedCoins
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := info.sourceProgram? <|> info.stateProgram?
          argumentContractRefs := info.contractRefBindings
          resultContractRefs := lowered.returnContractRefs
          argumentNominalUInts := info.nominalUIntInputs
          resultNominalUInts := lowered.returnNominalUInts
          argumentNominalFields := info.nominalFieldInputs
          resultNominalFields := lowered.returnNominalFields
        }]
        let circuitTerm := mkCIdentFrom circuit info.declName
        let circuitTerm ← `({$circuitTerm with inputs := ($circuitTerm).inputs ++ List.flatMap Noctium.CallContinuation.inputs [$lowered.sites,*]})
        entryTerms := entryTerms.push (← `({ name := $(stringTerm id.getId.toString), circuit := $circuitTerm, continuations := [$lowered.sites,*], effects := [$lowered.terms,*], returns := [$lowered.returns,*], returnViews := [$lowered.returnViews,*], span := $(← spanTerm entryStx), effectSpans := [$lowered.spans,*], effectGuards := [$lowered.guards,*] : Noctium.Entrypoint }))
      | `(nlentry| entry $id:ident from $source:ident entry $exportName:str end) =>
        checkEntryName entryNames id
        entryNames := id.getId :: entryNames
        let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
        let (program, taggedProgram) ← bindHelper sourceName program
        let value ← match Witness.compileStateEntrypoint program exportName.getString concreteSchema with
          | .ok value => pure value
          | .error diagnostic => failDisclosure diagnostic *> throwError "structured ledger compilation failed"
        for effect in value.effects do
          match effect with
          | .readCell storage _ _ | .writeCell storage _ _ =>
            if (contractRefState.lookup storage).isSome then
              throwErrorAt entryStx "structured helpers do not support typed contract reference cells"
          | .readPath storage .. | .memberPath storage .. | .mapIsEmpty storage .. |
              .mapSize storage .. | .insertPath storage .. | .writePath storage .. |
              .emptyMapPath storage .. | .setInsert storage .. | .removePath storage .. =>
            if let some metadata := nominalCollections.lookup storage then
              if metadata.scalarFieldValue.isSome || metadata.pathFieldKeys.any Option.isSome then
                throwErrorAt entryStx "structured helpers do not support nominal Field collection paths"
              throwErrorAt entryStx "structured helpers do not support nominal UInt collection paths"
          | _ => pure ()
        let localCircuitName := name.getId ++ id.getId ++ `circuit
        let fullCircuitName := (← getCurrNamespace) ++ localCircuitName
        let circuitId := mkIdent localCircuitName
        let circuitName := stringTerm fullCircuitName.toString
        elabCommand (← `(def $circuitId : Noctium.Circuit :=
          match Noctium.Witness.compileStateEntrypoint $taggedProgram $exportName [$stateTerms,*] with
          | .ok compiledEntry => {compiledEntry.circuit with name := $circuitName}
          | .error _ => {name := $circuitName}))
        unsafe checkGeneratedCircuit fullCircuitName
        modifyEnv fun env => circuitRegistry.addEntry env {
          declName := fullCircuitName
          inputs := value.circuit.inputs.map fun input => (input.name, input.ty)
          publicInputs := (value.circuit.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
          outputs := []
          stateProgram? := some (sourceName, exportName.getString)
          stateNominalUIntCells := nominalUIntCells
          stateNominalFieldCells := nominalFieldCells
          stateNominalUIntMaps := entryNominalUIntMaps
          stateNominalFieldMapKeys := entryNominalFieldMapKeys
          stateNominalFieldMapValues := entryNominalFieldMapValues}
        interfaceSourceRefs := interfaceSourceRefs ++ [{
          contract := (← getCurrNamespace) ++ name.getId
          operation := id.getId.toString
          sourceExport? := some (sourceName, exportName.getString)
        }]
        let circuitTerm := mkCIdent fullCircuitName
        entryTerms := entryTerms.push (← `(
          match Noctium.Witness.compileStateEntrypoint $taggedProgram $exportName [$stateTerms,*] with
          | .ok compiledEntry => {compiledEntry with name := $(stringTerm id.getId.toString), circuit := $circuitTerm}
          | .error _ => {name := $(stringTerm id.getId.toString), circuit := $circuitTerm}))
      | _ => throwErrorAt entryStx "unsupported Noctium entrypoint"
    let constructorTerm ← match constructorSyntax? with
      | none => `(some ({} : Noctium.Constructor))
      | some ctor => match ctor with
        | `(nlstate| constructor from $source:ident entry $exportName:str) => do
          let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
          let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
          let (program, sourceTerm) ← bindHelper sourceName program
          match Helpers.compileConstructor program exportName.getString concreteSchema with
          | .error diagnostic => throwErrorAt source diagnostic.message
          | .ok result =>
            for init in result.initializers do
              if (contractRefState.lookup init.state).isSome then
                throwErrorAt source "structured helpers do not support typed contract reference cells"
          `(match Noctium.Helpers.compileConstructor $sourceTerm $exportName [$stateTerms,*] with
            | .ok ctor => some ctor
            | .error diagnostic => panic! diagnostic.message)
        | _ =>
          if let `(nlstate| constructor($_:nlconstructorparam,*) where $inits:nlconstructorinit* end) := ctor then
            for init in inits do
              if (syntaxIdentifiers init.raw).any coinState.contains then
                throwErrorAt init "a constructor cannot store a coin"
          elaborateConstructor ctor schema nominalUIntCells nominalFieldCells nominalUIntLists nominalCollections
            contractRefState recordFieldTypes recordKeyFieldTypes merkleLeafTypes functions
    let span ← spanTerm stx
    let fullName := (← getCurrNamespace) ++ name.getId
    elabCommand (← `(def $name : Noctium.Contract := Noctium.Contract.mk
      $(stringTerm fullName.toString) [$stateTerms,*] $constructorTerm [$entryTerms,*] $span))
    unsafe checkGeneratedContract fullName interfaceSourceRefs coinState
    modifyEnv fun e => contractRegistry.addEntry e fullName
  | _ => throwUnsupportedSyntax

private def bindPriorCell (state : EntryEffects) (slot : TSyntax `ident)
    (source : CircuitSourceType) : CommandElabM EntryEffects := do
  ensureFresh state.env slot
  let name := slot.getId.toString
  let state ← bindReadName state name name source.type
  pure {state with
    nominalUIntBindings := bindCircuitNominal state.nominalUIntBindings name source.nominalUInt
    nominalFieldBindings := (name, source.nominalField) :: state.nominalFieldBindings
    contractRefBindings := bindContractRef state.contractRefBindings name source.contractRef}

private unsafe def checkGeneratedMigration (name : Name) : CommandElabM Unit := do
  let value ← Evaluation.evalComplete Migration ``Migration name
  match value.validate Capabilities.source with
  | .error diagnostic => failDisclosure diagnostic
  | .ok _ => modifyEnv fun env => migrationRegistry.addEntry env name

@[command_elab migrationCommand] def elabMigration : CommandElab := fun stx => do
  match stx with
  | `(noctium_migration $name:ident where $slots:nlmigrationcell* end) => do
    let mut state : EntryEffects := {env := []}
    let mut prior : Array (TSyntax `term) := #[]
    let mut next : Array (TSyntax `term) := #[]
    for slot in slots do
      let span ← spanTerm slot
      match slot with
      | `(nlmigrationcell| prior $id:ident : $type:nltype) => do
        unless next.isEmpty do throwErrorAt slot "declare every prior cell before the next cells"
        let source ← readCircuitSourceType type _root_.Bool.true
        state ← bindPriorCell state id source
        prior := prior.push (← `(Noctium.Migration.PriorCell.mk
          $(stringTerm id.getId.toString) $(← tyTerm source.type) $span))
      | `(nlmigrationcell| next $id:ident : $type:nltype := $value:nlexpr) => do
        let source ← readCircuitSourceType type _root_.Bool.true
        let value ← checkedSourceValue state.env state.nominalUIntBindings
          state.contractRefBindings value source state.nominalFieldBindings
        next := next.push (← `(Noctium.Migration.NextCell.mk
          $(stringTerm id.getId.toString) $(← tyTerm source.type) $value $span))
      | _ => throwErrorAt slot "unsupported migration cell"
    let fullName := (← getCurrNamespace) ++ name.getId
    elabCommand (← `(def $name : Noctium.Migration := Noctium.Migration.mk
      $(stringTerm fullName.toString) [$prior,*] [$next,*] $(← spanTerm stx)))
    unsafe checkGeneratedMigration fullName
  | _ => throwUnsupportedSyntax

@[command_elab interfaceCommand] def elabContractInterface : CommandElab := fun stx => do
  match stx with
  | `(noctium_interface $name:ident where $entries:nlinterfaceentry* end) => do
    let interfaceName := (← getCurrNamespace) ++ name.getId
    unless (← interfaceMethods interfaceName).isEmpty do
      throwErrorAt name s!"contract interface '{interfaceName}' is already declared"
    unless entries.size > 0 do
      throwErrorAt name "contract interfaces require at least one entry"
    let mut methods : Array CallInterface := #[]
    for methodDecl in entries do
      let `(nlinterfaceentry| entry $operation:ident accepts [$arguments,*]
          yields [$results,*]) := methodDecl
        | throwErrorAt methodDecl "invalid contract interface entry"
      let operationName := operation.getId.toString
      if methods.any (·.operation == operationName) then
        throwErrorAt operation s!"duplicate contract interface entry '{operationName}'"
      let (argumentFields, argumentContractRefs, argumentNominalUInts, argumentViews) ←
        elaborateInterfaceValues arguments
      let (resultFields, resultContractRefs, resultNominalUInts, resultViews) ←
        elaborateInterfaceValues results
      let argumentCount := (argumentFields.map (Ty.nativeCallFieldCount ∘ Prod.snd)).sum
      let resultCount := (resultFields.map (Ty.nativeCallFieldCount ∘ Prod.snd)).sum
      unless argumentCount ≤ 256 && resultCount ≤ maxEntrypointReturnFields do
        throwErrorAt methodDecl "contract interface ABI exceeds 256 fields"
      methods := methods.push {
        contract := interfaceName
        operation := operationName
        argumentFields
        argumentContractRefs
        argumentNominalUInts
        argumentViews
        resultFields
        resultContractRefs
        resultNominalUInts
        resultViews
      }
    elabCommand (← `(def $name : Noctium.ContractInterface := Noctium.ContractInterface.declared))
    modifyEnv fun env => methods.foldl callInterfaceRegistry.addEntry env
  | _ => throwUnsupportedSyntax

@[command_elab implementsCommand] unsafe def elabContractImplementation : CommandElab := fun stx => do
  match stx with
  | `(noctium_implements $contract:ident implements $interface:ident) => do
    let contractName ← liftCoreM <| resolveGlobalConstNoOverload contract
    unless (contractRegistry.getState (← getEnv)).contains contractName do
      throwErrorAt contract s!"'{contractName}' is not a declared Noctium contract"
    let interfaceName ← liftCoreM <| resolveGlobalConstNoOverload interface
    let some interfaceDeclaration := (← getEnv).find? interfaceName
      | throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    unless interfaceDeclaration.type == mkConst ``Noctium.ContractInterface do
      throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    let declarations ← interfaceMethods interfaceName
    if declarations.isEmpty then
      throwErrorAt interface s!"'{interfaceName}' is not a declared Noctium contract interface"
    let implementations := interfaceImplementationRegistry.getState (← getEnv)
    if implementations.any (fun item =>
        item.contract == contractName && item.interface == interfaceName) then
      throwErrorAt interface s!"contract '{contractName}' already implements '{interfaceName}'"
    let contractEntries := callInterfaceRegistry.getState (← getEnv)
    for expected in declarations do
      let some actual := contractEntries.find? (fun item =>
          item.contract == contractName && item.operation == expected.operation)
        | throwErrorAt contract s!"contract '{contractName}' has no entry '{expected.operation}' required by '{interfaceName}'"
      if expected.argumentViews.isEmpty then
        if let some group := expected.singleGroup? then
          if actual.resultMembers.isEmpty then
            throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'. Return '{group}' with direct scalar or opaque fields"
          unless actual.resultViews.map Prod.fst == [group] &&
              actual.resultMembers == expected.resultFields.map Prod.fst do
            throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'. Return '{group}' with fields in order: {String.intercalate ", " (expected.resultFields.map Prod.fst)}"
      unless sameCallInterfaceShape expected actual do
        throwErrorAt contract s!"entry '{expected.operation}' does not match interface '{interfaceName}'"
      -- Analyze only the requested export and its reachable helpers. A provider in
      -- an unrelated entry or a private argument alone does not disqualify a method.
      if let some (source, exportName) := actual.sourceExport? then
        let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program source
        let some selected := program.exports.find? (·.name == exportName)
          | throwErrorAt contract s!"missing source export '{exportName}'"
        match Witness.needsLedgerHost {program with exports := [selected]} with
        | .error diagnostic => failDisclosure diagnostic
        | .ok Bool.true => throwErrorAt contract s!"entry '{expected.operation}' depends on a witness or private state"
        | .ok Bool.false => pure ()
    modifyEnv fun env => interfaceImplementationRegistry.addEntry env {
      contract := contractName
      interface := interfaceName
    }
  | _ => throwUnsupportedSyntax

/-- Structured source declarations support forward references and lexical IDs.
The generated value enters exactly the same circuit registry and compiler. -/
scoped syntax (name := helperCircuitCommand) "noctium_helper_circuit" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab helperCircuitCommand] unsafe def elabHelperCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_helper_circuit $name:ident from $source:ident entry $exportName:str) =>
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    match ComponentDisclosure.checkProgram program exportName.getString with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let value ← match Helpers.compile program exportName.getString with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "helper compilation failed"
    let fullName := (← getCurrNamespace) ++ name.getId
    let sourceTerm := mkCIdent sourceName
    elabCommand (← `(def $name : Noctium.Circuit :=
      match Noctium.Helpers.compile $sourceTerm $exportName with
      | .ok value => {value with name := $(stringTerm fullName.toString)}
      | .error _ => {name := $(stringTerm fullName.toString)}))
    checkGeneratedCircuit fullName
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName
      inputs := value.inputs.map fun input => (input.name, input.ty)
      publicInputs := (value.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
      outputs := value.outputs.map fun item => (item.name, item.ty)
      outputTraces := LeafTrace.ofOutputs program exportName.getString (value.outputs.map (·.name))
      sourceProgram? := some (sourceName, exportName.getString)
    }
  | _ => throwUnsupportedSyntax

/-- Compile a generic source export into one registered monomorphic helper program.
The compiler later checks this generated concrete program again. -/
scoped syntax (name := genericHelperCircuitCommand) "noctium_generic_circuit" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab genericHelperCircuitCommand] unsafe def elabGenericHelperCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_generic_circuit $name:ident from $source:ident entry $exportName:str) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let sourceProgram ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program sourceName
    let specialized ← match Helpers.Specialization.specialize sourceProgram exportName.getString with
      | .ok result => pure result
      | .error diagnostic => failDisclosure diagnostic *> throwError "generic helper specialization failed"
    match ComponentDisclosure.checkProgram specialized.program specialized.exportName with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let value ← match Helpers.compile specialized.program specialized.exportName with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "generic helper compilation failed"
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    let programName := fullName ++ `specializedProgram
    if (← getEnv).contains programName then
      throwErrorAt name "generated specialized program name collides with an existing declaration"
    let sourceTerm := mkCIdent sourceName
    let programIdent := mkIdent programName
    elabCommand (← `(def $programIdent : Noctium.Helpers.Program :=
      match Noctium.Helpers.Specialization.specialize $sourceTerm $exportName with
      | .ok result => result.program
      | .error _ => {}))
    let programTerm := mkCIdent programName
    elabCommand (← `(def $name : Noctium.Circuit :=
      match Noctium.Helpers.compile $programTerm $exportName with
      | .ok value => {value with name := $(stringTerm fullName.toString)}
      | .error _ => {name := $(stringTerm fullName.toString)}))
    checkGeneratedCircuit fullName
    let signatureText := (Lean.toJson specialized.signatureArtifact).pretty
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName
      inputs := value.inputs.map fun input => (input.name, input.ty)
      publicInputs := (value.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty)
      outputs := value.outputs.map fun item => (item.name, item.ty)
      outputTraces := LeafTrace.ofOutputs specialized.program specialized.exportName
        (value.outputs.map (·.name))
      sourceProgram? := some (programName, specialized.exportName)
      specializationArtifact? := some signatureText
    }
  | _ => throwUnsupportedSyntax

/-- Explicit source spelling for component-aware helper circuits. It compiles
through the same checked helper IR and mandatory origin pass. -/
scoped syntax (name := componentCircuitCommand) "noctium_component_circuit" ident
  "from" ident "entry" str : command

@[command_elab componentCircuitCommand] unsafe def elabComponentCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_component_circuit $name:ident from $source:ident entry $exportName:str) =>
    elabHelperCircuit (← `(command| noctium_helper_circuit $name from $source entry $exportName))
  | _ => throwUnsupportedSyntax

/-- Portable host-only execution plans never enter the native circuit registry. -/
scoped syntax (name := controlPlanCommand) "noctium_control" ident
  "from" ident "entry" str : command

open scoped Noctium

@[command_elab controlPlanCommand] unsafe def elabControlPlan : CommandElab := fun stx => do
  match stx with
  | `(noctium_control $name:ident from $source:ident entry $exportName:str) =>
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    match Control.compile program exportName.getString with
    | .error diagnostic => throwErrorAt stx diagnostic.message
    | .ok _ => pure ()
    let sourceTerm := mkCIdent sourceName
    elabCommand (← `(def $name : Lean.Json :=
      match Noctium.Control.compile $sourceTerm $exportName with
      | .ok value => value
      | .error _ => Lean.Json.null))
    let fullName := (← getCurrNamespace) ++ name.getId
    modifyEnv fun env => controlRegistry.addEntry env fullName
  | _ => throwUnsupportedSyntax

scoped syntax (name := witnessCircuitCommand) "noctium_witness_circuit" ident
  "from" ident "entry" str ("expose" ident)? : command
scoped syntax (name := genericWitnessCircuitCommand) "noctium_witness_circuit" ident
  "from" "generic(" ident ")" "entry" str : command

/-- Share checked registration between generated authoring programs and explicit IR sources.
`describeOutputs` also names each output and its leaves. -/
unsafe def registerWitnessCircuit (name : Syntax) (sourceName : Name) (exportName : String)
    (outputName : String := "") (observationArtifact? : Option String := none)
    (describeOutputs : Helpers.Program → Witness.Compiled →
      CommandElabM (List (String × Ty × Name) × List (String × Name × List String) ×
        List LeafTrace.OutputName × List (String × NominalUIntType)) :=
      fun _ _ => pure ([], [], [], []))
    (specializationArtifact? : Option String := none)
    (useCheckedCircuitValue : _root_.Bool := _root_.Bool.false)
    (nominalUIntInputs : List (String × NominalUIntType) := []) : CommandElabM Unit := do
    let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program sourceName
    let fullName := (← getCurrNamespace) ++ name.getId
    let compiled ← match Witness.compile program exportName fullName.toString outputName with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "typed witness compilation failed"
    let (logicalOutputs, aggregateOutputs, outputNames, nominalUIntOutputs) ←
      describeOutputs program compiled
    let outputs := compiled.circuit.outputs.map fun value => (value.name, value.ty)
    let sourceTerm := mkCIdent sourceName
    let fullNameTerm := stringTerm fullName.toString
    let exportNameTerm := stringTerm exportName
    let outputNameTerm := stringTerm outputName
    let name : TSyntax `ident := ⟨name⟩
    if useCheckedCircuitValue then do
      let circuitValue := Authoring.QuoteCircuit.circuitValueExpr compiled.circuit
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) circuitValue + 1)
      liftCoreM <| Lean.addAndCompile <| Declaration.defnDecl {
        name := fullName
        levelParams := []
        type := Authoring.QuoteCircuit.circuitTypeExpr
        value := circuitValue
        hints
        safety := .safe
      }
      Lean.Elab.addDeclarationRangesFromSyntax fullName name.raw
    else do
      let circuitDefinition ← `(def $name : Noctium.Circuit :=
        match Noctium.Witness.compile $sourceTerm $exportNameTerm $fullNameTerm $outputNameTerm with
        | .ok value => value.circuit
        | .error _ => {name := $fullNameTerm, inputs := [], outputs := [], constraints := []})
      elabCommand circuitDefinition
    match Disclosure.circuit compiled.circuit with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let some exported := program.exports.find? (·.name == exportName)
      | throwErrorAt name "unknown witness entrypoint"
    let aggregateInputs ← (exported.compositeInputs.filter (·.visibility == .private)).mapM fun input => do
      let checked ← match Types.checkedExpansion {} program.composites input.type input.span with
        | .ok checked => pure checked
        | .error diagnostic => throwError diagnostic.message
      let fields := (Helpers.sourceLeafPaths checked.value input.name).zip
        (Helpers.callViewLeafTypes checked.value)
      pure (CallInputView.mk input.name fields)
    modifyEnv fun env => circuitRegistry.addEntry env {
      declName := fullName,
      inputs := compiled.circuit.inputs.map fun input => (input.name, input.ty),
      publicInputs := (compiled.circuit.inputs.filter (·.visibility == .public)).map fun input => (input.name, input.ty),
      outputs,
      nominalUIntInputs,
      nominalUIntOutputs,
      logicalOutputs,
      outputTraces := LeafTrace.ofOutputs program exportName (outputs.map (·.1)) outputNames,
      aggregateOutputs,
      witnessCallArguments? := some (exported.inputs.map (·.name)),
      aggregateInputs,
      sourceProgram? := some (sourceName, exportName),
      specializationArtifact?}
    modifyEnv fun env => witnessRegistry.addEntry env {
      circuitName := fullName, sourceName, exportName, outputName, observationArtifact?}
    modifyEnv fun env => checkedWitnesses.modifyState env (·.insert fullName compiled)

@[command_elab witnessCircuitCommand] unsafe def elabWitnessCircuit : CommandElab := fun stx => do
  match stx with
  | `(noctium_witness_circuit $name:ident from $source:ident entry $exportName:str
      $[expose $exposure:ident]?) => do
    if let some option := exposure then
      unless option.getId == `checkedCircuit do
        throwErrorAt option "expected 'checkedCircuit' after 'expose'"
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    -- Direct program declarations already have a checked circuit. Quote it once
    -- so proofs reduce the same value without evaluating the host compiler.
    registerWitnessCircuit name sourceName exportName.getString
      (useCheckedCircuitValue := Bool.true)
  | _ => throwUnsupportedSyntax

@[command_elab genericWitnessCircuitCommand] unsafe def elabGenericWitnessCircuit :
    CommandElab := fun stx => do
  match stx with
  | `(noctium_witness_circuit $name:ident from generic($source:ident) entry $exportName:str) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    let sourceProgram ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program sourceName
    let specialized ← match Helpers.Specialization.specialize sourceProgram exportName.getString with
      | .ok value => pure value
      | .error diagnostic => throwErrorAt source diagnostic.message
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    let programName := fullName ++ `specializedProgram
    if (← getEnv).contains programName then
      throwErrorAt name "generated specialized program name collides with an existing declaration"
    let programIdent := mkIdent (name.getId.eraseMacroScopes ++ `specializedProgram)
    let sourceIdent := mkCIdent sourceName
    let envBefore ← getEnv
    try
      elabCommand (← `(def $programIdent : Noctium.Helpers.Program :=
        match Noctium.Helpers.Specialization.specialize $sourceIdent $exportName with
        | .ok result => result.program
        | .error _ => {}))
      registerWitnessCircuit name programName specialized.exportName
        (specializationArtifact? := some (Lean.toJson specialized.signatureArtifact).pretty)
        (useCheckedCircuitValue := Bool.true)
    catch error =>
      modifyEnv fun _ => envBefore
      throw error
  | _ => throwUnsupportedSyntax

private def moduleProgramDeclName (contractName : Name) (ordinal : Nat) : Name :=
  contractName ++ Name.str .anonymous ("__moduleProgram_" ++ toString ordinal)

private def moduleCircuitDeclName (contractName : Name) (outputName : String) : Name :=
  contractName ++ Name.str .anonymous "__moduleCircuit" ++ Name.str .anonymous outputName

private def moduleCapabilities : Capabilities := {
  typedBoolean := Bool.true
  poseidon2 := Bool.true
  persistentHash32 := Bool.true
  persistentHashVector32 := Bool.true
  persistentHashNative := Bool.true
  sha512 := Bool.true
  keccak256 := Bool.true
  bytes32Conversions := Bool.true
  hashToCurve := Bool.true
  jubjub := Bool.true
  foreignValues := Bool.true
  foreignArithmetic := Bool.true
  foreignByteConversions := Bool.true
  stateMaps := Bool.true}

/-- Re-read every registered module definition constant before expansion. -/
unsafe def moduleRegistryForBuild : CommandElabM Modules.Registry := do
  let mut registry : Modules.Registry := {}
  for info in moduleSourceRegistry.getState (← getEnv) do
    let definition ←
      Evaluation.evalComplete Modules.Definition ``Modules.Definition info.definitionName
    registry ← match registry.register info.sourceName definition with
      | .ok value => pure value
      | .error diagnostic => failDisclosure diagnostic *> throwError "module registration failed"
  pure registry

/-- Re-expand a registered module root from exact source constants. This is
called by both elaboration and the compiler's mandatory source checks. -/
unsafe def rebuildModuleBuild (buildInfo : ModuleBuildInfo) : CommandElabM ModuleBuildOutput := do
  let registry ← moduleRegistryForBuild
  let request ← Evaluation.evalComplete Modules.Request ``Modules.Request buildInfo.requestName
  let expansion ← match Modules.expand registry request.sourceName request.arguments with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module expansion failed"
  let plan ← match expansion.contractPlan expansion.root request.constructorInputs request.constructorHelper? with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module contract planning failed"
  let groups ← match plan.specializationGroups with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module specialization planning failed"
  let mut sources : List (Name × Helpers.Specialization.Program) := []
  for group in groups do
    let source ← Evaluation.evalComplete Helpers.Specialization.Program
      ``Helpers.Specialization.Program group.sourceProgram
    sources := sources ++ [(group.sourceProgram, source)]
  let specialized ← match plan.specializeWithSources {} sources with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module helper specialization failed"
  let mut programs : List (Name × Name × Helpers.Program) := []
  let mut ordinal := 0
  for (sourceName, batch) in specialized.batches do
    let programName := moduleProgramDeclName buildInfo.contractName ordinal
    programs := programs ++ [(sourceName, programName, batch.program)]
    ordinal := ordinal + 1
  let mut circuitInfos : List ModuleCircuitBuildInfo := []
  let mut circuitValues : List Circuit := []
  for source in plan.circuits do
    let some (_, programName, program) := programs.find? (·.1 == source.source.program)
      | throwError "module source program was not specialized"
    match ComponentDisclosure.checkProgram program source.outputName with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let circuit ← match source.kind with
      | .witness => do
        match Witness.compile program source.outputName source.outputName with
        | .ok compiled => pure compiled.circuit
        | .error diagnostic => failDisclosure diagnostic *> throwError "module witness compilation failed"
      | .circuit =>
        match Helpers.compile program source.outputName with
        | .ok compiled => pure compiled
        | .error diagnostic => failDisclosure diagnostic *> throwError "module circuit compilation failed"
      | _ => throwError "module circuit plan contains a non-circuit member"
    match Disclosure.circuit circuit with
    | .ok _ => pure ()
    | .error diagnostic => failDisclosure diagnostic
    let some (_, batch) := specialized.batches.find? (·.1 == source.source.program)
      | throwError "module specialization batch was not retained"
    let some signatureArtifact := batch.signatureArtifactFor source.outputName
      | throwError "module specialization signature is missing"
    let declarationName := moduleCircuitDeclName buildInfo.contractName source.outputName
    circuitInfos := circuitInfos ++ [{
      source
      declarationName
      programName
      program
      circuit
      signatureArtifact}]
    circuitValues := circuitValues ++ [circuit]
  let contract ← match specialized.plan.assembleContract buildInfo.contractName.toString circuitValues with
    | .ok value => pure value
    | .error diagnostic => failDisclosure diagnostic *> throwError "module contract assembly failed"
  match contract.validate moduleCapabilities with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic
  match Disclosure.contract contract with
  | .ok _ => pure ()
  | .error diagnostic => failDisclosure diagnostic
  pure {specialized, contract, programs, circuits := circuitInfos}

private partial def nameTerm : Name → CommandElabM (TSyntax `term)
  | .anonymous => `(Lean.Name.anonymous)
  | .str parent component => do
    let parentTerm ← nameTerm parent
    `(Lean.Name.str $parentTerm $(stringTerm component))
  | .num parent value => do
    let parentTerm ← nameTerm parent
    `(Lean.Name.num $parentTerm $(natTerm value))

private def moduleRegistryTerm : CommandElabM (TSyntax `term) := do
  let infos := moduleSourceRegistry.getState (← getEnv)
  let entries ← infos.toList.toArray.mapM fun info => do
    let sourceName ← nameTerm info.sourceName
    let definition := mkCIdent info.definitionName
    `( ({sourceName := $sourceName, definition := $definition : Noctium.Modules.Registered}) )
  let modules ← `(([$entries,*] : List Noctium.Modules.Registered))
  `({modules := $modules : Noctium.Modules.Registry})

private def moduleSourceProgramsTerm (specialized : Modules.SpecializedModule) :
    CommandElabM (TSyntax `term) := do
  let entries ← specialized.batches.toArray.mapM fun (sourceName, _) => do
    let sourceNameTerm ← nameTerm sourceName
    let source := mkCIdent sourceName
    `(($sourceNameTerm, $source))
  `(([$entries,*] : List (Lean.Name × Noctium.Helpers.Specialization.Program)))

private def moduleSpecializeTerm (buildInfo : ModuleBuildInfo)
    (specialized : Modules.SpecializedModule) : CommandElabM (TSyntax `term) := do
  let registry ← moduleRegistryTerm
  let request := mkCIdent buildInfo.requestName
  let sources ← moduleSourceProgramsTerm specialized
  `(Noctium.Modules.specializeRequestWithSources {} {} $registry $request $sources)

private def moduleProgramBodyTerm (specializeTerm : TSyntax `term) (sourceName : Name) :
    CommandElabM (TSyntax `term) := do
  let sourceNameTerm ← nameTerm sourceName
  `(match ($specializeTerm) with
    | .ok specialized =>
      match specialized.findBatch $sourceNameTerm with
      | some batch => batch.program
      | none => ({} : Noctium.Helpers.Program)
    | .error _ => ({} : Noctium.Helpers.Program))

private def moduleCircuitBodyTerm (source : Modules.ModuleCircuitSource)
    (programName : Name) : CommandElabM (TSyntax `term) := do
  let program := mkCIdent programName
  let outputName := stringTerm source.outputName
  match source.kind with
  | .witness =>
    `(match Noctium.Witness.compile $program $outputName $outputName with
      | .ok value => value.circuit
      | .error _ => {name := $outputName, inputs := [], outputs := [], constraints := []})
  | .circuit =>
    `(match Noctium.Helpers.compile $program $outputName with
      | .ok value => value
      | .error _ => {name := $outputName, inputs := [], outputs := [], constraints := []})
  | _ => throwError "module circuit source has an invalid member kind"

scoped syntax (name := moduleSourceCommand) "noctium_module" "from" ident : command

open scoped Noctium

@[command_elab moduleSourceCommand] unsafe def elabModuleSource : CommandElab := fun stx => do
  match stx with
  | `(noctium_module from $source:ident) => do
    let sourceName ← liftCoreM <| resolveGlobalConstNoOverload source
    if moduleSourceRegistry.getState (← getEnv) |>.any (·.sourceName == sourceName) then
      throwErrorAt source "Noctium module source identity is already registered"
    let definition ← Evaluation.evalComplete Modules.Definition ``Modules.Definition sourceName
    match Modules.registerDefinition sourceName definition with
    | .error diagnostic => failDisclosure diagnostic
    | .ok _ => pure ()
    modifyEnv fun env => moduleSourceRegistry.addEntry env {
      sourceName
      definitionName := sourceName}
  | _ => throwUnsupportedSyntax

scoped syntax (name := moduleTypeCommand) "noctium_module_type" ident "from" ident
  "with" str "," str : command

@[command_elab moduleTypeCommand] unsafe def elabModuleType : CommandElab := fun stx => do
  match stx with
  | `(noctium_module_type $binding:ident from $requestSource:ident with $viewName:str, $memberName:str) => do
    let aliasName := (← getCurrNamespace) ++ binding.getId.eraseMacroScopes
    let fieldTypes := noctiumNominalFieldTypeRegistry.getState (← getEnv)
    if (← getEnv).contains aliasName || sourceTypeDeclared (← getEnv) aliasName.toString then
      throwErrorAt binding s!"duplicate imported type name '{aliasName}'"
    let requestName ← liftCoreM <| resolveGlobalConstNoOverload requestSource
    let request ← Evaluation.evalComplete Modules.Request ``Modules.Request requestName
    let registry ← moduleRegistryForBuild
    let info ← match Modules.importedType registry request viewName.getString memberName.getString with
      | .ok info => pure info
      | .error diagnostic => failDisclosure diagnostic *> throwError "module type import failed"
    for (_, identity) in info.nominalFieldPaths do
      unless fieldTypes.any (·.1 == identity) do
        throwErrorAt binding
          s!"imported type '{memberName}' refers to unknown nominal Field type '{identity}'"
    let registryTerm ← moduleRegistryTerm
    let requestTerm := mkCIdent requestName
    elabCommand (← `(def $binding : Noctium.Modules.TypeInfo :=
      match Noctium.Modules.importedType $registryTerm $requestTerm $viewName $memberName with
      | .ok info => info
      | .error _ => default))
    if let some nominalUInt := info.nominalUInt? then
      modifyEnv fun env =>
        noctiumNominalUIntTypeRegistry.addEntry env (aliasName.toString, nominalUInt)
    modifyEnv fun env =>
      noctiumImportedModuleTypeRegistry.addEntry env (aliasName.toString, info)
  | _ => throwUnsupportedSyntax

scoped syntax (name := moduleContractCommand) "noctium_module_contract" ident
  "from" ident : command

@[command_elab moduleContractCommand] unsafe def elabModuleContract : CommandElab := fun stx => do
  match stx with
  | `(noctium_module_contract $name:ident from $requestSource:ident) => do
    let requestName ← liftCoreM <| resolveGlobalConstNoOverload requestSource
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    if (← getEnv).contains fullName then
      throwErrorAt name "generated module contract name collides with an existing declaration"
    let buildInfo : ModuleBuildInfo := {contractName := fullName, requestName}
    let builtModule ← rebuildModuleBuild buildInfo
    let specializeTerm ← moduleSpecializeTerm buildInfo builtModule.specialized
    for (sourceName, programName, _) in builtModule.programs do
      let programIdent := mkIdent (`_root_ ++ programName)
      if (← getEnv).contains programName then
        throwErrorAt name "generated module program name collides with an existing declaration"
      let body ← moduleProgramBodyTerm specializeTerm sourceName
      elabCommand (← `(def $programIdent : Noctium.Helpers.Program := $body))
    for circuitInfo in builtModule.circuits do
      let circuitIdent := mkIdent (`_root_ ++ circuitInfo.declarationName)
      if (← getEnv).contains circuitInfo.declarationName then
        throwErrorAt name "generated module circuit name collides with an existing declaration"
      let body ← moduleCircuitBodyTerm circuitInfo.source circuitInfo.programName
      elabCommand (← `(def $circuitIdent : Noctium.Circuit := $body))
      unsafe checkGeneratedCircuit circuitInfo.declarationName
      let signatureText := (Lean.toJson circuitInfo.signatureArtifact).pretty
      let outputs := circuitInfo.circuit.outputs.map fun item => (item.name, item.ty)
      let some (_, _, program) :=
          builtModule.programs.find? fun (_, programName, _) => programName == circuitInfo.programName
        | throwErrorAt name "missing module program"
      let outputTraces :=
        LeafTrace.ofOutputs program circuitInfo.source.outputName (outputs.map (·.1))
      modifyEnv fun env => circuitRegistry.addEntry env {
        declName := circuitInfo.declarationName
        inputs := circuitInfo.circuit.inputs.map fun input => (input.name, input.ty)
        publicInputs := (circuitInfo.circuit.inputs.filter (·.visibility == .public)).map
          fun input => (input.name, input.ty)
        outputs
        outputTraces
        sourceProgram? := some (circuitInfo.programName, circuitInfo.source.outputName)
        specializationArtifact? := some signatureText}
      if circuitInfo.source.kind == .witness then
        modifyEnv fun env => witnessRegistry.addEntry env {
          circuitName := Name.str .anonymous circuitInfo.source.outputName
          sourceName := circuitInfo.programName
          exportName := circuitInfo.source.outputName}
    -- Use a closed term for the supported cell fragment. Keep witness and
    -- other module declarations on the existing specialization path.
    let quoted := if builtModule.circuits.all (·.source.kind == .circuit) then
        Authoring.QuoteModule.contractValue? builtModule.contract
      else none
    if let some value := quoted then
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
      liftCoreM <| Lean.addAndCompile <| Declaration.defnDecl {
        name := fullName
        levelParams := []
        type := Lean.mkConst ``Contract
        value
        hints
        safety := .safe }
      Lean.Elab.addDeclarationRangesFromSyntax fullName name.raw
    else
      let circuitTerms := builtModule.circuits.toArray.map fun circuitInfo => mkCIdent circuitInfo.declarationName
      let contractNameText := stringTerm fullName.toString
      let contractBody ← `(match ($specializeTerm) with
        | .ok specialized =>
          match specialized.plan.assembleContract $contractNameText [$circuitTerms,*] with
          | .ok contract => contract
          | .error _ => {name := $contractNameText : Noctium.Contract}
        | .error _ => {name := $contractNameText : Noctium.Contract})
      elabCommand (← `(def $name : Noctium.Contract := $contractBody))
    let refs ← builtModule.contract.entrypoints.mapM fun ep => do
      let some info := builtModule.circuits.find? (·.source.outputName == ep.circuit.name)
        | throwErrorAt name "module entry has no source circuit"
      pure ({
        contract := fullName
        operation := ep.name
        sourceExport? := some (info.programName, info.source.outputName)} : CallInterfaceSourceRefs)
    unsafe checkGeneratedContract fullName refs
    modifyEnv fun env => contractRegistry.addEntry env fullName
    modifyEnv fun env => moduleBuildRegistry.addEntry env buildInfo
  | _ => throwUnsupportedSyntax

end Noctium
