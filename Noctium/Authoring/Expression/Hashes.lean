import Noctium.Authoring.Expression.Shared
import Noctium.Frontend.Surface.Hashes

namespace Noctium.Authoring.Internal
open Lean Elab Command Surface
open Noctium.Helpers

private abbrev Source := Surface.Tree

private def lowerPayload (site : Syntax) (binding : String) (type : Types.CompositeType)
    (value : Lowered) (operands : Types.CompiledType → Helpers.Term → Except String α) :
    ExprM (List Statement × α) := do
  modify fun state => {state with requiresOutputViews := Bool.true}
  let compiled ← checkedPayloadLayout site type
  let (before, reference) ← match value.term with
    | .ref _ => pure (value.before, value.term)
    | _ => do
      let binding ← freshIterationRef binding
      pure (value.before ++ [.bind binding value.type value.term], Helpers.Term.ref binding)
  match operands compiled reference with
  | .ok operands => pure (before, operands)
  | .error message => throwErrorAt site message

private def lowerTypedDigest (site : Syntax) (algorithm : FabDigest)
    (type : Types.CompositeType) (value : Lowered) (opening : Option Lowered := none) :
    ExprM Lowered := do
  let (before, operands) ← lowerPayload site "digest-payload" type value Helpers.Wire.fabDigestOperands
  let (layout, operands) : Types.CompositeType × List (Ty × Helpers.Term) := match opening with
    | some opening => (.tuple [.bytes 32, type], (.bytes 32, opening.term) :: operands)
    | none => (type, operands)
  let term := Helpers.Term.bytes (.fabDigest algorithm layout (operands.map Prod.fst))
    (operands.map Prod.snd)
  let before := before ++ (opening.map (·.before)).getD []
  pure {mergeLowered (.scalar algorithm.resultType) term (value :: opening.toList) with before}

private def lowerSha256 (site : Syntax) (value : Lowered) : ExprM Lowered := do
  let .scalar (.bytes length) := value.type
    | throwErrorAt site "sha256 requires a fixed byte-string value"
  applyBytes site (.sha256 length) [value]

private def lowerSha512 (site : Syntax) (value : Lowered) : ExprM Lowered := do
  match value.type with
  | .composite type => lowerTypedDigest site .sha512 type value
  | .scalar (.bytes length) => applyBytes site (.sha512 length) [value]
  | _ => throwErrorAt site "sha512 requires fixed bytes or a checked FAB payload"

private def lowerKeccak (site : Syntax) (value : Lowered) : ExprM Lowered := do
  match value.type with
  | .composite type => lowerTypedDigest site .keccak256 type value
  | .scalar (.bytes length) => applyBytes site (.keccak256 length) [value]
  | .scalar .native => do
    rejectNominalFieldErasure site "keccak256" value
    applyBytes site (.fabDigest .keccak256 (.tuple [.scalar .native]) [.native]) [value]
  | .scalar (.foreign (.point .secp256k1)) => applyBytes site .keccak256Secp256k1Point [value]
  | .scalar (.foreign (.point _)) =>
    throwErrorAt site "keccak256 point overload supports Secp256k1Point"
  | _ => throwErrorAt site
      "keccak256 requires fixed bytes, Native, a checked FAB payload, or Secp256k1Point"

private def lowerPersistentValue (context : LowerContext) (operation : String) (source : Source)
    (opening : Option Source) : ExprM Lowered := do
  if let some number := source.numeral? then
    throwErrorAt source
      s!"a literal here needs its leaf type, for example cast(Native, {number.getNat})"
  let value ← context.lower source none Bool.false
  let opening ← opening.mapM fun opening => do
    coerce opening (← lowerAs context opening (.bytes 32)) (.bytes 32)
  rejectNominalFieldErasure source operation value
  if value.nominalUInt.isSome then
    throwErrorAt source s!"nominal UInt values require an explicit cast before {operation}"
  match value.type, opening with
  | .unit, _ => throwErrorAt source s!"{operation} requires a value, and Unit has none"
  | .composite type@(.enumeration _), _ => do
    let wrapped := .tuple [type]
    let term ← checkedSequenceTerm source wrapped [value]
    lowerTypedDigest source .persistentHash wrapped {value with type := .composite wrapped, term}
      opening
  | .composite type, _ => lowerTypedDigest source .persistentHash type value opening
  | .scalar .opaqueBytes, _ | .scalar .opaqueString, _ =>
    throwErrorAt source (Surface.opaqueHashMessage operation)
  | .scalar (.bytes 32), none => applyBytes source .persistentHash32 [value]
  | .scalar .native, none => applyBytes source .persistentHashNative [value]
  | .scalar type, none =>
    applyBytes source (.fabDigest .persistentHash (.tuple [value.layoutType]) [type]) [value]
  | .scalar type, some opening =>
    applyBytes source (.fabDigest .persistentHash (.tuple [.bytes 32, value.layoutType])
      [.bytes 32, type]) [opening, value]

private def lowerTransientValue (context : LowerContext) (source : Source) : ExprM Lowered := do
  let value ← lowerAs context source .native
  let (before, operands) ← match value.type with
    | .unit => do
      modify fun state => {state with requiresOutputViews := Bool.true}
      pure (value.before ++ [.evaluate value.term], [])
    | .scalar type => do
      if type == .native then rejectNominalFieldErasure source "transientHashValue" value
      unless (ScalarPolicy.validate type.scalarKind).isOk do
        throwErrorAt source "transientHashValue requires Native, Bool or UInt"
      pure (value.before, [if type == .native then value.term else .cast .native value.term])
    | .composite type =>
      lowerPayload source "hash-payload" type value Helpers.Wire.transientHashOperands
  let term := Helpers.Term.bytes .transientHashNativeVector operands
  pure {mergeLowered (.scalar .native) term [value] with before}

private def lowerValueToCurve (context : LowerContext) (source : Source) : ExprM Lowered := do
  let value ← context.lower source none Bool.false
  if let .unit := value.type then
    throwErrorAt source "hashToCurveValue requires a checked FAB value"
  let type := value.layoutType
  let (before, operands) ←
    lowerPayload source "hash-to-curve-payload" type value Helpers.Wire.fabDigestOperands
  let operation := BytesOp.fabHashToCurve type (operands.map Prod.fst)
  let (_, result) ← match operation.signature operands.length with
    | .ok signature => pure signature
    | .error message => throwErrorAt source message
  pure {value with
    before, type := .scalar result, term := .bytes operation (operands.map Prod.snd)}

def lowerHash (context : LowerContext) (site : Tree) :
    Hash Tree → ExprM Lowered
  | .poseidon2 domain left right => do
    let left ← coerce site (← lowerAs context left .native) .native
    let right ← coerce site (← lowerAs context right .native) .native
    pure (mergeLowered (.scalar .native) (.poseidon2 domain.getNat left.term right.term)
      [left, right])
  | .digest .persistent value => lowerBytesOperation context site .persistentHash32 [value]
  | .persistentValue value => lowerPersistentValue context "persistentHash" value none
  | .persistentValueCommit value opening =>
    lowerPersistentValue context "persistentCommit" value (some opening)
  | .digest .sha256 value => do lowerSha256 site (← context.lower value none Bool.false)
  | .digest .sha512 value => do lowerSha512 site (← context.lower value none Bool.false)
  | .digest .keccak256 value => do lowerKeccak site (← context.lower value none Bool.false)
  | .vector .persistentBytes values => lowerBytesOperation context site .persistentHashVector32 values
  | .vector .persistentNative values =>
    lowerBytesOperation context site .persistentHashNativeVector values
  | .vector .transientNative values =>
    lowerBytesOperation context site .transientHashNativeVector values
  | .persistentNative value => lowerBytesOperation context site .persistentHashNative [value]
  | .persistentPoint value => lowerBytesOperation context site .persistentHashPoint [value]
  | .transientValue value => lowerTransientValue context value
  | .valueToCurve value => lowerValueToCurve context value
  | .nativeToken => do context.lower (readTree (← nativeTokenSource)) none Bool.false
  | .tokenType domain address => do
    context.lower (readTree (← tokenTypeSource domain.source address.source)) none Bool.false
  | .typed .. | .commit .. | .outputNonce _ | .indexedNonce .. | .burnKey =>
    throwErrorAt site "unsupported readable witness expression"

/-- Returns the output with its fresh commitment disclosed, or refuses an opening or payload that breaks the rules. -/
def authorizeOutput (circuit : Syntax) (value : TSyntax `nlexpr) (inputs : List Input)
    (payloads : List AggregateInput) : CommandElabM (TSyntax `nlexpr) :=
  let scalars := fun (inputs : List Input) => inputs.map fun input => (input.name, input.ty)
  authorizeCommitmentOutput value
    (scalars inputs ++ payloads.map fun input => (input.name, .native))
    (scalars (inputs.filter (·.visibility == .public))) circuit

end Noctium.Authoring.Internal
