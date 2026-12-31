import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Hashes
import Noctium.ShieldedBurn
import Noctium.Wire

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree
private abbrev Operand := Ty × TSyntax `term

private def bytesListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Noctium.Expr (Noctium.Ty.bytes 32))))
  | value :: rest => do
    let tail ← bytesListTerm rest
    `($value :: $tail)

private def typedListTerm : List (TSyntax `term) → CommandElabM (TSyntax `term)
  | [] => `(([] : List (Sigma Noctium.Expr)))
  | value :: rest => do
    let tail ← typedListTerm rest
    `($value :: $tail)

private def nativeOperand (lower : Lower) (source : Source) : CommandElabM Operand := do
  if let some numeral ← numeralAs? source .native then return (.native, numeral)
  lower source

private def leafOperand (lower : Lower) (source : Source) : CommandElabM Operand := do
  if let some number := source.numeral? then
    throwErrorAt source
      s!"a literal here needs its leaf type, for example cast(Native, {number.getNat})"
  lower source

private def typedLeaf (lower : Lower) (source : Source) : CommandElabM (TSyntax `term) := do
  let (type, value) ← leafOperand lower source
  `(Sigma.mk $(← tyTerm type) $value)

private def lowerKeccak (lower : Lower) (site value : Source) : CommandElabM Operand := do
  let (type, value) ← lower value
  match type with
  | .bytes _ => pure (.bytes 32, ← `(Noctium.Expr.keccak256 $value))
  | .native => do
    let environment ← `(({} : Noctium.Types.CompositeEnv))
    let nativeType ← tyTerm .native
    let payloadType ← `(Noctium.Types.CompositeType.tuple
      [Noctium.Types.CompositeType.scalar $nativeType])
    let payloadValue ← `(Sigma.mk $nativeType $value)
    let payloadValues ← typedListTerm [payloadValue]
    pure (.bytes 32, ← `(Noctium.Expr.keccak256Fab $environment $payloadType $payloadValues))
  | .foreign (.point .secp256k1) =>
    pure (.bytes 32, ← `(Noctium.Expr.keccak256Secp256k1Point $value))
  | .foreign (.point _) => throwErrorAt site "keccak256 point overload supports Secp256k1Point"
  | _ => throwErrorAt site "keccak256 requires a Bytes, Native, or Secp256k1Point expression"

private def lowerDigest (lower : Lower) (site : Source) (algorithm : Digest) (value : Source) :
    CommandElabM Operand := do
  let bytes := fun (name : String) => do
    let (type, term) ← lower value
    let .bytes _ := type | throwErrorAt site s!"{name} requires a Bytes expression"
    pure term
  match algorithm with
  | .persistent =>
    let (type, term) ← lower value
    unless type == .bytes 32 do
      throwErrorAt value s!"persistentHash32 expects Bytes32, found {
        diagnosticType type}.\nhelp: Pass the 32-byte value you want to hash."
    pure (.bytes 32, ← `(Noctium.Expr.persistentHash32 $term))
  | .sha256 => pure (.bytes 32, ← `(Noctium.Expr.sha256 $(← bytes "sha256")))
  | .sha512 => pure (.bytes 64, ← `(Noctium.Expr.sha512 $(← bytes "sha512")))
  | .keccak256 => lowerKeccak lower site value

private def lowerVector (lower : Lower) (site : Source) (algorithm : VectorHash)
    (sources : List Source) : CommandElabM Operand := do
  match algorithm with
  | .persistentBytes =>
    let values ← sources.mapM fun source => do
      let (type, value) ← lower source
      unless type == .bytes 32 do
        throwErrorAt value "persistentHashVector32 accepts only Bytes32 elements"
      pure value
    unless values.length ≥ 1 && values.length ≤ 32 do
      throwErrorAt site "persistentHashVector32 requires 1 to 32 Bytes32 elements"
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashVector32 $(← bytesListTerm values)))
  | .persistentNative =>
    let values ← sources.mapM fun source => do
      let (type, value) ← nativeOperand lower source
      unless type == .native do
        throwErrorAt value "persistentHashNativeVector accepts only Native fields"
      pure value
    unless values.length ≥ 1 && values.length ≤ 32 do
      throwErrorAt site "persistentHashNativeVector requires 1 to 32 Native fields"
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashNativeVector $(← nativeExprListTerm values)))
  | .transientNative =>
    unless sources.length ≤ Types.maxCryptoOperands do
      throwErrorAt site
        s!"transient hash input count exceeds the maximum of {Types.maxCryptoOperands}"
    let values ← sources.mapM fun source => do
      let (type, value) ← nativeOperand lower source
      unless type == .native do
        throwErrorAt source "transientHashNativeVector accepts only Native fields"
      pure value
    pure (.native, ← `(Noctium.Expr.transientHash $(← nativeExprListTerm values)))

private def layoutTerms (environment type : Ident) :
    CommandElabM (TSyntax `term × TSyntax `term) := do
  let environment ← liftCoreM <| resolveGlobalConstNoOverload environment
  let type ← liftCoreM <| resolveGlobalConstNoOverload type
  pure (⟨mkIdent environment⟩, ⟨mkIdent type⟩)

private def lowerTyped (lower : Lower) (site : Source) (algorithm : TypedHash)
    (environment type : Ident) (sources : List Source) : CommandElabM Operand := do
  let (environment, type) ← layoutTerms environment type
  let limit := Types.defaultLimits.maxExpandedNodes
  let filled := fun (name : String) =>
    unless !sources.isEmpty && sources.length ≤ limit do
      throwErrorAt site s!"{name} requires 1 to {limit} values"
  let values := do typedListTerm (← sources.mapM (typedLeaf lower))
  match algorithm with
  | .persistent =>
    unless sources.length ≤ limit do
      throwErrorAt site s!"persistentHashFab accepts at most {limit} values"
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashFab $environment $type $(← values)))
  | .transient =>
    unless sources.length ≤ Types.maxCryptoOperands do
      throwErrorAt site "transientHashFab accepts at most 1024 logical leaf values"
    pure (.native, ← `(Noctium.Expr.transientHashFab $environment $type $(← values)))
  | .toCurve =>
    filled "hashToCurveFab"
    pure (.jubjubPoint, ← `(Noctium.Expr.hashToCurveFab $environment $type $(← values)))
  | .sha512 =>
    filled "sha512Fab"
    pure (.bytes 64, ← `(Noctium.Expr.sha512Fab $environment $type $(← values)))
  | .keccak256 =>
    filled "keccak256Fab"
    pure (.bytes 32, ← `(Noctium.Expr.keccak256Fab $environment $type $(← values)))

private def lowerCommit (strict lower : Lower) (site : Source) (commitment : Commitment)
    (layout : Ident × Ident) (opening : Source) (sources : List Source) :
    CommandElabM Operand := do
  let (environment, type) ← layoutTerms layout.1 layout.2
  let (name, openingType) := match commitment with
    | .persistent => ("persistentCommitFab", Ty.bytes 32)
    | .transient => ("transientCommitFab", .native)
  let opening ← lowerAs strict opening openingType
  let limit := Types.defaultLimits.maxExpandedNodes
  unless sources.length ≤ limit do
    throwErrorAt site s!"{name} accepts at most {limit} values"
  let values ← typedListTerm (← sources.mapM (typedLeaf lower))
  match commitment with
  | .persistent =>
    pure (.bytes 32, ← `(Noctium.Expr.persistentCommitFab $environment $type $opening $values))
  | .transient =>
    pure (.native, ← `(Noctium.Expr.transientCommitFab $environment $type $opening $values))

private def leafLayout (operation : String) (site : Source) (type : Ty) :
    CommandElabM (TSyntax `term) := do
  match type with
  | .bytes length => `(Noctium.Types.CompositeType.bytes $(natTerm length))
  | .opaqueBytes | .opaqueString => throwErrorAt site (Surface.opaqueHashMessage operation)
  | _ => `(Noctium.Types.CompositeType.scalar $(← tyTerm type))

private def persistentPayload (operation : String) (lower : Lower) (source : Source)
    (fuel : Nat := Types.defaultLimits.maxLayoutNodes) :
    CommandElabM (TSyntax `term × List Operand) := do
  let remaining + 1 := fuel | throwErrorAt source s!"{operation} exceeds the layout node limit"
  match source.form with
  | .aggregate (.sequence .tuple items) =>
    if items.isEmpty then throwErrorAt source s!"{operation} needs at least one tuple member"
    let parts ← items.mapM fun item => do
      if item.spread then
        throwErrorAt item.value s!"{operation} needs explicit tuple members here. Use tupleAt for one member."
      persistentPayload operation lower item.value remaining
    let layouts := (parts.map Prod.fst).toArray
    pure (← `(Noctium.Types.CompositeType.tuple [$layouts,*]), parts.flatMap Prod.snd)
  | _ =>
    let (type, value) ← leafOperand lower source
    pure (← leafLayout operation source type, [(type, value)])
termination_by structural fuel

private def persistentOperands (site : Source) (values : List Operand) :
    CommandElabM (TSyntax `term) := do
  let limit := Types.defaultLimits.maxExpandedNodes
  unless values.length ≤ limit do
    throwErrorAt site s!"a persistent hash or commitment accepts at most {limit} values"
  typedListTerm (← values.mapM fun (type, value) => do `(Sigma.mk $(← tyTerm type) $value))

private def lowerPersistentValue (lower : Lower) (source : Source) : CommandElabM Operand := do
  let (layout, values) ← persistentPayload "persistentHash" lower source
  if let .aggregate (.sequence .tuple _) := source.form then
    if values.length ≤ 32 && values.all (·.1 == .bytes 32) then
      let words ← bytesListTerm (values.map Prod.snd)
      return (.bytes 32, ← `(Noctium.Expr.persistentHashVector32 $words))
    let terms ← persistentOperands source values
    return (.bytes 32, ← `(Noctium.Expr.persistentHashFab {} $layout $terms))
  match values with
  | [(.bytes 32, value)] => pure (.bytes 32, ← `(Noctium.Expr.persistentHash32 $value))
  | [(.native, value)] => pure (.bytes 32, ← `(Noctium.Expr.persistentHashNative $value))
  | _ => do
    let terms ← persistentOperands source values
    pure (.bytes 32, ← `(Noctium.Expr.persistentHashFab {}
      (Noctium.Types.CompositeType.tuple [$layout]) $terms))

private def lowerPersistentValueCommit (strict lower : Lower) (source opening : Source) :
    CommandElabM Operand := do
  let (layout, values) ← persistentPayload "persistentCommit" lower source
  let opening ← lowerAs strict opening (.bytes 32)
  let terms ← persistentOperands source values
  pure (.bytes 32, ← `(Noctium.Expr.persistentCommitFab {} $layout $opening $terms))

private def lowerPersistentPoint (lower : Lower) (value : Source) : CommandElabM Operand := do
  let point ← lowerAs lower value .jubjubPoint
  let x ← `(Noctium.Expr.jubjubCoordinate $point 0)
  let y ← `(Noctium.Expr.jubjubCoordinate $point 1)
  let values ← nativeExprListTerm [x, y]
  pure (.bytes 32, ← `(Noctium.Expr.persistentHashNativeVector $values))

private def lowerTransientValue (lower : Lower) (source : Source) : CommandElabM Operand := do
  let (type, value) ← nativeOperand lower source
  unless (ScalarPolicy.validate type.scalarKind).isOk do
    throwErrorAt source "transientHashValue requires Native, Bool or UInt"
  let value ← if type == .native then pure value
    else `(Noctium.Expr.cast (source := $(← tyTerm type)) Noctium.Ty.native $value)
  pure (.native, ← `(Noctium.Expr.transientHash [$value]))

def lowerHash (walk : Walk) (scope : NameScope) (site : Source) (form : Hash Source) :
    CommandElabM (Reading Checked) :=
  match form with
  | .persistentValue value =>
    withEnumLeaves walk scope site fun _ lower => raw <$> lowerPersistentValue lower value
  | .persistentValueCommit value opening =>
    withEnumLeaves walk scope site fun strict lower =>
      raw <$> lowerPersistentValueCommit strict lower value opening
  | .typed algorithm environment type values =>
    withEnumLeaves walk scope site fun _ lower =>
      raw <$> lowerTyped lower site algorithm environment type values
  | .commit commitment environment type opening values =>
    withEnumLeaves walk scope site fun strict lower =>
      raw <$> lowerCommit strict lower site commitment (environment, type) opening values
  | _ => withoutNominals walk scope site fun _ lower => do
    match form with
    | .poseidon2 domain left right => do
      let left ← lowerAs lower left .native
      let right ← lowerAs lower right .native
      pure (raw (.native, ← `(Noctium.Expr.poseidon2 $domain $left $right)))
    | .digest algorithm value => raw <$> lowerDigest lower site algorithm value
    | .vector algorithm values => raw <$> lowerVector lower site algorithm values
    | .persistentNative value => do
      let (type, value) ← nativeOperand lower value
      unless type == .native do
        throwErrorAt site "persistentHashNative requires a Native field expression"
      pure (raw (.bytes 32, ← `(Noctium.Expr.persistentHashNative $value)))
    | .persistentPoint value => raw <$> lowerPersistentPoint lower value
    | .transientValue value => raw <$> lowerTransientValue lower value
    | .valueToCurve _ => throwErrorAt site "unsupported Noctium expression"
    | .typed .. | .commit .. | .persistentValue _ | .persistentValueCommit .. =>
      throwErrorAt site "unsupported Noctium expression"
    | .nativeToken => do raw <$> lower (readTree (← nativeTokenSource))
    | .tokenType domain address => do raw <$> lower (readTree (← tokenTypeSource domain.source address.source))
    | .outputNonce value => do
      let value ← lowerAs lower value (.bytes 32)
      pure (raw (.bytes 32, ← `(Noctium.Wire.shieldedOutputNonce $value)))
    | .indexedNonce index nonce => do
      let index ← lowerAs lower index (.uint (2 ^ 128 - 1))
      let nonce ← lowerAs lower nonce (.bytes 32)
      pure (raw (.bytes 32, ← `(Noctium.Wire.shieldedIndexedNonce $index $nonce)))
    | .burnKey => pure (.named (.bytes 32, none) (← `(Noctium.shieldedBurnAddress.recipient))
        {leaf := .ofRole (.nominal .zswapCoinPublicKey)})

end Noctium.Frontend.Core.Internal
