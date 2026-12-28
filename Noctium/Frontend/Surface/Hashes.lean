import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean Elab Command

inductive Digest
  | persistent
  | sha256
  | sha512
  | keccak256

inductive VectorHash
  | persistentBytes
  | persistentNative
  | transientNative

inductive TypedHash
  | persistent
  | transient
  | toCurve
  | sha512
  | keccak256

inductive Commitment
  | persistent
  | transient

inductive Hash (α : Type)
  | poseidon2 (domain : TSyntax `num) (left right : α)
  | digest (algorithm : Digest) (value : α)
  | vector (algorithm : VectorHash) (values : List α)
  | persistentNative (value : α)
  | persistentPoint (value : α)
  | transientValue (value : α)
  | valueToCurve (value : α)
  | typed (algorithm : TypedHash) (environment type : Ident) (values : List α)
  | commit (commitment : Commitment) (environment type : Ident) (opening : α) (values : List α)
  | nativeToken
  | tokenType (domain address : α)
  | outputNonce (value : α)
  | indexedNonce (index nonce : α)
  | burnKey

def readHashes (source : TSyntax `nlexpr) : Option (Hash (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| poseidon2($domain:num, $left, $right)) => some (.poseidon2 domain left right)
  | `(nlexpr| persistentHash32($value)) => some (.digest .persistent value)
  | `(nlexpr| sha256($value)) => some (.digest .sha256 value)
  | `(nlexpr| sha512($value)) => some (.digest .sha512 value)
  | `(nlexpr| keccak256($value)) => some (.digest .keccak256 value)
  | `(nlexpr| persistentHashVector32([$values,*])) =>
    some (.vector .persistentBytes values.getElems.toList)
  | `(nlexpr| persistentHashNativeVector([$values,*])) =>
    some (.vector .persistentNative values.getElems.toList)
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    some (.vector .transientNative values.getElems.toList)
  | `(nlexpr| persistentHashNative($value)) => some (.persistentNative value)
  | `(nlexpr| persistentHashPoint($value)) => some (.persistentPoint value)
  | `(nlexpr| transientHashValue($value)) => some (.transientValue value)
  | `(nlexpr| hashToCurveValue($value)) => some (.valueToCurve value)
  | `(nlexpr| persistentHashFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .persistent environment type values.getElems.toList)
  | `(nlexpr| transientHashFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .transient environment type values.getElems.toList)
  | `(nlexpr| hashToCurveFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .toCurve environment type values.getElems.toList)
  | `(nlexpr| sha512Fab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .sha512 environment type values.getElems.toList)
  | `(nlexpr| keccak256Fab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .keccak256 environment type values.getElems.toList)
  | `(nlexpr| persistentCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    some (.commit .persistent environment type opening values.getElems.toList)
  | `(nlexpr| transientCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    some (.commit .transient environment type opening values.getElems.toList)
  | `(nlexpr| nativeToken()) => some .nativeToken
  | `(nlexpr| tokenType($domain, $address)) => some (.tokenType domain address)
  | `(nlexpr| shieldedOutputNonce($value)) => some (.outputNonce value)
  | `(nlexpr| shieldedIndexedNonce($index, $nonce)) => some (.indexedNonce index nonce)
  | `(nlexpr| shieldedBurnKey()) => some .burnKey
  | _ => none

def nativeTokenSource : CommandElabM (TSyntax `nlexpr) := `(nlexpr| bytes32(""))

def tokenTypeSource (domain address : TSyntax `nlexpr) : CommandElabM (TSyntax `nlexpr) :=
  `(nlexpr| persistentHashVector32([bytes32("midnight:derive_token"), $domain, $address]))

end Noctium.Surface
