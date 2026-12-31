import Lean.Elab.Command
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
  | persistentValue (value : α)
  | persistentValueCommit (value opening : α)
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

def Hash.children : Hash α → List α
  | .nativeToken | .burnKey => []
  | .digest _ value | .persistentValue value | .persistentNative value | .persistentPoint value
  | .transientValue value | .valueToCurve value | .outputNonce value => [value]
  | .poseidon2 _ left right | .tokenType left right | .indexedNonce left right => [left, right]
  | .persistentValueCommit value opening => [value, opening]
  | .vector _ values | .typed _ _ _ values => values
  | .commit _ _ _ opening values => opening :: values

def readHashes (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Option (Hash α) :=
  match source with
  | `(nlexpr| poseidon2($domain:num, $left, $right)) =>
    some (.poseidon2 domain (read left) (read right))
  | `(nlexpr| persistentHash32($value)) => some (.digest .persistent (read value))
  | `(nlexpr| persistentHash($value)) => some (.persistentValue (read value))
  | `(nlexpr| persistentCommit($value, $opening)) =>
    some (.persistentValueCommit (read value) (read opening))
  | `(nlexpr| sha256($value)) => some (.digest .sha256 (read value))
  | `(nlexpr| sha512($value)) => some (.digest .sha512 (read value))
  | `(nlexpr| keccak256($value)) => some (.digest .keccak256 (read value))
  | `(nlexpr| persistentHashVector32([$values,*])) =>
    some (.vector .persistentBytes (values.getElems.toList.map read))
  | `(nlexpr| persistentHashNativeVector([$values,*])) =>
    some (.vector .persistentNative (values.getElems.toList.map read))
  | `(nlexpr| transientHashNativeVector([$values,*])) =>
    some (.vector .transientNative (values.getElems.toList.map read))
  | `(nlexpr| persistentHashNative($value)) => some (.persistentNative (read value))
  | `(nlexpr| persistentHashPoint($value)) => some (.persistentPoint (read value))
  | `(nlexpr| transientHashValue($value)) => some (.transientValue (read value))
  | `(nlexpr| hashToCurveValue($value)) => some (.valueToCurve (read value))
  | `(nlexpr| persistentHashFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .persistent environment type (values.getElems.toList.map read))
  | `(nlexpr| transientHashFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .transient environment type (values.getElems.toList.map read))
  | `(nlexpr| hashToCurveFab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .toCurve environment type (values.getElems.toList.map read))
  | `(nlexpr| sha512Fab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .sha512 environment type (values.getElems.toList.map read))
  | `(nlexpr| keccak256Fab($environment:ident, $type:ident, [$values,*])) =>
    some (.typed .keccak256 environment type (values.getElems.toList.map read))
  | `(nlexpr| persistentCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    some (.commit .persistent environment type (read opening) (values.getElems.toList.map read))
  | `(nlexpr| transientCommitFab($environment:ident, $type:ident, $opening, [$values,*])) =>
    some (.commit .transient environment type (read opening) (values.getElems.toList.map read))
  | `(nlexpr| nativeToken()) => some .nativeToken
  | `(nlexpr| tokenType($domain, $address)) => some (.tokenType (read domain) (read address))
  | `(nlexpr| shieldedOutputNonce($value)) => some (.outputNonce (read value))
  | `(nlexpr| shieldedIndexedNonce($index, $nonce)) =>
    some (.indexedNonce (read index) (read nonce))
  | `(nlexpr| shieldedBurnKey()) => some .burnKey
  | _ => none

def opaqueHashMessage (operation : String) : String :=
  s!"{operation} does not accept OpaqueBytes or OpaqueString.\nhelp: Declare the value as 'Bytes n' with a fixed length."

def nativeTokenSource : CommandElabM (TSyntax `nlexpr) := `(nlexpr| bytes32(""))

def tokenTypeSource (domain address : TSyntax `nlexpr) : CommandElabM (TSyntax `nlexpr) :=
  `(nlexpr| persistentHashVector32([bytes32("midnight:derive_token"), $domain, $address]))

end Noctium.Surface
