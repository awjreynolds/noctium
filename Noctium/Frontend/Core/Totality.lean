import Noctium.Frontend.Core.Expression.Shared
import Noctium.GuardedExpression
import Noctium.Wire

namespace Noctium.Frontend.Core.Internal
open Lean

private def totalNames : List Name := [
  ``Noctium.Expr.native, ``Noctium.Expr.bool, ``Noctium.Expr.uint, ``Noctium.Expr.ref,
  ``Noctium.Expr.bytesLiteral, ``Noctium.Expr.bytes32Literal, ``Noctium.Expr.opaqueBytesEmpty,
  ``Noctium.Expr.opaqueStringEmpty, ``Noctium.Expr.boolAnd, ``Noctium.Expr.boolOr,
  ``Noctium.Expr.boolXor, ``Noctium.Expr.add, ``Noctium.Expr.mul, ``Noctium.Expr.uadd,
  ``Noctium.Expr.umul, ``Noctium.Expr.eq, ``Noctium.Expr.ult, ``Noctium.Expr.select,
  ``Noctium.Expr.letE, ``Noctium.Expr.disclose, ``Noctium.Expr.copyValue, ``Noctium.Expr.bytesAt,
  ``Noctium.Expr.bytesField, ``Noctium.Expr.concatBytes, ``Noctium.Expr.reverseBytes,
  ``Noctium.Expr.reverseBytes32, ``Noctium.Expr.toBytes32, ``Noctium.Expr.sha256,
  ``Noctium.Expr.sha512, ``Noctium.Expr.sha512Fab, ``Noctium.Expr.keccak256,
  ``Noctium.Expr.keccak256Fab, ``Noctium.Expr.keccak256Secp256k1Point,
  ``Noctium.Expr.persistentHash32, ``Noctium.Expr.persistentHashVector32,
  ``Noctium.Expr.persistentHashNative, ``Noctium.Expr.persistentHashNativeVector,
  ``Noctium.Expr.persistentHashFab, ``Noctium.Expr.persistentCommitFab,
  ``Noctium.Expr.transientHash, ``Noctium.Expr.transientHashFab,
  ``Noctium.Expr.transientCommitFab, ``Noctium.Expr.hashToCurveFab, ``Noctium.Expr.poseidon2,
  ``Noctium.Expr.jubjubScalarFromNative, ``Noctium.Expr.jubjubScalarToNative,
  ``Noctium.Expr.jubjubMulGenerator, ``Noctium.Expr.jubjubMul, ``Noctium.Expr.jubjubAdd,
  ``Noctium.Expr.jubjubNeg, ``Noctium.Expr.jubjubCoordinate, ``Noctium.Expr.foreignBase,
  ``Noctium.Expr.foreignScalar, ``Noctium.Expr.foreignPoint, ``Noctium.Expr.foreignIdentity,
  ``Noctium.Expr.nativeCallFields, ``Noctium.GuardedExpression.totalize,
  ``Noctium.Wire.upgradeFromNative, ``Noctium.Wire.shieldedOutputNonce,
  ``Noctium.Wire.shieldedIndexedNonce, `Noctium.shieldedBurnAddress.recipient, ``List.flatten,
  `Bool.true, `Bool.false, `m, `n]

private def bound? (type : TSyntax `term) : Option Nat :=
  match type with
  | `(Noctium.Ty.uint $maximum:num) => some maximum.getNat
  | _ => none

private def widens (source target : TSyntax `term) : _root_.Bool :=
  (bound? source).any fun found => (bound? target).any (found ≤ ·)

private def valueArguments? (term : TSyntax `term) : Option (List (TSyntax `term)) :=
  match term with
  | `(@Noctium.Expr.ref $_ $_) | `(Noctium.Expr.ref (ty := $_) $_)
  | `(Noctium.Expr.bytes32Literal $_)
  | `(Noctium.Expr.bytesLiteral $_ $_) | `(Noctium.GuardedExpression.zeroValue $_)
  | `(Noctium.Expr.foreignBase $_ $_) | `(Noctium.Expr.foreignScalar $_ $_)
  | `(Noctium.Expr.foreignPoint $_ $_) | `(Noctium.Expr.foreignIdentity $_)
  | `(([] : $_)) => some []
  | `(Noctium.Expr.disclose $_ $value) | `(Sigma.mk $_ $value)
  | `(Noctium.Expr.cast (source := $_) Noctium.Ty.native $value)
  | `(Noctium.Wire.ScalarCodec.serialize $_ $value $_ $_)
  | `(Noctium.Wire.ScalarCodec.encodeFrame $_ $value $_ $_)
  | `(Noctium.Wire.decodeWith (Noctium.Wire.reducingDecoder $_ $_) $_ $value) => some [value]
  | `(Noctium.Expr.persistentHashFab $_ $_ $values) | `(Noctium.Expr.transientHashFab $_ $_ $values)
  | `(Noctium.Expr.hashToCurveFab $_ $_ $values) | `(Noctium.Expr.sha512Fab $_ $_ $values)
  | `(Noctium.Expr.keccak256Fab $_ $_ $values) => some [values]
  | `(Noctium.Expr.persistentCommitFab $_ $_ $opening $values)
  | `(Noctium.Expr.transientCommitFab $_ $_ $opening $values) => some [opening, values]
  | `(Noctium.Expr.cast (source := $source) $target $value) =>
    if widens source target then some [value] else none
  | _ => none

def alwaysEvaluates (term : Syntax) (alreadyChecked : List Syntax := []) (depth := 100000) :
    _root_.Bool :=
  match depth with
  | 0 => _root_.Bool.false
  | depth + 1 =>
    let inside := fun part => alwaysEvaluates part alreadyChecked depth
    alreadyChecked.any (·.structEq term) ||
    match valueArguments? ⟨term⟩, term with
    | some values, _ => values.all fun value => inside value
    | none, .missing => _root_.Bool.false
    | none, .atom .. => _root_.Bool.true
    | none, .ident _ _ name _ => totalNames.contains name.eraseMacroScopes
    | none, .node _ kind children => kind == hygieneInfoKind || children.all inside

end Noctium.Frontend.Core.Internal
