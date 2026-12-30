import Noctium.Frontend.Core.Entry

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface
open scoped Noctium

private def merkleForeignFieldWidths : Foreign.Kind → List Nat
  | .base _ | .scalar .secp256k1 | .scalar .secp256r1 => [24, 8]
  | .scalar .curve25519 => [26, 7]
  | .point .curve25519 => [24, 8, 24, 8]
  | .point .secp256k1 | .point .secp256r1 => [24, 8, 24, 8, 32]

namespace Frontend.Core.Internal

def merkleLeafWidth : Ty → Option Nat
  | .native => some 32
  | .bool => some 1
  | .uint maximum => some (maximum.log2 / 8 + 1)
  | .bytes length => some length
  | .jubjubPoint => some 64
  | .foreign kind => some (merkleForeignFieldWidths kind).sum
  | _ => none

end Frontend.Core.Internal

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

namespace Frontend.Core.Internal

def merkleLeafHash (values : List (Ty × TSyntax `term)) :
    CommandElabM (TSyntax `term) := do
  let chunks ← values.mapM fun (ty, value) => encodeMerkleLeafScalar ty value
  let domain ← `(Noctium.Expr.bytesLiteral 6 [109, 100, 110, 58, 108, 104])
  let bytes ← concatMerkleLeafBytes (domain :: chunks)
  `(Noctium.Expr.sha256 $bytes)

def merkleLeafValues (state : EntryEffects) (ty : MerkleLeafType)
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
      let found ← walk {state.scope with mode := .uint} (readTree value)
      let ordinal := match found.top.nominal with
        | some (.uint ordinal) => some ordinal
        | _ => none
      let some actual ← enumForOrdinal ordinal
        | throwErrorAt value "MerkleTree enum leaf type mismatch"
      unless actual == enumeration do
        throwErrorAt value "MerkleTree enum leaf type mismatch"
      pure [(enumeration.valueType,
        ← checkedExpression state.env value enumeration.valueType)]

def merkleWriteTerm (storage : TSyntax `ident) (keys hash : TSyntax `term)
    (nested : _root_.Bool) (index : Option (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  let name := stringTerm storage.getId.toString
  match nested, index with
  | Bool.false, none => `(Noctium.Effect.merkleTreeInsertHash $name $hash)
  | Bool.true, none => `(Noctium.Effect.merkleTreeInsertHashAt $name $keys $hash)
  | Bool.false, some index => `(Noctium.Effect.merkleTreeInsertHashIndex $name $hash $index)
  | Bool.true, some index => `(Noctium.Effect.merkleTreeInsertHashIndexAt $name $keys $hash $index)

def elaborateTypedMerkleWrite (schema : List (String × StateKind)) (path : TSyntax `nlpath)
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

end Frontend.Core.Internal

end Noctium
