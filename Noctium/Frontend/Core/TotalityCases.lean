import Noctium.Frontend.Core.Totality

namespace Noctium.Frontend.Core.Internal.TotalityCases
open Lean Elab Command

private def operationsThatCanFail : List String := [
  "opaqueBytesProjection", "opaqueStringProjection", "sliceBytes", "fromBytes32", "fromBytes",
  "jubjubFromCoordinates", "hashToCurve", "foreignEncodedField", "foreignUnary", "foreignBinary",
  "foreignToBytes", "foreignFromBytes", "sub", "usub", "inv", "cast", "assertE"]

run_cmd do
  let some (.inductInfo expression) := (← getEnv).find? ``Noctium.Expr
    | throwError "Noctium.Expr is missing"
  let found := expression.ctors.filter fun name => !alwaysEvaluates (mkIdent name)
  let found := found.map fun name => name.getString!
  unless found.mergeSort == operationsThatCanFail.mergeSort do
    throwError "decide for each operation whether it can fail: {found}"

private def decides (term : CommandElabM (TSyntax `term)) (wanted : _root_.Bool) :
    CommandElabM Unit := do
  let term ← term
  unless alwaysEvaluates term == wanted do throwError "wrong decision for {term}"

run_cmd do
  let byte ← `(Noctium.Ty.uint 255)
  let wide ← `(Noctium.Ty.uint 65535)
  let value ← `(@Noctium.Expr.ref $byte "a")
  decides `(Noctium.Expr.cast (source := $byte) $wide $value) Bool.true
  decides `(Noctium.Expr.cast (source := $byte) $byte $value) Bool.true
  decides `(Noctium.Expr.cast (source := $byte) Noctium.Ty.native $value) Bool.true
  decides `(Noctium.Expr.cast (source := $wide) $byte $value) Bool.false
  decides `(Noctium.Expr.cast $wide $value) Bool.false
  decides `(Noctium.Expr.cast Noctium.Ty.native $value) Bool.false
  decides `(Noctium.Expr.cast (source := Noctium.Ty.native) $wide $value) Bool.false
  decides `(Noctium.Expr.cast (source := $byte) $wide (Noctium.Expr.usub $value $value)) Bool.false
  decides `(Noctium.Expr.eq $value $value) Bool.true
  decides `(Noctium.Expr.eq (Noctium.Expr.cast $byte $value) $value) Bool.false
  decides `(Noctium.Expr.eq (Noctium.Expr.ult $value $value) (Noctium.Expr.bool Bool.false)) Bool.true
  decides `(@Noctium.Expr.ref Noctium.Ty.jubjubPoint "a") Bool.true
  decides `(Noctium.Expr.ref (ty := Noctium.Ty.jubjubPoint) "a") Bool.true
  let failing ← `(Noctium.Expr.usub $value $value)
  let user ← `(Noctium.Expr.eq $failing $value)
  unless alwaysEvaluates user [failing] && !alwaysEvaluates user [value] do
    throwError "only the part that was checked before is left out"
  decides `(Noctium.Expr.bytesLiteral 2 (1 :: ([] : List Nat))) Bool.true
  decides `(Noctium.Expr.persistentHashFab ownTypes ownType
    [Sigma.mk $byte $value]) Bool.true
  decides `(Noctium.Expr.persistentHashFab ownTypes ownType
    [Sigma.mk $byte (Noctium.Expr.usub $value $value)]) Bool.false
  decides `(Noctium.Wire.ScalarCodec.serialize codec $value 3 (by decide)) Bool.true
  decides `(Noctium.Wire.ScalarCodec.serialize codec (Noctium.Expr.inv $value) 3 (by decide)) Bool.false
  decides `(Noctium.Wire.newConversion $value) Bool.false

end Noctium.Frontend.Core.Internal.TotalityCases
