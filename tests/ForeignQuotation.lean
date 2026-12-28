import Noctium.Frontend.Core

open Lean Elab Command Noctium

private def compareTerm (quoted : CommandElabM (TSyntax `term)) (expected : Lean.Expr) :
    CommandElabM Unit := do
  let syntaxTerm ← quoted
  liftTermElabM do
    let actual ← Lean.Elab.Term.elabTerm syntaxTerm none
    unless actual == expected do throwError "foreign quotation changed: {actual} expected {expected}"

run_cmd do
  for (curve, name) in [(Foreign.Curve.secp256k1, ``Foreign.Curve.secp256k1),
      (.secp256r1, ``Foreign.Curve.secp256r1), (.curve25519, ``Foreign.Curve.curve25519)] do
    let c := mkConst name
    for (kind, ctorName) in [(Foreign.Kind.base curve, ``Foreign.Kind.base),
        (.scalar curve, ``Foreign.Kind.scalar), (.point curve, ``Foreign.Kind.point)] do
      let k := mkApp (mkConst ctorName) c
      compareTerm (foreignKindTerm kind) k
      compareTerm (foreignUnaryOpTerm (.neg kind)) (mkApp (mkConst ``Foreign.UnaryOp.neg) k)
      compareTerm (foreignBinaryOpTerm (.add kind)) (mkApp (mkConst ``Foreign.BinaryOp.add) k)
      compareTerm (foreignBinaryOpTerm (.sub kind)) (mkApp (mkConst ``Foreign.BinaryOp.sub) k)
    for (kind, ctorName) in [(Foreign.FieldKind.base curve, ``Foreign.FieldKind.base),
        (.scalar curve, ``Foreign.FieldKind.scalar)] do
      let k := mkApp (mkConst ctorName) c
      compareTerm (foreignUnaryOpTerm (.inv kind)) (mkApp (mkConst ``Foreign.UnaryOp.inv) k)
      compareTerm (foreignBinaryOpTerm (.mul kind)) (mkApp (mkConst ``Foreign.BinaryOp.mul) k)
    for (op, ctorName) in [(Foreign.UnaryOp.mulGenerator curve, ``Foreign.UnaryOp.mulGenerator),
        (.x curve, ``Foreign.UnaryOp.x), (.y curve, ``Foreign.UnaryOp.y)] do
      compareTerm (foreignUnaryOpTerm op) (mkApp (mkConst ctorName) c)
    for (op, ctorName) in [(Foreign.BinaryOp.ecMul curve, ``Foreign.BinaryOp.ecMul),
        (.fromCoordinates curve, ``Foreign.BinaryOp.fromCoordinates)] do
      compareTerm (foreignBinaryOpTerm op) (mkApp (mkConst ctorName) c)
