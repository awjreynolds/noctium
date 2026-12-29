import Noctium.Semantics
import Noctium.Types.ValueExpressions

namespace Noctium.Types

private def evalAux (context : EvalContext) (environment : EvalEnv) : Nat → AggregateExpression → Except String AggregateValue
  | 0, _ => throw "aggregate expression evaluation exhausted checked fuel"
  | fuel + 1, expression => do
    match expression with
    | .unit => pure .unit
    | .scalar value =>
      match value with
      | ⟨.jubjubPoint, expression⟩ => do
        let (x, y) ← Noctium.Expr.eval (ty := .jubjubPoint) context environment expression
        pure (.jubjubPoint x y)
      | ⟨.foreign (.point curve), expression⟩ => do
        pure (.foreignPoint curve (← Noctium.Expr.eval (ty := .foreign (.point curve)) context environment expression))
      | _ => do
        let number ← match value with
          | ⟨.native, value⟩ => value.eval context environment
          | ⟨.bool, value⟩ => pure (if ← value.eval context environment then 1 else 0)
          | ⟨.uint maximum, expression⟩ => @Noctium.Expr.eval (.uint maximum) context environment expression
          | ⟨.bytes _, _⟩ => throw "byte strings require an aggregate bytes expression"
          | ⟨.opaqueBytes, _⟩ => throw "OpaqueBytes cannot be reconstructed from a Compress field"
          | ⟨.opaqueString, _⟩ => throw "OpaqueString cannot be reconstructed from a Compress field"
          | ⟨.jubjubScalar, expression⟩ => Noctium.Expr.eval (ty := .jubjubScalar) context environment expression
          | ⟨.jubjubPoint, _⟩ | ⟨.foreign (.point _), _⟩ => throw "unreachable aggregate point expression"
          | ⟨.foreign (.base curve), expression⟩ =>
            Noctium.Expr.eval (ty := .foreign (.base curve)) context environment expression
          | ⟨.foreign (.scalar curve), expression⟩ =>
            Noctium.Expr.eval (ty := .foreign (.scalar curve)) context environment expression
        pure (.scalar value.type number)
    | .tuple values => pure (.tuple (← values.mapM (evalAux context environment fuel)))
    | .structure id fields => pure (.structure id (← fields.mapM fun (name, value) => do pure (name, ← evalAux context environment fuel value)))
    | .enumeration id variant fields => pure (.enumeration id variant (← fields.mapM fun (name, value) => do pure (name, ← evalAux context environment fuel value)))
    | .vector values => pure (.vector (← values.mapM (evalAux context environment fuel)))
    | .bytes values => pure (.bytes (← values.mapM (Expr.eval context environment)))

def evaluateExpression (type : CompiledType) (types : TypeEnv) (value : TypedExpression type types)
    (context : EvalContext) (environment : EvalEnv) : Except String (TypedValue type) := do
  checkValue type (← evalAux context environment (type.checked.layoutNodes + 1) value.expression)

end Noctium.Types
