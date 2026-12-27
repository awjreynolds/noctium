import Noctium.Compiler
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit plainInputs where
  private outer : Bool
  private inner : Bool
  private amount : UInt 8
  output both : Bool := disclose(andThen(outer, orElse(inner, eq(sub(amount, 1), 3))))
  output chosen : UInt 8 := disclose(ite(inner, ite(outer, 1, sub(amount, 1)), 7))
end

noctium_contract Plain where
  cell total : UInt 8
  entry update uses plainInputs where
    when both write total := chosen
    return result : Bool := both
  end
end

namespace Spaced

noctium_circuit plainInputs where
  private outer : Bool

  private inner : Bool
  private amount : UInt 8
  output both : Bool := disclose(andThen(outer, orElse(inner,

    eq(sub(amount, 1), 3))))

  output chosen : UInt 8 :=   disclose(ite(inner,
    ite(outer, 1, sub(amount, 1)), 7))
end

noctium_contract Plain where

  cell total : UInt 8
  entry update uses plainInputs where

    when both write total := chosen
    return result : Bool := both
  end
end

end Spaced

private def planOf (contract : Contract) : Except String Lean.Json := do
  let [ep] := contract.entrypoints | throw "expected one entrypoint"
  let form := Passes.pruneEntrypoint {ep with circuit := {ep.circuit with name := "plainInputs"}}
  let (plan, _) ←
    (Backend.Zkir.lowerPrunedEntrypoint contract.state form).mapError (·.message)
  Compiler.nativePlanJsonChecked .current `Plain contract.state contract.constructor form plan

#guard match planOf Plain, planOf Spaced.Plain with
  | .ok plain, .ok spaced => plain.compress == spaced.compress
  | _, _ => Bool.false

#guard match planOf Plain with
  | .ok plan => (plan.getObjValAs? Nat "schemaVersion").toOption == some 2 &&
      ((plan.getObjValD "circuit").getObjVal? "sharedBindings").toOption == some (.arr #[])
  | _ => Bool.false

private def nestedNames (plan : Lean.Json) : Except String (String × String) := do
  let circuit ← plan.getObjVal? "circuit"
  let #[first, _] ← circuit.getObjValAs? (Array Lean.Json) "outputs" | throw "expected two outputs"
  let outer ← first.getObjVal? "expression"
  let inner ← (← outer.getObjVal? "body").getObjVal? "yes"
  return (← outer.getObjValAs? String "name", ← inner.getObjValAs? String "name")

#guard match planOf Plain >>= nestedNames with
  | .ok (outer, inner) => outer != inner
  | _ => Bool.false
