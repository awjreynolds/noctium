import Noctium.Compiler
import Noctium.Semantics
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open Noctium
open scoped Noctium

noctium_circuit fieldWrappedNarrow where
  public left : Native
  public right : Native
  output narrowed : UIntRange 11 := cast(UIntRange 11, add(left, right))
end

noctium_contract FieldWrappedNarrow where
  entry narrow uses fieldWrappedNarrow where
    return result : UIntRange 11 := narrowed
  end
end

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by this fixture"
}

private def modulus := Field.modulus

#guard match fieldWrappedNarrow.run context [("left", .native (modulus - 1)), ("right", .native 1)] with
  | .ok [("narrowed", .uint 10 0)] => Bool.true
  | _ => Bool.false
#guard match fieldWrappedNarrow.run context [("left", .native (modulus - 1)), ("right", .native 11)] with
  | .ok [("narrowed", .uint 10 10)] => Bool.true
  | _ => Bool.false
#guard match fieldWrappedNarrow.run context [("left", .native (modulus - 1)), ("right", .native 12)] with
  | .error _ => Bool.true
  | _ => Bool.false
#guard match fieldWrappedNarrow.run context [("left", .native 8), ("right", .native 3)] with
  | .error _ => Bool.true
  | _ => Bool.false

private def narrowEntry : Entrypoint :=
  (FieldWrappedNarrow.entrypoints.find? (·.name == "narrow")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower FieldWrappedNarrow.state narrowEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint FieldWrappedNarrow.state narrowEntry).isOk
