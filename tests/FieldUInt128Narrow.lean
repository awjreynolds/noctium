import Noctium.Compiler
import Noctium.Semantics
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open Noctium
open scoped Noctium

noctium_circuit fieldUInt128Narrow where
  public value : Native
  output narrowed : UInt 128 := cast(UInt 128, value)
end

noctium_contract FieldUInt128Narrow where
  entry narrow uses fieldUInt128Narrow where
    return result : UInt 128 := narrowed
  end
end

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by this fixture"
}

private def maximum := 340282366920938463463374607431768211455

#guard match fieldUInt128Narrow.run context [("value", .native 0)] with
  | .ok [("narrowed", .uint bound result)] => bound == maximum && result == 0
  | _ => Bool.false
#guard match fieldUInt128Narrow.run context [("value", .native 170141183460469231731687303715884105728)] with
  | .ok [("narrowed", .uint bound result)] =>
      bound == maximum && result == 170141183460469231731687303715884105728
  | _ => Bool.false
#guard match fieldUInt128Narrow.run context [("value", .native maximum)] with
  | .ok [("narrowed", .uint bound result)] => bound == maximum && result == maximum
  | _ => Bool.false
#guard match fieldUInt128Narrow.run context [("value", .native (maximum + 1))] with
  | .error _ => Bool.true
  | _ => Bool.false

private def narrowEntry : Entrypoint :=
  (FieldUInt128Narrow.entrypoints.find? (·.name == "narrow")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower FieldUInt128Narrow.state narrowEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint FieldUInt128Narrow.state narrowEntry).isOk
