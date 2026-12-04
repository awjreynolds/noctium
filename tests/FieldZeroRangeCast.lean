import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit fieldZeroRangeCast where
  public value : Native
  output narrowed : UInt 0 := cast(UInt 0, value)
end

noctium_contract FieldZeroRangeCast where
  entry narrow uses fieldZeroRangeCast where
    return result : UInt 0 := narrowed
  end
end

private def fieldZeroRangeCastEntry : Entrypoint :=
  (FieldZeroRangeCast.entrypoints.find? (·.name == "narrow")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower FieldZeroRangeCast.state fieldZeroRangeCastEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint FieldZeroRangeCast.state fieldZeroRangeCastEntry).isOk
