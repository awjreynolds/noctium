import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Types

private def zeroByteCurveEnvironment : CompositeEnv := {
  structures := [{id := "ZeroByteFabHashToCurve.Payload", fields := [
    {name := "count", type := .scalar (.uint 65535)},
    {name := "empty", type := .bytes 0},
    {name := "flag", type := .scalar .bool}
  ]}]
}

private def zeroByteCurvePayloadType : CompositeType :=
  .structure "ZeroByteFabHashToCurve.Payload"

noctium_circuit zeroByteFabCurveInputs where
  private count : UInt 16
  private empty : Bytes 0
  private flag : Bool
  output point : JubjubPoint := disclose(hashToCurveFab(
    zeroByteCurveEnvironment, zeroByteCurvePayloadType, [count, empty, flag]))
end

noctium_contract ZeroByteFabHashToCurve where
  entry hash uses zeroByteFabCurveInputs where
    return result : JubjubPoint := point
  end
end

/-- undisclosed private parameter 'count' -/
#guard_msgs (substring := true) in
noctium_circuit rejectsUndisclosedZeroBytePoint where
  private count : UInt 16
  private empty : Bytes 0
  private flag : Bool
  output point : JubjubPoint := hashToCurveFab(
    zeroByteCurveEnvironment, zeroByteCurvePayloadType, [count, empty, flag])
end
