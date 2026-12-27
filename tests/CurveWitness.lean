import Noctium.Frontend

open scoped Noctium

noctium_witness echoScalar(value : JubjubScalar) : JubjubScalar
noctium_witness echoPoint(value : JubjubPoint) : JubjubPoint

noctium_witness_circuit curveCheck where
  private scalar : JubjubScalar
  private point : JubjubPoint
  private expectedScalar : JubjubScalar
  private expectedPoint : JubjubPoint
  let returnedScalar : JubjubScalar := witness echoScalar(scalar)
  let returnedPoint : JubjubPoint := witness echoPoint(point)
  assert eq(returnedScalar, expectedScalar), "returnedScalar does not match expectedScalar"
  assert eq(returnedPoint, expectedPoint), "returnedPoint does not match expectedPoint"
  output scalarMatches : Bool := disclose(eq(returnedScalar, expectedScalar))
end

noctium_contract CurveWitness where
  entry claim uses curveCheck where
    assert eq(scalarMatches, true), "scalarMatches must be true"
  end
end
