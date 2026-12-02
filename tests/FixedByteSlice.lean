import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit fixedByteSlice where
  public payload : Bytes 33
  output tailWindow : Bytes 3 := disclose(sliceBytes(payload, 30, 33))
  output terminalWindow : Bytes 0 := disclose(sliceBytes(payload, 33, 33))
end

noctium_contract FixedByteSlice where
  entry windows uses fixedByteSlice where
    return tail : Bytes 3 := tailWindow
    return terminal : Bytes 0 := terminalWindow
  end
end

private def sliceContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by fixed byte slices"
}

private def slicePayload := (List.range 30).map (· + 1) ++ [0, 128, 255]

#guard match fixedByteSlice.run sliceContext [("payload", .bytes 33 slicePayload)] with
  | .ok [("tailWindow", .bytes 3 [0, 128, 255]), ("terminalWindow", .bytes 0 [])] => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match fixedByteSlice.run sliceContext [("payload", .bytes 32 (slicePayload.take 32))] with
  | .error _ => _root_.Bool.true
  | .ok _ => _root_.Bool.false

/-- error: byte slice bounds must satisfy 0 ≤ start ≤ end ≤ 33 -/
#guard_msgs in
noctium_circuit outOfBoundsFixedByteSlice where
  public payload : Bytes 33
  output invalid : Bytes 3 := disclose(sliceBytes(payload, 31, 34))
end
