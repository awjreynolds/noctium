import Noctium.Frontend

open scoped Noctium

noctium_witness visitValue(index : UInt 8) : Native
noctium_witness visitValue16(index : UInt 16) : Native

noctium_witness_circuit witnessLoop16 where
  for index in 0 ..< 16 do
    let value : Native := witness visitValue(cast(UInt 8, index))
    assert eq(value, 0), "value must be 0"
  end
  output checked : Native := 0
end

-- The C control smoke test supplies zero for every host-only reply.
noctium_witness_circuit witnessLoop32 where
  for index in 0 ..< 32 do
    let value : Native := witness visitValue(cast(UInt 8, index))
    assert eq(value, 0), "value must be 0"
  end
  output checked : Native := 0
end

-- Distinct replies make any permutation observable in native execution.
noctium_witness_circuit indexedVisits32 where
  for index in 0 ..< 32 do
    let value : Native := witness visitValue(cast(UInt 8, index))
    assert eq(value, index), "value does not match index"
  end
  output checked : Native := 0
end

noctium_witness_circuit witnessLoop1025 where
  for index in 0 ..< 1025 do
    let value : Native := witness visitValue16(cast(UInt 16, index))
    assert eq(value, index), "value does not match index"
  end
  output checked : Native := 0
end

noctium_contract FiniteWitnessLoopDepth where
  entry witnessLoop16 uses witnessLoop16 where
    return result : Native := checked
  end
  entry witnessLoop32 uses indexedVisits32 where
    return result : Native := checked
  end
  entry witnessLoop1025 uses witnessLoop1025 where
    return result : Native := checked
  end
end

section

open Noctium Noctium.Helpers

private def guardedReturningLoop : Program := {
  witnesses := [{
    name := "visit"
    operation := "noctium.visit.v1"
    capability := "visit"
    parameters := [{name := "index", type := .scalar (.uint 65535)}]
    result := .scalar .native}]
  declarations := [{
    id := ⟨0, 0⟩
    name := "guardedLoop"
    parameters := [⟨"enabled", .bool⟩]
    result := .scalar .native
    body := [
      .branch (.ref "enabled") [
        .forRange "index" 0 3 [
          .bind "value" (.scalar .native)
            (.witnessCall "loop-visit" "visit" [.cast (.uint 65535) (.ref "index")]),
          .assert (.eq (.ref "value") (.native 0))]] [],
      .return (some (.native 0))]}]
  exports := [{
    name := "guardedLoop"
    target := ⟨0, 0⟩
    inputs := [{name := "enabled", ty := .bool, visibility := .public}]}]
}

-- Prior argument casts must not accumulate in the next iteration's guard.
#guard match compileHostedWitnessWithLimits {} guardedReturningLoop "guardedLoop" with
  | .ok lowered =>
    lowered.calls.all (·.guarded) &&
      match lowered.calls.map (fun call => NativeExpression.toJson call.guard) with
      | [first, second, third] => first == second && second == third
      | _ => Bool.false
  | .error _ => Bool.false

end
