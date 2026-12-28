import Noctium.Compiler
import Noctium.Frontend
import Noctium.Verification.ShippedGuardedCertificate

namespace LessThanCertificate

open scoped Noctium
open Lean Noctium Verification Backend

noctium_circuit quotaInputs where
  private count : UInt 32
end

noctium_contract QuotaAtMost where
  cell left : UInt 32
  constructor(left : UInt 32) where initialize left := left end
  entry take uses quotaInputs arguments [count] where
    read left as available
    assert disclose(count <= available), "insufficient quota"
  end
end

noctium_contract QuotaBelow where
  cell left : UInt 32
  constructor(left : UInt 32) where initialize left := left end
  entry take uses quotaInputs arguments [count] where
    read left as available
    assert disclose(count < available), "insufficient quota"
  end
end

noctium_circuit narrowInputs where
  private count : UIntRange 9
end

noctium_contract MixedWidths where
  cell left : UIntRange 1000
  constructor(left : UIntRange 1000) where initialize left := left end
  entry take uses narrowInputs arguments [count] where
    read left as available
    assert disclose(count < available), "insufficient quota"
  end
end

noctium_circuit pairInputs where
  private first : UInt 32
  private second : UInt 32
end

noctium_contract GuardedDifference where
  cell difference : UInt 32
  constructor(difference : UInt 32) where initialize difference := difference end
  entry record uses pairInputs arguments [first, second] where
    when disclose(second < first) write difference := disclose(sub(first, second))
  end
end

noctium_circuit wideInputs where
  private count : UInt 248
end

noctium_contract WidestOrder where
  cell left : UInt 248
  constructor(left : UInt 248) where initialize left := left end
  entry take uses wideInputs arguments [count] where
    read left as available
    assert disclose(count < available), "insufficient quota"
  end
end

private def emitted (state : List StateDecl) (call : Entrypoint) : String :=
  match Zkir.lowerEntrypoint state call .rangeAndAssertions with
  | .ok circuit => circuit.pretty ++ "\n"
  | .error _ => ""

private def bytes (text : String) : ArtifactBytes.Bytes := text.toUTF8.data.toList

private def verdicts (contract : Contract) (text : String) : List _root_.Bool :=
  contract.entrypoints.flatMap fun call =>
    [ShippedCertificate.check, ShippedGuardedCertificate.check].map
      (· contract.state call (bytes text))

private def circuit (contract : Contract) : String :=
  contract.entrypoints.headD {name := "", circuit := {name := ""}} |> emitted contract.state

#guard [QuotaAtMost, QuotaBelow, MixedWidths, WidestOrder].all fun contract =>
  verdicts contract (circuit contract) == [Bool.true, Bool.true]

#guard verdicts GuardedDifference (circuit GuardedDifference) == [Bool.false, Bool.true]

#guard verdicts QuotaAtMost (circuit QuotaBelow) == [Bool.false, Bool.false]
#guard verdicts QuotaBelow (circuit QuotaAtMost) == [Bool.false, Bool.false]

private def refuses (contract : Contract) (original changed : String) : _root_.Bool :=
  let altered := (circuit contract).replace original changed
  altered != circuit contract &&
    verdicts contract altered == [Bool.false, Bool.false]

#guard refuses QuotaAtMost "\"bits\": 32,\n   \"b\": \"%input_count\""
  "\"bits\": 31,\n   \"b\": \"%input_count\""
#guard refuses QuotaAtMost "\"b\": \"%input_count\",\n   \"a\": \"%input_available\""
  "\"b\": \"%input_available\",\n   \"a\": \"%input_count\""
#guard refuses QuotaAtMost "{\"val\": \"%input_count\", \"op\": \"constrain_bits\", \"bits\": 32},\n  "
  ""
#guard refuses QuotaAtMost "  {\"op\": \"assert\", \"cond\": \"%v1\"},\n" ""

#guard refuses WidestOrder "\"bits\": 248,\n   \"b\"" "\"bits\": 247,\n   \"b\""
#guard refuses GuardedDifference "\"b\": \"%input_first\",\n   \"a\": \"%input_second\""
  "\"b\": \"%input_second\",\n   \"a\": \"%input_first\""

private def modelContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def quota (left : Nat) : LedgerState := {cells := [("left", .uint 4294967295 left)]}

private def permits (contract : Contract) (count left : Nat) : _root_.Bool :=
  contract.entrypoints.all fun call =>
    (call.run modelContext [("count", .uint 4294967295 count)] (quota left)).isOk

private def guardRefuses (contract : Contract) (count left : Nat) : _root_.Bool :=
  match contract.entrypoints with
  | [call] =>
    match call.run modelContext [("count", .uint 4294967295 count)] (quota left) with
    | .error message => message == "state transition guard failed"
    | .ok _ => Bool.false
  | _ => Bool.false

#guard [(0, 0), (41, 42), (42, 42)].all fun (count, left) => permits QuotaAtMost count left
#guard [(1, 0), (43, 42), (4294967295, 4294967294)].all fun (count, left) =>
  guardRefuses QuotaAtMost count left
#guard permits QuotaBelow 41 42 && guardRefuses QuotaBelow 42 42 && guardRefuses QuotaBelow 0 0

private def recorded (first second : Nat) : Option LedgerState :=
  (GuardedDifference.entrypoints.head?.bind fun call =>
    (call.run modelContext
      [("first", .uint 4294967295 first), ("second", .uint 4294967295 second)]
      {cells := [("difference", .uint 4294967295 7)]}).toOption).map (·.2)

private def difference (value : Nat) : Option LedgerState :=
  some {cells := [("difference", .uint 4294967295 value)]}

#guard recorded 12 5 == difference 7 && recorded 12 4 == difference 8
#guard recorded 5 5 == difference 7 && recorded 4 5 == difference 7

theorem at_most_exact {call : Entrypoint} {text : String}
    (accepted : ShippedCertificate.check QuotaAtMost.state call (bytes text) = Bool.true) :
    ∃ relation, ScalarCellZkirByteBinding.decodeScalarCallBytes (bytes text) = .ok relation ∧
      ∀ (ctx : EvalContext) (hash : NativeRelation.Hash), NativeRelation.HashAgreement ctx hash →
        ∀ values inputs initial slots nextSlots returned,
          ScalarNormalization.CanonicalInputs call.circuit values inputs →
          GenericStateEncoding.AdmittedState QuotaAtMost.state initial slots →
          (ShippedCertificate.Accepted call relation hash values slots nextSlots returned ↔
            ∃ result next, call.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState QuotaAtMost.state next = some nextSlots ∧
              returned = ShippedCertificate.returnedValues call result) :=
  ShippedCertificate.checked_bytes_accepted_iff accepted

run_cmd
  for root in [``at_most_exact, ``ShippedCertificate.check_sound,
      ``ShippedGuardedCertificate.checked_bytes_accepted_iff,
      ``ScalarNormalization.normalize_exact, ``ScalarWitnessConstruction.complete_ult,
      ``ImpactArithmeticAgreement.ult_agrees] do
    for name in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "{root} rests on {name}"

end LessThanCertificate
