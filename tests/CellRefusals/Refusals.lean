import tests.CellRefusals.ConstantBytes
import tests.CellRefusals.Contracts
import tests.CellRefusals.GoBytes
import tests.CellGate.Contract
import tests.CellGate.EnterBytes
import examples.CellProof.InspectBytes
import proofs.CellCall

open Noctium.EffectCall (Node)

def empty : Noctium.Verification.ArtifactBytes.Bytes := []
def nodes (_ : Bool) : List Node := []

namespace TouchedMapRefused
def go := TouchedMap.entrypoints[0]'(by decide)
/-- error: cell call refused: step 2, on the map 'seen': only cells and asserts are covered. -/
#guard_msgs in
prove_cell_call TouchedMap go against empty on Bool using nodes
end TouchedMapRefused

namespace GuardedWriteRefused
def go := GuardedWrite.entrypoints[0]'(by decide)
/-- error: cell call refused: step 2, the write of 'lit': it stands under a `when`. -/
#guard_msgs in
prove_cell_call GuardedWrite go against empty on Bool using nodes
end GuardedWriteRefused

namespace PublicArgumentRefused
def go := PublicArgument.entrypoints[0]'(by decide)
/-- error: cell call refused: public circuit input 'n'. -/
#guard_msgs in
prove_cell_call PublicArgument go against empty on Bool using nodes
end PublicArgumentRefused

namespace CircuitOutputRefused
def go := CircuitOutput.entrypoints[0]'(by decide)
/-- error: cell call refused: public circuit output 'shown'. -/
#guard_msgs in
prove_cell_call CircuitOutput go against empty on Bool using nodes
end CircuitOutputRefused

namespace TwoWritesRefused
def go := TwoWrites.entrypoints[0]'(by decide)
/-- error: cell call refused: step 3, the write of 'lit': a second write to this cell. -/
#guard_msgs in
prove_cell_call TwoWrites go against empty on Bool using nodes
end TwoWritesRefused

namespace LateReadRefused
def go := LateRead.entrypoints[0]'(by decide)
/-- error: cell call refused: step 3, the read of 'lit': it comes after a write. -/
#guard_msgs in
prove_cell_call LateRead go against empty on Bool using nodes
end LateReadRefused

namespace SixteenRefused
def go := Sixteen.entrypoints[0]'(by decide)
/-- error: cell call refused: the contract has 16 state fields. At most 15 are covered. -/
#guard_msgs in
prove_cell_call Sixteen go against empty on Bool using nodes
end SixteenRefused

namespace ConstantBytesRefused
def go := ConstantBytes.entrypoints[0]'(by decide)
/-- error: cell call refused: step 2, the write of 'word': a constant Bytes32 is not covered. -/
#guard_msgs in
prove_cell_call ConstantBytes go against GoBytes.circuit on Bool using nodes
/-- error: Unknown identifier `exactCall` -/
#guard_msgs in
#check exactCall
end ConstantBytesRefused

namespace GateFaults
def enter := Gate.entrypoints[0]'(by decide)

/--
error: circuit check failed at the private input 'code': the circuit never joins its 32 bytes. An entry that does not use a Bytes32 input is not covered.
If you changed the contract, compile it again and write its bytes again.
-/
#guard_msgs in
check_call other for Gate enter against InspectBytes.circuit

def changed (old new : String) : Noctium.Verification.ArtifactBytes.Bytes :=
  let text := String.fromUTF8! (ByteArray.mk EnterBytes.circuit.toArray)
  (text.replace old new).toUTF8.data.toList

def expect (old new reason : String) : Lean.Elab.Command.CommandElabM Unit := do
  let bytes := changed old new
  if bytes == EnterBytes.circuit then throwError "the fault changed nothing: {old}"
  let found := Noctium.EffectCall.checkFailure Gate.state enter bytes
  unless found == some reason do throwError "{old} gave {repr found}"

run_cmd
  let undecoded := Noctium.EffectCall.checkFailure Gate.state enter []
  unless undecoded == some "circuitRows: decoding failed" do
    throwError "no bytes gave {repr undecoded}"
  let assertion := "step 3, an assert or the range check of a value: the circuit has no rows for it"
  expect "\"0xe803\"" "\"0xe903\"" assertion
  expect "{\"op\": \"assert\", \"cond\": \"%v72\"}," "" assertion
  let range := "step 4, an assert or the range check of a value: the circuit has no rows for it"
  expect "\"b\": \"0x01\", \"a\": \"%input_before\"" "\"b\": \"0x02\", \"a\": \"%input_before\""
    range
  expect "{\"vals\": [\"%v73\"], \"op\": \"output\"}"
    "{\"vals\": [\"%input_before\"], \"op\": \"output\"}"
    "accounts: return"

end GateFaults
