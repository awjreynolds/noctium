import tests.CellRefusals.ConstantBytes
import tests.CellRefusals.Contracts
import tests.CellRefusals.GoBytes
import tests.CellGate.State
import tests.CellSwitch.State
import tests.CellGate.EnterBytes
import examples.CellProof.InspectBytes
import proofs.CellCall

open Noctium.EffectCall (Node)

def empty : Noctium.Verification.ArtifactBytes.Bytes := []
def noCells (_ : Bool) : List Node := []

namespace TouchedMapRefused
def go := TouchedMap.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: step 2, on the map 'seen': only cells and asserts are covered. -/
#guard_msgs in
prove_cell_call TouchedMap go against empty on Bool using noCells
  starting start
end TouchedMapRefused

namespace GuardedWriteRefused
def go := GuardedWrite.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: step 2, the write of 'lit': it stands under a `when`. -/
#guard_msgs in
prove_cell_call GuardedWrite go against empty on Bool using noCells
  starting start
end GuardedWriteRefused

namespace PublicArgumentRefused
def go := PublicArgument.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: public circuit input 'n'. -/
#guard_msgs in
prove_cell_call PublicArgument go against empty on Bool using noCells
  starting start
end PublicArgumentRefused

namespace CircuitOutputRefused
def go := CircuitOutput.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: public circuit output 'shown'. -/
#guard_msgs in
prove_cell_call CircuitOutput go against empty on Bool using noCells
  starting start
end CircuitOutputRefused

namespace TwoWritesRefused
def go := TwoWrites.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: step 3, the write of 'lit': a second write to this cell. -/
#guard_msgs in
prove_cell_call TwoWrites go against empty on Bool using noCells
  starting start
end TwoWritesRefused

namespace LateReadRefused
def go := LateRead.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: step 3, the read of 'lit': it comes after a write. -/
#guard_msgs in
prove_cell_call LateRead go against empty on Bool using noCells
  starting start
end LateReadRefused

namespace SixteenRefused
def go := Sixteen.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: the contract has 16 state fields. At most 15 are covered. -/
#guard_msgs in
prove_cell_call Sixteen go against empty on Bool using noCells
  starting start
end SixteenRefused

namespace ConstantBytesRefused
def go := ConstantBytes.entrypoints[0]'(by decide)
/-- error: cell call refused, entry go: step 2, the write of 'word': a constant Bytes32 is not covered. -/
#guard_msgs in
prove_cell_call ConstantBytes go against GoBytes.circuit on Bool using noCells
  starting start
/-- error: Unknown identifier `exactCall` -/
#guard_msgs in
#check exactCall
end ConstantBytesRefused

namespace StartRefused
open CellTrace GateProof
def enter := Gate.entrypoints[0]'(by decide)
def lost (s : State) := nodes ⟨s.lock, 0⟩
def nowhere : State := ⟨⟨List.replicate 32 0, by simp, by simp⟩, 0⟩

/-- error: Which ledger do the cells lost stand for? Add `starting start` at the end, where start proves for every valid state s: encodeState Gate.state (ledger s) = some (lost s). The circuit of enter was not compared. -/
#guard_msgs in
prove_cell_call Gate enter against empty on State using lost

/--
error: start speaks about the cells
  some (nodes s)
and this command about
  some (lost s)
The circuit was not compared.
-/
#guard_msgs in
prove_cell_call Gate enter against EnterBytes.circuit on State using lost starting start

theorem constant (_ : State) :
    Noctium.EffectCall.encodeState Gate.state (ledger nowhere) = some (nodes nowhere) :=
  start nowhere (by decide)
def always (_ : State) := nodes nowhere
theorem constantly (s : State) :
    Noctium.EffectCall.encodeState Gate.state (ledger nowhere) = some (always s) := constant s
/-- error: the ledger in constantly is the same for every state. It must say, for every valid state s: encodeState Gate.state (ledger s) = some (always s) -/
#guard_msgs in
prove_cell_call Gate enter against EnterBytes.circuit on State using always starting constantly

def switch (s : State) : SwitchProof.State := ⟨s.lock, false, s.visits⟩
theorem elsewhere (s : State) (small : s.visits ≤ 255) :
    Noctium.EffectCall.encodeState Switch.state (SwitchProof.ledger (switch s)) =
      some (SwitchProof.nodes (switch s)) := SwitchProof.start (switch s) small
/-- error: elsewhere speaks about the state of another contract. It must say, for every valid state s: encodeState Gate.state (ledger s) = some (nodes s) -/
#guard_msgs in
prove_cell_call Gate enter against EnterBytes.circuit on State using nodes starting elsewhere

theorem other (s : State) : (fields s).In (ledger s) := held s
/-- error: other is no equality. It must say, for every valid state s: encodeState Gate.state (ledger s) = some (nodes s) -/
#guard_msgs in
prove_cell_call Gate enter against EnterBytes.circuit on State using nodes starting other
end StartRefused

namespace GateFaults
def enter := Gate.entrypoints[0]'(by decide)

/--
error: circuit check failed, entry enter against InspectBytes.circuit, at the private input 'code': the circuit never joins its 32 bytes. An entry that does not use a Bytes32 input is not covered.
Run write-circuit-bytes.py with --check. If the bytes match, the proof does not cover this circuit.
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
  let output := "{\"vals\": [\"%v73\"], \"op\": \"output\"}"
  let extra := "{\"op\": \"cond_select\", \"bit\": \"%input_before\", \"a\": \"0x01\", \"b\": \"0x00\", \"output\": \"%extra\"},"
  expect output (extra ++ output)
    "a circuit constraint the proof does not cover: cond_select producing %extra"

end GateFaults
