import Noctium
import proofs.TwoPersonBlindSource
import proofs.CircuitBytes
import proofs.CheckCall

namespace TwoPersonReview
open CellTrace (fits_code)
open TwoPersonBlind
open EitherKeyRules (Bytes32 context)
open Noctium (Constructor)

def zero : Bytes32 := ⟨List.replicate 32 0, by simp, by simp⟩
def one : Bytes32 := ⟨List.replicate 32 1, by simp, by simp⟩

section
open scoped Noctium

noctium_contract RejectZero where
  sealed cell fingerprintA : Bytes32
  sealed cell fingerprintB : Bytes32
  cell approvedA : Bool
  cell approvedB : Bool
  constructor(codeHashA : Bytes32, codeHashB : Bytes32) where
    assert boolAnd(boolNot(eq(codeHashA, codeHashB)),
      boolNot(eq(codeHashB, bytes32("")))), "fingerprints are equal"
    initialize fingerprintA := codeHashA
    initialize fingerprintB := codeHashB
    initialize approvedA := false
    initialize approvedB := false
  end
end
end

def rejectsZero : Constructor := RejectZero.constructor.get rfl

def args := [("codeHashA", one.value), ("codeHashB", zero.value)]

example : ∃ made, setup.run (context id) args TwoCodeRelease.state = .ok made := by
  have fitsA := fits_code (context id) one
  have fitsB := fits_code (context id) zero
  apply Exists.intro
  accept_constructor

theorem rejects_distinct : ¬ TwoPersonRules.FirstState names RejectZero := by
  intro first
  have apart : one ≠ zero := fun same =>
    absurd (congrArg Bytes32.bytes same) (by decide)
  obtain ⟨made, ran, _⟩ := (first rejectsZero rfl id (context id) one zero).2 apart
  have fitsA := fits_code (context id) one
  have fitsB := fits_code (context id) zero
  have checked (state : Noctium.LedgerState) : rejectsZero.runActions (context id)
      args RejectZero.state state = _ :=
    Noctium.Verification.Entry.actions_require
      (good := ((one.bytes == zero.bytes) != true) &&
        ((zero.bytes == List.replicate 32 0) != true)) rfl rfl rfl rfl (by accept_value)
  obtain ⟨_, _, _, _, _, acted⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
  change rejectsZero.runActions (context id) args RejectZero.state _ = .ok made at acted
  have bad : (((one.bytes == zero.bytes) != true) &&
      ((zero.bytes == List.replicate 32 0) != true)) = false := by decide
  rw [checked, bad] at acted
  contradiction

/--
error: accept_entry needs this assert as a fact in the context
fitsA : Noctium.Verification.Entry.Fits (context id) (Noctium.Ty.bytes 32) one.bytes
fitsB : Noctium.Verification.Entry.Fits (context id) (Noctium.Ty.bytes 32) zero.bytes
⊢ ((one.bytes == zero.bytes) != true &&
      (zero.bytes ==
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) !=
        true) =
    true
-/
#guard_msgs (whitespace := lax) in
example : ∃ made, rejectsZero.run (context id) args TwoCodeRelease.state = .ok made := by
  have fitsA := fits_code (context id) one
  have fitsB := fits_code (context id) zero
  apply Exists.intro
  accept_constructor

run_cmd do
  let text := String.fromUTF8! (ByteArray.mk CircuitBytes.circuit.toArray)
  let wrong := (text.replace "{\"vals\": [\"%v98\"], \"op\": \"output\"}"
    "{\"vals\": [\"%v89\"], \"op\": \"output\"}").toUTF8.data.toList
  if Noctium.EffectCall.check TwoCodeRelease.state approve wrong then
    throwError "whole-call check accepted %v89 in place of %v98"
  let reason := Noctium.EffectCall.checkFailure TwoCodeRelease.state approve wrong
  unless reason == some "accounts: return" do
    throwError "wrong return diagnostic: {repr reason}"

end TwoPersonReview
