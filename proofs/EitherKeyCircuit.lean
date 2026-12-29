import proofs.EffectCallDecides
import proofs.EitherKeyView

namespace EitherKeyCircuit

open EitherKeyBytes (circuit)
open EitherKeyKernel EitherKeyRules
open EitherKeyView (c d fixed)
open Noctium.Verification.NativeRelation (scalar)

def ledger (s : Switch) : Noctium.LedgerState where
  cells := [("A", s.A.value), ("B", s.B.value), ("stopped", .bool s.stopped)]

theorem ledger_stores (s : Switch) : Stores (ledger s) s := ⟨rfl, rfl, rfl⟩

theorem encoded (s : Switch) : Noctium.EffectCall.encodeState EitherKey.state (ledger s) =
    some [bytesCell s.A, bytesCell s.B, flagCell s.stopped] := by
  have encodes (b : Bytes32) : Noctium.EffectCall.encodeTree (.scalar (.bytes 32))
      (.scalar b.value) = some (bytesCell b) := by
    simp only [Bytes32.value, Noctium.EffectCall.encodeTree, Noctium.EffectCall.encodeValue,
      b.length, true_and, bytesCell]
    rw [ite_eq_left b.small]
    rfl
  change (do
    let a ← Noctium.EffectCall.encodeTree (.scalar (.bytes 32)) (.scalar s.A.value)
    let b ← Noctium.EffectCall.encodeTree (.scalar (.bytes 32)) (.scalar s.B.value)
    some [a, b, flagCell s.stopped]) = _
  rw [encodes, encodes]
  rfl

theorem secret (code : Bytes32) : Noctium.EffectCall.argumentTape .private stop.circuit.inputs
    (arguments code) = secretTape code := by
  have small : ∀ byte ∈ code.bytes, byte ≤ 255 := fun byte inside =>
    Nat.le_of_lt_succ (code.small byte inside)
  have typed : code.value.as (.bytes 32) = some code.bytes := by
    simpa [Bytes32.value, Noctium.Value.as] using And.intro code.length small
  obtain ⟨span, declared⟩ : ∃ span, stop.circuit.inputs = [⟨"code", .bytes 32, .private, span⟩] :=
    ⟨_, rfl⟩
  rw [declared]
  simp [Noctium.EffectCall.argumentTape, arguments, typed,
    OpenZeppelinPort.ConfidentialTokenNative.encode, secretTape]

theorem a (accepts : SourceAccepts stop) : EveryRunHasOpeningCode circuit := by
  rintro H hash s run ⟨rows, w, found, holds, secrets, ran, _, _⟩
  have final := (fixed found holds ran).2.2
  have native := (Noctium.EffectCall.accepted_emitted (hash := hash) (ctx := context H)
    (out := ⟨⟨_, run.secrets⟩, [bytesCell s.A, bytesCell s.B, flagCell true], [], _⟩) checked
    (encoded s)).mpr ⟨rfl, rows, w, found, holds, rfl, secrets, ran.trans (congrArg some final), rfl⟩
  obtain ⟨env, _, _, _, _, _, called, _, _, _, streams, _⟩ :=
    Noctium.EffectCall.to_called checked (encoded s) native
  obtain ⟨code, rfl, opens⟩ := (accepts H s (ledger s) env (ledger_stores s)).mp ⟨_, called⟩
  exact ⟨code, (congrArg (·.privateValues) streams).trans (secret code), opens⟩

theorem b (accepts : SourceAccepts stop) : EveryOpeningCodeRuns circuit := by
  intro H hash s code opens
  obtain ⟨⟨_, _⟩, ran⟩ := (accepts H s (ledger s) (arguments code) (ledger_stores s)).mpr
    ⟨code, rfl, opens⟩
  obtain ⟨out, _, _, passes, native⟩ := Noctium.EffectCall.run_accepted checked rfl
    (fun {_ _ _} failed => by cases failed) hash (encoded s) ran
  obtain ⟨_, rows, w, found, holds, _, secrets, moved, _⟩ :=
    (Noctium.EffectCall.accepted_emitted checked (encoded s)).mp native
  exact ⟨⟨_, _, _, viewOf rows w⟩, ⟨rows, w, found, holds, rfl, moved, rfl, rfl⟩,
    secrets.symm.trans (passes.1.trans (secret code))⟩

theorem circuit_rules (accepts : SourceAccepts stop) : CircuitRules circuit :=
  ⟨a accepts, b accepts, c, d⟩

end EitherKeyCircuit
