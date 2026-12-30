import proofs.EffectCallDecides
import proofs.EitherKeyView

namespace EitherKeyCircuit

open EitherKeyBytes (circuit)
open EitherKeyKernel EitherKeyRules
open EitherKeyView (c d)
open Noctium.Verification.NativeRelation (scalar)

def ledger (s : Switch) : Noctium.LedgerState where
  cells := [("A", s.A.value), ("B", s.B.value), ("stopped", .bool s.stopped)]

theorem ledger_stores (s : Switch) : Stores (ledger s) s := ⟨rfl, rfl, rfl⟩

theorem state_encoded {state : List Noctium.StateDecl} {x y z : Noctium.SourceSpan}
    (declared : state = [⟨"A", .cell (.bytes 32), true, x⟩, ⟨"B", .cell (.bytes 32), true, y⟩,
      ⟨"stopped", .cell .bool, false, z⟩]) (s : Switch) :
    Noctium.EffectCall.encodeState state (ledger s) =
      some [bytesCell s.A, bytesCell s.B, flagCell s.stopped] := by
  subst declared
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

theorem secret_taped {inputs : List Noctium.Input} {span : Noctium.SourceSpan}
    (declared : inputs = [⟨"code", .bytes 32, .private, span⟩]) (code : Bytes32) :
    Noctium.EffectCall.argumentTape .private inputs (arguments code) = secretTape code := by
  have small : ∀ byte ∈ code.bytes, byte ≤ 255 := fun byte inside =>
    Nat.le_of_lt_succ (code.small byte inside)
  have typed : code.value.as (.bytes 32) = some code.bytes := by
    simpa [Bytes32.value, Noctium.Value.as] using And.intro code.length small
  rw [declared]
  simp [Noctium.EffectCall.argumentTape, arguments, typed,
    OpenZeppelinPort.ConfidentialTokenNative.encode, secretTape]

structure Joined (state : List Noctium.StateDecl) (call : Noctium.Entrypoint)
    (circuit : Noctium.Verification.ArtifactBytes.Bytes) : Prop where
  checked : Noctium.EffectCall.check state call circuit = true
  encoded : ∀ s, Noctium.EffectCall.encodeState state (ledger s) =
    some [bytesCell s.A, bytesCell s.B, flagCell s.stopped]
  secret : ∀ code, Noctium.EffectCall.argumentTape .private call.circuit.inputs (arguments code) =
    secretTape code
  accepts : SourceAccepts call

variable {state : List Noctium.StateDecl} {call : Noctium.Entrypoint}
  {bytes : Noctium.Verification.ArtifactBytes.Bytes}

theorem Joined.run_has_code (joined : Joined state call bytes) (stops : EveryRunOnlyStops bytes) :
    EveryRunHasOpeningCode bytes := by
  intro H hash s run runs
  have final := (stops H hash s run runs).1
  obtain ⟨rows, w, found, holds, secrets, ran, _, _⟩ := runs
  have native := (Noctium.EffectCall.accepted_emitted (hash := hash) (ctx := context H)
    (out := ⟨⟨_, run.secrets⟩, [bytesCell s.A, bytesCell s.B, flagCell true], [], _⟩)
    joined.checked (joined.encoded s)).mpr
      ⟨rfl, rows, w, found, holds, rfl, secrets, ran.trans (congrArg some final), rfl⟩
  obtain ⟨env, _, _, _, _, _, called, _, _, _, streams, _⟩ :=
    Noctium.EffectCall.to_called joined.checked (joined.encoded s) native
  obtain ⟨code, rfl, opens⟩ :=
    (joined.accepts H (context H) s (ledger s) env (ledger_stores s)).mp ⟨_, called⟩
  exact ⟨code, (congrArg (·.privateValues) streams).trans (joined.secret code), opens⟩

theorem Joined.code_has_run (joined : Joined state call bytes) : EveryOpeningCodeRuns bytes := by
  intro H hash s code opens
  obtain ⟨⟨_, _⟩, ran⟩ :=
    (joined.accepts H (context H) s (ledger s) (arguments code) (ledger_stores s)).mpr ⟨code, rfl, opens⟩
  obtain ⟨out, _, _, passes, native⟩ := Noctium.EffectCall.run_accepted joined.checked rfl
    (fun {_ _ _} failed => by cases failed) hash (joined.encoded s) ran
  obtain ⟨_, rows, w, found, holds, _, secrets, moved, _⟩ :=
    (Noctium.EffectCall.accepted_emitted joined.checked (joined.encoded s)).mp native
  exact ⟨⟨_, _, _, viewOf rows w⟩, ⟨rows, w, found, holds, rfl, moved, rfl, rfl⟩,
    secrets.symm.trans (passes.1.trans (joined.secret code))⟩

theorem accepts_the_same {contract : Noctium.Contract}
    (single : contract.entrypoints = [call])
    (checked : Noctium.EffectCall.check contract.state call bytes = true) :
    Same contract bytes := by
  rw [Same, single]
  exact List.forall_mem_singleton.mpr fun _ hash _ _ _ encoded =>
    Noctium.EffectCall.iff_source checked rfl (fun {_ _ _} failed => by cases failed) hash encoded

theorem Joined.circuit_rules (joined : Joined state call bytes)
    (stops : EveryRunOnlyStops bytes) (fixed : ViewDependsOnStateForEachHash bytes) :
    CircuitRules bytes :=
  ⟨joined.run_has_code stops, joined.code_has_run, stops, fixed⟩

macro "join_stop_rules " contract:ident " against " bytes:ident " from " kernel:ident
    " , " view:ident " using " accepts:term : tactic => do
  let entry := Lean.mkIdent (kernel.getId ++ `stop)
  let check := Lean.mkIdent (kernel.getId ++ `checked)
  let stops := Lean.mkIdent (view.getId ++ `c)
  let fixed := Lean.mkIdent (view.getId ++ `d)
  `(tactic| (
    first
    | guard_target =ₛ CircuitRules $bytes
    | fail "join_stop_rules expects the circuit bytes named in the goal"
    exact Joined.circuit_rules
      (state := ($contract).state) (call := $entry) (bytes := $bytes)
      ⟨$check, state_encoded rfl, secret_taped rfl, $accepts⟩ $stops $fixed))

theorem circuit_rules (accepts : SourceAccepts stop) : CircuitRules circuit := by
  join_stop_rules EitherKey against EitherKeyBytes.circuit from EitherKeyKernel,
    EitherKeyView using accepts

end EitherKeyCircuit
