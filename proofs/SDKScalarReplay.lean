import proofs.SDKScalarRecording

/-! Replay the production recording with no premise about a returned report,
a dynamic input map or a validated tape. The driver checks closed compiler
conditions against the actual program. For all expected bytes and seeds,
the real binder fills every private slot, and the erased evaluator returns
the recorded value with the original tape and no staged state or writes.
This is the successful, unguarded scalar path at fuel 4096 with the fixed
grants and empty initial state from SDKScalarRecording. -/

namespace Noctium.SDKScalarReplay

open Helpers Witness.Semantics SDKScalarRecording

-- Refer directly to the binder internals and existing byte lemmas. The
-- public theorem statements below use the production record/replay APIs.
open Lean in
local macro:max "recording% " n:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarRecording (`Noctium.SDKScalarRecording ++ n.getId))

/-- Only unguarded rows qualify. The unused guard expression and effect
count play no role in the unguarded binder. -/
def callsOK : List WitnessCallBinding → _root_.Bool
  | [⟨0, "read-after-stage", "cache", [⟨0, 1⟩], .scalar (.uint 255), ["$helper3"], _, _, Bool.false⟩,
     ⟨1, "read-cache", "cache", [⟨0, 1⟩, ⟨0, 0⟩], .scalar (.uint 255), ["$helper6"], _, _, Bool.false⟩,
     ⟨2, "fetch-value", "lookup", [⟨0, 1⟩, ⟨0, 0⟩], .scalar (.uint 255), ["$helper9"], _, _, Bool.false⟩,
     ⟨3, "read-cache", "cache", [⟨0, 1⟩, ⟨0, 0⟩], .scalar (.uint 255), ["$helper12"], _, _, Bool.false⟩,
     ⟨4, "fetch-value", "lookup", [⟨0, 1⟩, ⟨0, 0⟩], .scalar (.uint 255), ["$helper15"], _, _, Bool.false⟩] => Bool.true
  | _ => Bool.false

def inputsOK : List Input → _root_.Bool
  | [⟨"expected", .uint 255, .public, _⟩, ⟨"seed", .uint 255, .private, _⟩,
     ⟨"$helper3", .uint 255, .private, _⟩, ⟨"$helper6", .uint 255, .private, _⟩,
     ⟨"$helper9", .uint 255, .private, _⟩, ⟨"$helper12", .uint 255, .private, _⟩,
     ⟨"$helper15", .uint 255, .private, _⟩] => Bool.true
  | _ => Bool.false

private theorem validate (calls : List WitnessCallBinding) (layout : callsOK calls = Bool.true)
    (x seed : Fin 256) : Witness.Semantics.Internal.validateCallTape TypedWitness.scalarProgram ctx calls
      (tape x seed) Bool.true = .ok () := by
  have cache : witnessSignature TypedWitness.scalarProgram "cache" = .ok (recording% cacheSig) := rfl
  have lookup : witnessSignature TypedWitness.scalarProgram "lookup" = .ok (recording% lookupSig) := rfl
  unfold callsOK at layout
  split at layout
  · rw [show tape x seed = [
      event 0 [⟨0, 1⟩] "read-after-stage" cacheRequest 1,
      event 1 [⟨0, 1⟩, ⟨0, 0⟩] "read-cache" cacheRequest 1,
      event 2 [⟨0, 1⟩, ⟨0, 0⟩] "fetch-value" (lookupRequest seed) x,
      event 3 [⟨0, 1⟩, ⟨0, 0⟩] "read-cache" cacheRequest 1,
      event 4 [⟨0, 1⟩, ⟨0, 0⟩] "fetch-value" (lookupRequest seed) x] from rfl]
    simp only [Witness.Semantics.Internal.validateCallTape.eq_def, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Nat.reduceAdd, cache, lookup, Except.mapError, Bind.bind, Except.bind, event, cacheRequest, lookupRequest,
      Witness.Semantics.Internal.sameInvocation.eq_def, Witness.Semantics.Internal.sameRuntimeValues_refl, recording% validateArgs,
      show (recording% lookupSig).result = .scalar (.uint 255) from rfl, recording% matchesByte]
    rfl
  · contradiction

def fresh (x : Fin 256) : List (String × RuntimeValue) :=
  [("$helper3", value 1), ("$helper6", value 1), ("$helper9", value x),
   ("$helper12", value 1), ("$helper15", value x)]

/-- The five actual witness calls bind one value each to distinct leaves. -/
theorem bound (calls : List WitnessCallBinding) (layout : callsOK calls = Bool.true)
    (x seed : Fin 256) : Witness.Semantics.Internal.replayTapeInputs TypedWitness.scalarProgram ctx (inputs x seed) calls
      (tape x seed) Bool.true = .ok (fresh x) := by
  have active : Witness.Semantics.Internal.selectGuardedCalls TypedWitness.scalarProgram ctx (inputs x seed) calls
      (tape x seed) Bool.true = .ok (calls, []) := by
    unfold callsOK at layout
    split at layout
    · rfl
    · contradiction
  have complete : Witness.Semantics.Internal.bindTape TypedWitness.scalarProgram ctx calls (tape x seed) =
      .ok (fresh x) := by
    rw [Witness.Semantics.Internal.bindTape.eq_def, validate calls layout x seed]
    unfold callsOK at layout
    split at layout
    · rfl
    · contradiction
  simp only [Witness.Semantics.Internal.replayTapeInputs.eq_def, active, complete, Bind.bind, Except.bind, ↓reduceIte]
  rfl

theorem complete (a : NativeAdmission) (layout : inputsOK a.host.circuit.inputs = Bool.true)
    (x seed : Fin 256) : Witness.Semantics.Internal.validateCompleteInputMap ctx a (inputs x seed) (fresh x) =
      .ok (inputs x seed ++ fresh x) := by
  rw [Witness.Semantics.Internal.validateCompleteInputMap.eq_def]
  generalize a.host.circuit.inputs = xs at *
  unfold inputsOK at layout
  split at layout
  · simp only [List.forIn_cons, List.forIn_nil,
      show (inputs x seed ++ fresh x).lookup "expected" = some (value x) from rfl,
      show (inputs x seed ++ fresh x).lookup "seed" = some (value seed) from rfl,
      show (inputs x seed ++ fresh x).lookup "$helper3" = some (value 1) from rfl,
      show (inputs x seed ++ fresh x).lookup "$helper6" = some (value 1) from rfl,
      show (inputs x seed ++ fresh x).lookup "$helper9" = some (value x) from rfl,
      show (inputs x seed ++ fresh x).lookup "$helper12" = some (value 1) from rfl,
      show (inputs x seed ++ fresh x).lookup "$helper15" = some (value x) from rfl,
      recording% matchesByte, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  · contradiction

def slots (x seed : Fin 256) : List BoundInput :=
  [⟨"expected", .uint 255, .public, value x⟩, ⟨"seed", .uint 255, .private, value seed⟩,
   ⟨"$helper3", .uint 255, .private, value 1⟩, ⟨"$helper6", .uint 255, .private, value 1⟩,
   ⟨"$helper9", .uint 255, .private, value x⟩, ⟨"$helper12", .uint 255, .private, value 1⟩,
   ⟨"$helper15", .uint 255, .private, value x⟩]

theorem slot_identity (x seed : Fin 256) :
    (slots x seed).map (fun i => (i.name, i.value)) =
      (request x seed).env.map (fun p => (p.1, RuntimeValue.scalar p.2)) ∧
    (slots x seed).map (fun i => (i.name, i.type, i.visibility)) =
      SDKScalarVerification.subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) := by
  with_unfolding_all exact ⟨rfl, rfl⟩

private theorem slot_map (xs : List Input) (ok : inputsOK xs = Bool.true) (x seed : Fin 256) :
    (xs.zip (inputs x seed ++ fresh x)).map (fun (i, (name, v)) =>
      BoundInput.mk name i.ty i.visibility v) = slots x seed := by
  unfold inputsOK at ok
  split at ok
  · rfl
  · contradiction

private theorem identical (x seed : Fin 256) :
    Witness.Semantics.Internal.sameRuntimeBindings (inputs x seed) (inputs x seed) = Bool.true := by
  simp only [Witness.Semantics.Internal.sameRuntimeBindings.eq_def, inputs, List.zip_cons_cons,
    List.all_cons, beq_self_eq_true]
  rfl

set_option maxRecDepth 4096 in
private theorem admitted (a : NativeAdmission)
    (ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a)
    (hc : callsOK a.host.calls = Bool.true) (hi : inputsOK a.host.circuit.inputs = Bool.true)
    (x seed : Fin 256) :
    ∃ report, Witness.Semantics.Internal.runReplay {} 4096 ctx (recordFor x seed) (inputs x seed) = .ok report ∧
      report.completeInputs = slots x seed := by
  simp only [Witness.Semantics.Internal.runReplay, recordFor, ha,
    show (ctx.modulus == Field.modulus) = Bool.true from rfl,
    show ¬ (4096 > ({} : Helpers.Limits).maxExecutionSteps) from by decide,
    recording% schemaOfAdmission a ha, recording% normalize,
    identical, observation, bound _ hc, complete a hi,
    Witness.Semantics.Internal.entrypoint_eraseProgram, Witness.Semantics.Internal.entryEnvironment_eraseProgram, recording% entered,
    recording% environment, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte, slot_map _ hi x seed]
  exact ⟨_, rfl, rfl⟩

/-- Only static compiler checks occur here, before choosing any input bytes. -/
def checked : _root_.Bool :=
  ready && (syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram)).isOk &&
    match admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
    | .error _ => Bool.false
    | .ok a => callsOK a.host.calls && inputsOK a.host.circuit.inputs

def expected (x seed : Fin 256) : ReplayReport :=
  {execution := ⟨.success (value x), 5, tape x seed, [], []⟩, completeInputs := slots x seed
   recorded := observation x seed, sameResult := rfl, sameCursor := rfl, sameTape := rfl}

/-- Construct a report via the real binder, then apply the recording
simulation to identify its entire execution. -/
theorem exact_replay (gates : checked = Bool.true) (x seed : Fin 256) :
    replayInvocation {} 4096 ctx (recordFor x seed) (inputs x seed) = .ok (expected x seed) := by
  simp only [checked, Bool.and_eq_true] at gates
  obtain ⟨⟨ok, erased⟩, layout⟩ := gates
  have preflight : syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) = .ok () := by
    cases h : syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) with
    | error e => simp [h, Except.isOk, Except.toBool] at erased
    | ok u => rfl
  cases ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
  | error e => simp [ha] at layout
  | ok a =>
    simp only [ha, Bool.and_eq_true] at layout
    obtain ⟨raw, run, frame⟩ := admitted a ha layout.1 layout.2 x seed
    obtain ⟨accepted, identify⟩ := replayed ok preflight x seed
    obtain ⟨report, result, _, inputs, recorded⟩ := replayInvocation_of_run accepted run
    have matchReport := identify report result
    rw [frame] at inputs
    obtain ⟨⟨out, cursor, events, journal, staged⟩, values, source, _, _, _⟩ := report
    dsimp only at inputs recorded matchReport
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := matchReport
    subst values source
    exact result

theorem record_then_replay (gates : checked = Bool.true) (p : Provider) (x seed : Fin 256)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    (do
      let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants p
      replayInvocation {} 4096 ctx inv (inputs x seed)) = .ok (expected x seed) := by
  have ok : ready = Bool.true := by
    simp only [checked, Bool.and_eq_true] at gates
    exact gates.1.1
  rw [recorded ok p x seed cached found]
  exact exact_replay gates x seed

/-- The supplied pure provider witnesses every expected byte and seed. -/
theorem realized (gates : checked = Bool.true) (x seed : Fin 256) :
    (do
      let inv ← recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants (oracle x)
      replayInvocation {} 4096 ctx inv (inputs x seed)) = .ok (expected x seed) :=
  record_then_replay gates _ x seed rfl rfl

end Noctium.SDKScalarReplay
