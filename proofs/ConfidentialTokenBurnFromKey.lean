import proofs.ConfidentialTokenBurnFromSupply
import proofs.ConfidentialTokenMintInputs
import proofs.ConfidentialTokenMintRun
import Noctium.Verification.SourceEffects

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame

private abbrev KeyFrame := EvalEnv × LedgerState
private abbrev KeyStep := (Effect × Nat) → KeyFrame → Except String (ForInStep KeyFrame)

private def pathFor (name : String) (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref name))]

private def keyChecks : List Effect := [
  .readCell "initialized" "isInitialized" .bool,
  .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "ownerRegistered" (pathFor "fromAddress" 964 27),
  .require (.eq (.ref "ownerRegistered") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "spenderRegistered" (pathFor "spenderId" 966 27),
  .require (.eq (.ref "spenderRegistered") (.bool _root_.Bool.true)),
  .readCompositePath "encryptionKeys" "storedSpenderKey" (pathFor "spenderId" 968 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("storedSpenderKey_x", .native), ("storedSpenderKey_y", .native)],
  .require (.eq (ty := .native) (.ref "storedSpenderKey_x") (.ref "result.spenderKeyX")),
  .require (.eq (ty := .native) (.ref "storedSpenderKey_y") (.ref "result.spenderKeyY"))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem key_checks_shape : burnFromEntry.effects.take 9 = keyChecks := by
  unfold keyChecks pathFor burnFromEntry
  with_unfolding_all rfl

def readCheck : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .require .. => _root_.Bool.true
  | _ => _root_.Bool.false

def unguardedChecks (count : Nat) : _root_.Bool :=
  (burnFromEntry.effects.zipIdx.take count).all (fun item =>
    (burnFromEntry.effectGuards[item.2]?.getD none).isNone && readCheck item.1)

/-- These four read and assertion forms have no write target. The guarded
evaluator takes the ordinary effect path when the corresponding guard is absent. -/
private theorem key_action (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) (kind : readCheck effect = _root_.Bool.true) :
    (mint_semantics_helper% runGuardedEffectStep) ctx env state effect none =
      runEffectWithEnv ctx effect env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  cases effect <;> simp only [readCheck, _root_.Bool.false_eq_true] at kind
  all_goals
    simp [Effect.writeTarget, runEffectWithEnv, Bind.bind, Except.bind]
    rfl

private theorem first_checks (ctx : EvalContext) (items rest : List (Effect × Nat))
    (step : KeyStep) (start finish : KeyFrame)
    (success : forIn (items ++ rest) start step = .ok finish)
    (same : ∀ item ∈ items, ∀ frame, step item frame =
      ForInStep.yield <$> runEffectWithEnv (mintEffectContext ctx) item.1 frame.1 frame.2) :
    ∃ after, runEffectsWithEnv (mintEffectContext ctx) (items.map Prod.fst)
      start.1 start.2 = .ok after := by
  induction items generalizing start with
  | nil => exact ⟨_, rfl⟩
  | cons head tail ih =>
    rw [List.cons_append, List.forIn_cons, same head List.mem_cons_self] at success
    rw [List.map_cons,
      Verification.SourceEffects.runEffectsWithEnv_cons_unpaged (mintEffectContext ctx) rfl rfl]
    cases action : runEffectWithEnv (mintEffectContext ctx) head.1 start.1 start.2 with
    | error => rw [action] at success; contradiction
    | ok middle =>
      rw [action] at success
      exact ih middle success (fun item inside => same item (List.mem_cons_of_mem head inside))

/-- Extract an unguarded prefix of reads and assertions from the guarded
entry. Later conditional epoch writes cannot affect these checks. -/
theorem entry_checks_from_run (ep : Entrypoint) (count : Nat)
    (legacy : ep.pagedBindings = []) (v2 : ep.pagedBindingsV2 = [])
    (aligned : (ep.effectGuards.isEmpty ||
      ep.effectGuards.length == ep.effects.length) = _root_.Bool.true)
    (guarded : ep.effectGuards.all Option.isNone = _root_.Bool.false)
    (unguarded : (ep.effects.zipIdx.take count).all (fun item =>
      (ep.effectGuards[item.2]?.getD none).isNone && readCheck item.1) = _root_.Bool.true)
    (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : ep.run ctx env state = .ok (outputs, next)) :
    ∃ values returned after,
      ep.circuit.run ctx env = .ok values ∧ outputs = values ++ returned ∧
      runEffectsWithEnv (mintEffectContext ctx) (ep.effects.take count)
        (values ++ env) (ConfidentialTokenBurn.initial state) = .ok after := by
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint ep with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at run
    simp only [Bind.bind, Except.bind] at run
    obtain ⟨values, circuit, remaining⟩ := bind_ok run
    obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
    obtain ⟨results, _, doneRun⟩ := bind_ok returned
    cases doneRun
    rw [legacy, v2] at effects
    change runEffectsWithGuardsAndEnv (mintEffectContext ctx) ep.effects
      ep.effectGuards (values ++ env) (ConfidentialTokenBurn.initial state) = _ at effects
    rw [runEffectsWithGuardsAndEnv, aligned, guarded] at effects
    simp only [ite_true] at effects
    mint_peel_success effects
    change ((forIn (m := Except String) ep.effects.zipIdx
      (values ++ env, ConfidentialTokenBurn.initial state) (_ : KeyStep)) >>= fun
        (frame : KeyFrame) => (pure (frame.1, frame.2) : Except String KeyFrame)) = _
      at effects
    have project : (fun frame : KeyFrame =>
        (pure (frame.1, frame.2) : Except String KeyFrame)) =
        (pure : KeyFrame → Except String KeyFrame) := by
      funext frame
      cases frame
      rfl
    rw [project, bind_pure, ← List.take_append_drop count ep.effects.zipIdx]
      at effects
    obtain ⟨after, prefixRun⟩ := first_checks ctx (ep.effects.zipIdx.take count)
      (ep.effects.zipIdx.drop count) _
      (values ++ env, ConfidentialTokenBurn.initial state) _ effects (by
        rintro ⟨effect, index⟩ belongs frame
        have checked := List.all_eq_true.mp unguarded
          (effect, index) belongs
        have ⟨noGuard, kind⟩ :
            (ep.effectGuards[index]?.getD none).isNone =
              _root_.Bool.true ∧ readCheck effect = _root_.Bool.true := by
          simpa using checked
        dsimp only [Prod.fst, Prod.snd] at noGuard kind ⊢
        simp only [Option.isNone_iff_eq_none] at noGuard
        rw [noGuard, key_action _ _ _ _ kind]
        cases runEffectWithEnv (mintEffectContext ctx) effect frame.1 frame.2 with
        | error => rfl
        | ok result => cases result; rfl)
    simp only [List.map_take, List.zipIdx_map_fst] at prefixRun
    exact ⟨values, results, after, circuit, rfl, prefixRun⟩

theorem read_checks_from_run (count : Nat) (unguarded : unguardedChecks count = _root_.Bool.true)
    (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values returned after,
      burnFromEntry.circuit.run ctx env = .ok values ∧ outputs = values ++ returned ∧
      runEffectsWithEnv (mintEffectContext ctx) (burnFromEntry.effects.take count)
        (values ++ env) (ConfidentialTokenBurn.initial state) = .ok after := by
  obtain ⟨_, legacy, v2, aligned, guarded, _⟩ := burnFrom_operations
  exact entry_checks_from_run _ count legacy v2 aligned guarded unguarded ctx env outputs state next run

private theorem key_checks_from_run (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values returned after,
      burnFromEntry.circuit.run ctx env = .ok values ∧ outputs = values ++ returned ∧
      runEffectsWithEnv (mintEffectContext ctx) keyChecks
        (values ++ env) (ConfidentialTokenBurn.initial state) = .ok after := by
  rw [← key_checks_shape]
  exact read_checks_from_run 9 (by with_unfolding_all rfl) ctx env outputs state next run

private def readNames := ["storedSpenderKey_x", "storedSpenderKey_y"]

/-- Circuit validation and output evaluation exclude earlier bindings which
would shadow a record field appended by the ledger read. -/
theorem circuit_read_fresh {c : Circuit} {ctx : EvalContext} {env values : EvalEnv}
    (circuit : c.run ctx env = .ok values)
    (readNames : List String)
    (unused : (c.inputs.map Input.name ++
      c.outputs.map Output.name).all
        (fun n => !(readNames.contains n)) = _root_.Bool.true)
    (name : String) (isRead : name ∈ readNames) :
    (values ++ env).lookup name = none := by
  have inputNames := (input_schema ctx _ env values circuit).2
  have outputNames := output_names ctx env values _ (outputs_ok circuit)
  refine List.lookup_eq_none_iff.mpr ?_
  intro binding mem
  apply bne_iff_ne.mpr
  intro same
  have declared : binding.1 ∈ c.inputs.map Input.name ++
      c.outputs.map Output.name := by
    rcases List.mem_append.mp mem with out | inp
    · rw [← outputNames]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨binding, out, rfl⟩)
    · obtain ⟨arg, aMem, equal⟩ := inputNames _ inp
      exact List.mem_append_left _ (List.mem_map.mpr ⟨arg, aMem, equal⟩)
  have bad := List.all_eq_true.mp unused _ declared
  simp [← same, isRead] at bad

theorem read_fresh {ctx : EvalContext} {env values : EvalEnv}
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (readNames : List String)
    (unused : (burnFromEntry.circuit.inputs.map Input.name ++
      burnFromEntry.circuit.outputs.map Output.name).all
        (fun n => !(readNames.contains n)) = _root_.Bool.true)
    (name : String) (isRead : name ∈ readNames) :
    (values ++ env).lookup name = none := by
  exact circuit_read_fresh circuit readNames unused name isRead

private theorem before_key {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {after : KeyFrame} (success : runEffectsWithEnv ctx keyChecks env state = .ok after) :
    ∃ init owner spender, runEffectsWithEnv ctx (keyChecks.drop 6)
      (("spenderRegistered", .bool spender) :: ("ownerRegistered", .bool owner) ::
       ("isInitialized", .bool init) :: env) state = .ok after := by
  unfold keyChecks at success
  obtain ⟨_, _, readInit, rest⟩ := next_input (by simp [Effect.writeTarget]) success
  obtain ⟨_, rest⟩ := require_input rest
  obtain ⟨_, _, readOwner, rest⟩ := next_input (by simp [Effect.writeTarget]) rest
  obtain ⟨_, rest⟩ := require_input rest
  obtain ⟨_, _, readSpender, rest⟩ := next_input (by simp [Effect.writeTarget]) rest
  obtain ⟨_, rest⟩ := require_input rest
  simp only [runEffectWithEnv, bind_pure_comp] at readInit readOwner readSpender
  repeat' first | contradiction | mint_peel_success readInit | split at readInit
  repeat' first | contradiction | mint_peel_success readOwner | split at readOwner
  repeat' first | contradiction | mint_peel_success readSpender | split at readSpender
  exact ⟨_, _, _, by simpa only [keyChecks, List.drop, Value.pack] using rest⟩

private theorem spender_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line column : Nat} {account : List Nat} {path : List Value}
    (input : env.lookup "spenderId" = some (.bytes 32 account))
    (success : (mint_semantics_helper% evaluatePath) ctx env (pathFor "spenderId" line column) =
      .ok path) :
    path = [.bytes 32 account] := by
  change ([_] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, complete⟩ := bind_ok success
  simp only [Expr.eval, input, Value.as] at step
  change Except.ok [head] = Except.ok path at complete
  cases complete
  split at step <;> try contradiction
  rename_i value h
  split at h <;> try contradiction
  cases h
  repeat' first | contradiction | split at step | simp only [pure_bind] at step
  cases step
  rfl

private theorem read_record {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {name dest : String} {line column : Nat} {recordType : Types.CompositeType}
    {destinations : List (String × Ty)} {account : List Nat}
    (input : env.lookup "spenderId" = some (.bytes 32 account))
    (success : runEffectWithEnv ctx (.readCompositePath name dest
      (pathFor "spenderId" line column) recordType destinations) env state = .ok (e, s)) :
    ∃ entries fields added, state.trees.lookup name = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite recordType fields) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx destinations fields
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'" = .ok added ∧
      e = env ++ added ∧ s = state := by
  simp only [runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_ok success
  rw [spender_path_eval input hp] at success
  clear hp
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i entries
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 account] =
      entries.lookup (.bytes 32 account) := by
    change (entries.lookup (.bytes 32 account)).bind some = _
    simp
  rw [lookup] at success
  split at success <;> try contradiction
  rename_i found fields selected
  split at success <;> try contradiction
  rename_i matchesType
  have h := eq_of_beq matchesType
  subst found
  mint_peel_success success
  cases success
  exact ⟨entries, fields, _, rootLookup, selected, by assumption, rfl, rfl⟩

/-- The two equality checks bind both native coordinates to the spender's
registered record in the entering ledger. -/
theorem burnFrom_checked_key (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState) (spender : List Nat) (key : Nat × Nat)
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (keyX : values.lookup "result.spenderKeyX" = some (.native key.1))
    (keyY : values.lookup "result.spenderKeyY" = some (.native key.2))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native key.1, .native key.2]) := by
  obtain ⟨_, _, after, other, _, checks⟩ := key_checks_from_run ctx env outputs state next run
  cases Except.ok.inj (circuit.symm.trans other)
  let combined := values ++ env
  have accountRead : combined.lookup "spenderId" = some (.bytes 32 spender) :=
    (input_unshadowed ctx _ _ _ "spenderId" circuit (by simp [spenderInput])).trans spenderInput
  have x : combined.lookup "result.spenderKeyX" = some (Value.native key.1) := by
    simp [combined, List.lookup_append, keyX]
  have y : combined.lookup "result.spenderKeyY" = some (Value.native key.2) := by
    simp [combined, List.lookup_append, keyY]
  have fresh : ∀ name ∈ readNames, combined.lookup name = none :=
    read_fresh circuit readNames (by with_unfolding_all rfl)
  have freshX := fresh "storedSpenderKey_x" (by decide)
  have freshY := fresh "storedSpenderKey_y" (by decide)
  change runEffectsWithEnv _ keyChecks combined _ = _ at checks
  obtain ⟨init, ownerReg, spenderReg, tail⟩ := before_key checks
  simp only [keyChecks, List.drop] at tail
  obtain ⟨_, _, keyRead, tail⟩ := next_input (by simp [Effect.writeTarget]) tail
  obtain ⟨keyEntries, fields, added, keyRoot, selectedKey, bindings, rfl, rfl⟩ :=
    read_record (account := spender) (by simp [List.lookup, accountRead]) keyRead
  obtain ⟨coords, count, rfl, rfl⟩ :=
    native_fields (names := ["storedSpenderKey_x", "storedSpenderKey_y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | tail'⟩⟩ <;> try contradiction
  obtain ⟨guardX, tail⟩ := require_input tail
  obtain ⟨guardY, _⟩ := require_input tail
  have ax : a = key.1 := matched_field guardX
    (by simp [List.lookup_append, List.lookup, freshX])
    (by simp [List.lookup_append, List.lookup, x])
  have by' : b = key.2 := matched_field guardY
    (by simp [List.lookup_append, List.lookup, freshY])
    (by simp [List.lookup_append, List.lookup, y])
  subst a b
  exact ⟨keyEntries, keyRoot, selectedKey⟩

private theorem output_coords {ctx : EvalContext} {env values : EvalEnv}
    (circuit : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ key : Nat × Nat, values.lookup "result.spenderKeyX" = some (.native key.1) ∧
      values.lookup "result.spenderKeyY" = some (.native key.2) := by
  have success := outputs_ok circuit
  have declared : ∃ (x y : Expr .native) (sx sy : SourceSpan) (tail : List Output),
      burnFromEntry.circuit.outputs =
        ⟨"result.spenderKeyX", .native, x, sx⟩ :: ⟨"result.spenderKeyY", .native, y, sy⟩ :: tail := by
    unfold burnFromEntry
    with_unfolding_all exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨x, y, sx, sy, tail, shape⟩ := declared
  rw [shape] at success
  unfold evalOutputs at success
  rw [List.mapM_cons] at success
  obtain ⟨_, head, rest⟩ := bind_ok success
  obtain ⟨a, _, bound⟩ := bind_ok head
  obtain ⟨_, evaluated, doneEval⟩ := bind_ok rest
  cases bound
  cases doneEval
  rw [List.mapM_cons] at evaluated
  obtain ⟨_, head, rest⟩ := bind_ok evaluated
  obtain ⟨b, _, bound⟩ := bind_ok head
  obtain ⟨_, _, doneEval⟩ := bind_ok rest
  cases bound
  cases doneEval
  exact ⟨(a, b), rfl, rfl⟩

/-- Only the spender input and successful execution are required. The concrete
circuit supplies both coordinates and the guarded entry checks their record. -/
theorem burnFrom_registered_spender_key (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (spender : List Nat)
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ key : Nat × Nat, outputs.lookup "result.spenderKeyX" = some (.native key.1) ∧
      outputs.lookup "result.spenderKeyY" = some (.native key.2) ∧
      ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
        entries.lookup (.bytes 32 spender) = some (.composite
          (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
          [.native key.1, .native key.2]) := by
  obtain ⟨values, returned, _, circuit, equal, _⟩ := key_checks_from_run ctx env outputs state next run
  obtain ⟨key, kx, ky⟩ := output_coords circuit
  exact ⟨key, by simp [equal, List.lookup_append, kx], by simp [equal, List.lookup_append, ky],
    burnFrom_checked_key ctx env outputs values state next spender key spenderInput circuit kx ky run⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
