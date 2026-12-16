import proofs.ConfidentialTokenTransferConservation
import Noctium.Verification.SourceEffects

namespace OpenZeppelinPort.ConfidentialTokenTransferGuards

open Noctium
open ConfidentialTokenTransferConservation
open ConfidentialTokenMintSupply (mintEffectContext)

private abbrev Frame := EvalEnv × LedgerState
private abbrev Step := (Effect × Nat) → Frame → Except String (ForInStep Frame)

private def keyPrefix := transferEntry.effects.zipIdx.take 13

private def accountPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose
    ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "accountId"))]

private def recipientPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose
    ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "recipient"))]

private def keyChecks : List Effect := [
  .readCell "initialized" "isInitialized" .bool,
  .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "senderRegistered" (accountPath 640 27),
  .require (.eq (.ref "senderRegistered") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "recipientRegistered" (recipientPath 642 27),
  .require (.eq (.ref "recipientRegistered") (.bool _root_.Bool.true)),
  .require (.eq
    (.select
      (.eq (.bytesField (.ref "accountId" : Expr (.bytes 32)) 0)
        (.bytesField (.ref "recipient" : Expr (.bytes 32)) 0))
      (.eq (.bytesField (.ref "accountId" : Expr (.bytes 32)) 1)
        (.bytesField (.ref "recipient" : Expr (.bytes 32)) 1))
      (.bool _root_.Bool.false))
    (.bool _root_.Bool.false)),
  .readCompositePath "encryptionKeys" "senderKey" (accountPath 645 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("senderKey_x", .native), ("senderKey_y", .native)],
  .require (.eq (ty := .native) (.ref "senderKey_x") (.ref "result.ownerKeyX")),
  .require (.eq (ty := .native) (.ref "senderKey_y") (.ref "result.ownerKeyY")),
  .readCompositePath "encryptionKeys" "recipientKey" (recipientPath 648 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("recipientKey_x", .native), ("recipientKey_y", .native)],
  .require (.eq (.ref "recipientKey_x") (.jubjubCoordinate (.ref "recipientPk") 0)),
  .require (.eq (.ref "recipientKey_y") (.jubjubCoordinate (.ref "recipientPk") 1))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem key_checks_shape : keyPrefix.map Prod.fst = keyChecks := by
  simp only [keyPrefix, List.map_take, List.zipIdx_map_fst]
  unfold keyChecks accountPath recipientPath transferEntry
  with_unfolding_all rfl

private def keyEffect : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .require .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem key_prefix_unguarded :
    keyPrefix.all (fun item =>
      (transferEntry.effectGuards[item.2]?.getD none).isNone &&
      keyEffect item.1) = _root_.Bool.true := by
  unfold keyPrefix keyEffect transferEntry
  with_unfolding_all rfl

/-- These four read and assertion forms have no write target. The guarded
evaluator takes the ordinary effect path when the corresponding guard is absent. -/
private theorem key_action (ctx : EvalContext) (effect : Effect) (env : EvalEnv)
    (state : LedgerState) (kind : keyEffect effect = _root_.Bool.true) :
    (mint_semantics_helper% runGuardedEffectStep) ctx env state effect none =
      runEffectWithEnv ctx effect env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  mint_unfold_semantics protectPagedEffect
  cases effect <;> simp only [keyEffect, _root_.Bool.false_eq_true] at kind
  all_goals
    simp [Effect.writeTarget, runEffectWithEnv, Bind.bind, Except.bind]
    rfl

private theorem first_checks (ctx : EvalContext) (items rest : List (Effect × Nat))
    (step : Step) (start finish : Frame)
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

/-- A successful production transfer executes the registration, sender-key
    and recipient-key checks as ordinary source effects. -/
theorem successful_key_prefix (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs after,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      runEffectsWithEnv (mintEffectContext ctx) (keyPrefix.map Prod.fst)
        (circuitOutputs ++ env) (transferInitial state) = .ok after := by
  obtain ⟨circuitOutputs, finalEnv, _, circuitRun, effectsRun, _, _⟩ :=
    transfer_run_steps ctx env outputs state next run
  have aligned :
      (transferEntry.effectGuards.isEmpty ||
        transferEntry.effectGuards.length == transferEntry.effects.length) =
      _root_.Bool.true := by
    unfold transferEntry
    with_unfolding_all rfl
  have guarded : transferEntry.effectGuards.all Option.isNone = _root_.Bool.false := by
    unfold transferEntry
    with_unfolding_all rfl
  rw [runEffectsWithGuardsAndEnv, aligned, guarded] at effectsRun
  simp only [ite_true] at effectsRun
  mint_peel_success effectsRun
  change ((forIn (m := Except String) transferEntry.effects.zipIdx
    (circuitOutputs ++ env, transferInitial state) (_ : Step)) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _
    at effectsRun
  have project : (fun frame : Frame =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure, ← List.take_append_drop 13 transferEntry.effects.zipIdx]
    at effectsRun
  obtain ⟨after, prefixRun⟩ := first_checks ctx keyPrefix
    (transferEntry.effects.zipIdx.drop 13) _
    (circuitOutputs ++ env, transferInitial state) _ effectsRun (by
      rintro ⟨effect, index⟩ belongs frame
      have checked := List.all_eq_true.mp key_prefix_unguarded
        (effect, index) belongs
      have ⟨noGuard, kind⟩ :
          (transferEntry.effectGuards[index]?.getD none).isNone =
            _root_.Bool.true ∧ keyEffect effect = _root_.Bool.true := by
        simpa using checked
      dsimp only [Prod.fst, Prod.snd] at noGuard kind ⊢
      simp only [Option.isNone_iff_eq_none] at noGuard
      rw [noGuard, key_action _ _ _ _ kind]
      cases runEffectWithEnv (mintEffectContext ctx) effect frame.1 frame.2 with
      | error => rfl
      | ok result => cases result; rfl)
  exact ⟨circuitOutputs, after, circuitRun, prefixRun⟩

theorem successful_key_checks (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs after,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      runEffectsWithEnv (mintEffectContext ctx) keyChecks
        (circuitOutputs ++ env) (transferInitial state) = .ok after := by
  obtain ⟨circuitOutputs, after, circuitRun, checksRun⟩ :=
    successful_key_prefix ctx env outputs state next run
  exact ⟨circuitOutputs, after, circuitRun, key_checks_shape ▸ checksRun⟩

private theorem bind_ok {α β : Type} {first : Except String α}
    {rest : α → Except String β} {final : β}
    (success : (first >>= rest) = .ok final) :
    ∃ value, first = .ok value ∧ rest value = .ok final := by
  cases first <;> simp_all [Bind.bind, Except.bind]

private theorem next_check {ctx : EvalContext} {env : EvalEnv}
    {state : LedgerState} {head : Effect} {tail : List Effect} {after : Frame}
    (success : runEffectsWithEnv (mintEffectContext ctx) (head :: tail) env state = .ok after) :
    ∃ env' state', runEffectWithEnv (mintEffectContext ctx) head env state = .ok (env', state') ∧
      runEffectsWithEnv (mintEffectContext ctx) tail env' state' = .ok after := by
  rw [Verification.SourceEffects.runEffectsWithEnv_cons_unpaged (mintEffectContext ctx)
    rfl rfl] at success
  obtain ⟨⟨e, s⟩, he, hs⟩ := bind_ok success
  exact ⟨e, s, he, hs⟩

private theorem required_check {ctx : EvalContext} {env : EvalEnv}
    {state : LedgerState} {guard : Expr .bool} {tail : List Effect}
    {after : Frame}
    (success : runEffectsWithEnv (mintEffectContext ctx) (.require guard :: tail)
      env state = .ok after) :
    guard.eval (mintEffectContext ctx) env = .ok _root_.Bool.true ∧
      runEffectsWithEnv (mintEffectContext ctx) tail env state = .ok after := by
  obtain ⟨e, s, he, hs⟩ := next_check success
  cases evaluated : guard.eval (mintEffectContext ctx) env with
  | error => simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind] at he
  | ok b =>
    cases b <;> simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at he
    cases he.1
    cases he.2
    exact ⟨rfl, hs⟩

private theorem before_sender_read {ctx : EvalContext} {env : EvalEnv}
    {state : LedgerState} {after : Frame}
    (success : runEffectsWithEnv (mintEffectContext ctx) keyChecks env state = .ok after) :
    ∃ init senderRegistered recipientRegistered,
      runEffectsWithEnv (mintEffectContext ctx) (keyChecks.drop 7)
        (("recipientRegistered", .bool recipientRegistered) ::
         ("senderRegistered", .bool senderRegistered) ::
         ("isInitialized", .bool init) :: env) state = .ok after := by
  unfold keyChecks at success
  obtain ⟨_, _, readInit, rest⟩ := next_check success
  obtain ⟨_, rest⟩ := required_check rest
  obtain ⟨_, _, readSender, rest⟩ := next_check rest
  obtain ⟨_, rest⟩ := required_check rest
  obtain ⟨_, _, readRecipient, rest⟩ := next_check rest
  obtain ⟨_, rest⟩ := required_check rest
  obtain ⟨_, rest⟩ := required_check rest
  simp only [runEffectWithEnv, bind_pure_comp] at readInit readSender readRecipient
  repeat' first | contradiction | mint_peel_success readInit | split at readInit
  repeat' first | contradiction | mint_peel_success readSender | split at readSender
  repeat' first | contradiction | mint_peel_success readRecipient | split at readRecipient
  exact ⟨_, _, _, by simpa only [keyChecks, List.drop, Value.pack] using rest⟩

private theorem account_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line column : Nat} {account : List Nat} {path : List Value}
    (input : env.lookup "accountId" = some (.bytes 32 account))
    (success : (mint_semantics_helper% evaluatePath) ctx env (accountPath line column) =
      .ok path) : path = [.bytes 32 account] := by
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

private theorem read_sender_record {ctx : EvalContext} {env e : EvalEnv}
    {state s : LedgerState} {account : List Nat}
    (input : env.lookup "accountId" = some (.bytes 32 account))
    (success : runEffectWithEnv ctx
      (.readCompositePath "encryptionKeys" "senderKey" (accountPath 645 25)
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [("senderKey_x", .native), ("senderKey_y", .native)])
      env state = .ok (e, s)) :
    ∃ entries fields added,
      state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") fields) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx
        [("senderKey_x", .native), ("senderKey_y", .native)] fields
        "nested composite state type mismatch 'encryptionKeys'"
        "noncanonical nested composite value 'encryptionKeys'" = .ok added ∧
      e = env ++ added ∧ s = state := by
  simp only [runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_ok success
  rw [account_path_eval input hp] at success
  clear hp
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i entries
  have lookup : (mint_semantics_helper% treeLookup) (.map entries)
      [.bytes 32 account] = entries.lookup (.bytes 32 account) := by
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

private theorem native_fields {ctx : EvalContext} {names : List String}
    {values : List Value} {added : EvalEnv} {te ce : String}
    (success : (mint_semantics_helper% checkedRecordBindings) ctx
       (names.map fun n => (n, Ty.native)) values te ce = .ok added) :
    ∃ nums : List Nat, nums.length = names.length ∧
      values = nums.map Value.native ∧ added = names.zip values := by
  change (if (values.length == (names.map fun n => (n, Ty.native)).length)
      = _root_.Bool.true then ((names.map fun n => (n, Ty.native)).zip values).mapM _
    else Except.error te) = .ok added at success
  split at success <;> try contradiction
  rename_i length
  simp only [beq_iff_eq, List.length_map] at length
  induction names generalizing values added with
  | nil =>
    simp at length
    subst values
    cases success
    exact ⟨[], rfl, rfl, rfl⟩
  | cons name rest ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons] at success
      obtain ⟨pair, hp, more⟩ := bind_ok success
      obtain ⟨pairs, hps, donePairs⟩ := bind_ok more
      obtain ⟨nums, count, hvs, eqPairs⟩ := ih hps (Nat.succ.inj length)
      cases v <;> try contradiction
      rename_i n
      simp only [Value.as] at hp
      split at hp <;> try contradiction
      cases hp
      cases donePairs
      exact ⟨n :: nums, by simp [count], by simp [hvs], by simp [eqPairs, Value.pack]⟩

private theorem matched_field {ctx : EvalContext} {env : EvalEnv}
    {left right : String} {x y : Nat}
    (guard : (Expr.eq (ty := .native) (.ref left) (.ref right)).eval ctx env =
      .ok _root_.Bool.true)
    (lhs : env.lookup left = some (.native x))
    (rhs : env.lookup right = some (.native y)) : x = y := by
  simp only [Expr.eval, lhs, rhs, Value.as, sameValue_native_eq] at guard
  repeat' first | contradiction | split at guard | simp only [pure_bind] at guard
  exact eq_of_beq (Except.ok.inj guard)

/-- A successful transfer's sender-key read and equality guards select the
    same generator key exposed by the actual circuit. Fresh read destinations
    prevent an earlier caller binding from shadowing the ledger read. -/
theorem sender_key_from_source (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (account : List Nat)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (freshX : env.lookup "senderKey_x" = none)
    (freshY : env.lookup "senderKey_y" = none)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ senderSecret senderKey entries,
      ctx.jubjub.mulGenerator senderSecret = .ok senderKey ∧
      outputs.lookup "result.ownerKeyX" = some (.native senderKey.1) ∧
      outputs.lookup "result.ownerKeyY" = some (.native senderKey.2) ∧
      state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native senderKey.1, .native senderKey.2]) := by
  obtain ⟨circuitOutputs, after, circuitRun, checksRun⟩ :=
    successful_key_checks ctx env outputs state next run
  obtain ⟨senderSecret, senderKey, oracle, ownerX, ownerY⟩ :=
    TransferTrace.circuit_owner_key_outputs ctx env circuitOutputs circuitRun
  obtain ⟨actualCircuitOutputs, _, _, actualRun, _, _, outputEq⟩ :=
    transfer_run_steps ctx env outputs state next run
  have sameCircuit : actualCircuitOutputs = circuitOutputs :=
    Except.ok.inj (actualRun.symm.trans circuitRun)
  subst actualCircuitOutputs
  have outputX : outputs.lookup "result.ownerKeyX" =
      some (.native senderKey.1) := by
    rw [outputEq]
    simp [List.lookup_append, ownerX]
  have outputY : outputs.lookup "result.ownerKeyY" =
      some (.native senderKey.2) := by
    rw [outputEq]
    simp [List.lookup_append, ownerY]
  have accountCombined : (circuitOutputs ++ env).lookup "accountId" =
      some (.bytes 32 account) := by
    rw [TransferTrace.circuit_output_fresh ctx env circuitOutputs circuitRun
      "accountId" (by decide)]
    exact accountInput
  have freshCombinedX : (circuitOutputs ++ env).lookup "senderKey_x" = none := by
    rw [TransferTrace.circuit_output_fresh ctx env circuitOutputs circuitRun
      "senderKey_x" (by decide)]
    exact freshX
  have freshCombinedY : (circuitOutputs ++ env).lookup "senderKey_y" = none := by
    rw [TransferTrace.circuit_output_fresh ctx env circuitOutputs circuitRun
      "senderKey_y" (by decide)]
    exact freshY
  have ownerCombinedX : (circuitOutputs ++ env).lookup "result.ownerKeyX" =
      some (.native senderKey.1) := by
    simp [List.lookup_append, ownerX]
  have ownerCombinedY : (circuitOutputs ++ env).lookup "result.ownerKeyY" =
      some (.native senderKey.2) := by
    simp [List.lookup_append, ownerY]
  obtain ⟨init, senderRegistered, recipientRegistered, tail⟩ :=
    before_sender_read checksRun
  obtain ⟨senderEnv, senderState, senderRead, tail⟩ := next_check tail
  obtain ⟨entries, fields, added, root, selected, bindings, rfl, rfl⟩ :=
    read_sender_record (account := account)
      (by simpa [List.lookup_cons] using accountCombined) senderRead
  obtain ⟨coords, count, rfl, rfl⟩ := native_fields
    (names := ["senderKey_x", "senderKey_y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> try contradiction
  have restNil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ => simp at count
  subst rest
  obtain ⟨guardX, tail⟩ := required_check tail
  obtain ⟨guardY, _⟩ := required_check tail
  let preEnv : EvalEnv :=
    ("recipientRegistered", .bool recipientRegistered) ::
    ("senderRegistered", .bool senderRegistered) ::
    ("isInitialized", .bool init) :: (circuitOutputs ++ env)
  have preFreshX : preEnv.lookup "senderKey_x" = none := by
    simpa [preEnv, List.lookup_cons] using freshCombinedX
  have preFreshY : preEnv.lookup "senderKey_y" = none := by
    simpa [preEnv, List.lookup_cons] using freshCombinedY
  have preOwnerX : preEnv.lookup "result.ownerKeyX" =
      some (Value.native senderKey.1) := by
    simpa [preEnv, List.lookup_cons] using ownerCombinedX
  have preOwnerY : preEnv.lookup "result.ownerKeyY" =
      some (Value.native senderKey.2) := by
    simpa [preEnv, List.lookup_cons] using ownerCombinedY
  have readX : (preEnv ++ [("senderKey_x", Value.native a),
      ("senderKey_y", Value.native b)]).lookup "senderKey_x" = some (Value.native a) := by
    rw [List.lookup_append, preFreshX]
    rfl
  have readY : (preEnv ++ [("senderKey_x", Value.native a),
      ("senderKey_y", Value.native b)]).lookup "senderKey_y" = some (Value.native b) := by
    rw [List.lookup_append, preFreshY]
    rfl
  have expectedX : (preEnv ++ [("senderKey_x", Value.native a),
      ("senderKey_y", Value.native b)]).lookup "result.ownerKeyX" =
      some (Value.native senderKey.1) := by
    rw [List.lookup_append, preOwnerX]
    rfl
  have expectedY : (preEnv ++ [("senderKey_x", Value.native a),
      ("senderKey_y", Value.native b)]).lookup "result.ownerKeyY" =
      some (Value.native senderKey.2) := by
    rw [List.lookup_append, preOwnerY]
    rfl
  have aEq : a = senderKey.1 := matched_field guardX
    (by simpa [preEnv] using readX)
    (by simpa [preEnv] using expectedX)
  have bEq : b = senderKey.2 := matched_field guardY
    (by simpa [preEnv] using readY)
    (by simpa [preEnv] using expectedY)
  subst a b
  exact ⟨senderSecret, senderKey, entries, oracle, outputX, outputY,
    by simpa [transferInitial, ConfidentialTokenMintSupply.mintInitial] using root,
    selected⟩

end OpenZeppelinPort.ConfidentialTokenTransferGuards
