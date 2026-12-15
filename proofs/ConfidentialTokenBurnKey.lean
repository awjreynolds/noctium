import proofs.ConfidentialTokenBurnSupply
import proofs.ConfidentialTokenMintInputs
import proofs.ConfidentialTokenTransferLedger

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenTransferLedger

private def burnAccountPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "accountId"))]

private def burnChecks : List Effect := [
  .readCell "initialized" "isInitialized" .bool,
  .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "registered" (burnAccountPath 735 27),
  .require (.eq (.ref "registered") (.bool _root_.Bool.true)),
  .readCompositePath "encryptionKeys" "senderKey" (burnAccountPath 737 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("senderKey_x", .native), ("senderKey_y", .native)],
  .require (.eq (ty := .native) (.ref "senderKey_x") (.ref "result.keyX")),
  .require (.eq (ty := .native) (.ref "senderKey_y") (.ref "result.keyY")),
  .readCompositePath "balances" "oldBalance" (burnAccountPath 740 19)
    (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    [("oldBalance_c1x", .native), ("oldBalance_c1y", .native),
     ("oldBalance_c2x", .native), ("oldBalance_c2y", .native)],
  .require (.eq (ty := .native) (.ref "oldBalance_c1x") (.ref "balanceC1X")),
  .require (.eq (ty := .native) (.ref "oldBalance_c1y") (.ref "balanceC1Y")),
  .require (.eq (ty := .native) (.ref "oldBalance_c2x") (.ref "balanceC2X")),
  .require (.eq (ty := .native) (.ref "oldBalance_c2y") (.ref "balanceC2Y"))]

private theorem checks_from_run (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState)
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ after, runEffectsWithEnv (installed ctx) burnChecks (values ++ env)
      (initial state) = .ok after := by
  obtain ⟨_, finalEnv, other, effects⟩ := run_steps ctx env outputs state next run
  cases Except.ok.inj (circuit.symm.trans other)
  obtain ⟨_, _, _, noGuards, aligned, _⟩ := burn_operations
  rw [runEffectsWithGuardsAndEnv, aligned, noGuards] at effects
  have completed : runEffectsWithEnv (installed ctx) burnEntry.effects
      (values ++ env) (initial state) = .ok (finalEnv, next) := by
    repeat' first | exact effects | mint_peel_success effects
  have shape : burnEntry.effects.take 12 = burnChecks := by
    unfold burnEntry burnChecks burnAccountPath
    with_unfolding_all rfl
  rw [← List.take_append_drop 12 burnEntry.effects, shape] at completed
  unfold runEffectsWithEnv at completed
  rw [List.foldlM_append] at completed
  obtain ⟨after, checked, _⟩ := bind_ok completed
  exact ⟨after, checked⟩

private def readNames := ["senderKey_x", "senderKey_y", "oldBalance_c1x",
  "oldBalance_c1y", "oldBalance_c2x", "oldBalance_c2y"]

/-- Circuit validation and output evaluation exclude earlier bindings which
would shadow a record field appended by the ledger read. -/
private theorem read_fresh {ctx : EvalContext} {env values : EvalEnv}
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (name : String) (isRead : name ∈ readNames) :
    (values ++ env).lookup name = none := by
  have inputNames := (input_schema ctx _ env values circuit).2
  have outputNames := output_names ctx env values _ (outputs_ok circuit)
  have unused : (burnEntry.circuit.inputs.map Input.name ++
      burnEntry.circuit.outputs.map Output.name).all
        (fun n => !(readNames.contains n)) = _root_.Bool.true := by
    unfold burnEntry readNames
    with_unfolding_all rfl
  refine List.lookup_eq_none_iff.mpr ?_
  intro binding mem
  apply bne_iff_ne.mpr
  intro same
  have declared : binding.1 ∈ burnEntry.circuit.inputs.map Input.name ++
      burnEntry.circuit.outputs.map Output.name := by
    rcases List.mem_append.mp mem with out | inp
    · rw [← outputNames]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨binding, out, rfl⟩)
    · obtain ⟨arg, aMem, equal⟩ := inputNames _ inp
      exact List.mem_append_left _ (List.mem_map.mpr ⟨arg, aMem, equal⟩)
  have bad := List.all_eq_true.mp unused _ declared
  simp [← same, isRead] at bad

private theorem input_before_records {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {tail : List Effect} {after : EvalEnv × LedgerState}
    (success : runEffectsWithEnv ctx
      (.readCell "initialized" "isInitialized" .bool ::
       .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)) ::
       .memberPath "encryptionKeys" "registered" (burnAccountPath 735 27) ::
       .require (.eq (.ref "registered") (.bool _root_.Bool.true)) :: tail)
      env state = .ok after) :
    ∃ init reg, runEffectsWithEnv ctx tail
      (("registered", .bool reg) :: ("isInitialized", .bool init) :: env) state = .ok after := by
  obtain ⟨e, s, readInit, rest⟩ :=
    next_input (by simp [Effect.writeTarget]) success
  obtain ⟨_, rest⟩ := require_input rest
  obtain ⟨e', s', readReg, rest⟩ :=
    next_input (by simp [Effect.writeTarget]) rest
  obtain ⟨_, rest⟩ := require_input rest
  simp only [runEffectWithEnv, bind_pure_comp] at readInit readReg
  repeat' first | contradiction | mint_peel_success readInit | split at readInit
  repeat' first | contradiction | mint_peel_success readReg | split at readReg
  exact ⟨_, _, rest⟩

private theorem account_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line column : Nat} {account : List Nat} {path : List Value}
    (input : env.lookup "accountId" = some (.bytes 32 account))
    (success : (mint_semantics_helper% evaluatePath) ctx env (burnAccountPath line column) =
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
    (input : env.lookup "accountId" = some (.bytes 32 account))
    (success : runEffectWithEnv ctx (.readCompositePath name dest
      (burnAccountPath line column) recordType destinations) env state = .ok (e, s)) :
    ∃ entries fields added, state.trees.lookup name = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite recordType fields) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx destinations fields
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'" = .ok added ∧
      e = env ++ added ∧ s = state := by
  simp only [runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_ok success
  rw [account_path_eval input hp] at success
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

/-- Both entering records come from the successful burn's authenticated
account path. The circuit outputs identify the registered key, and the four
public input coordinates identify the old spendable ciphertext. -/
theorem burn_checked_records (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState) (account : List Nat) (key old1 old2 : Nat × Nat)
    (accountInput : env.lookup "accountId" = some (.bytes 32 account))
    (circuit : burnEntry.circuit.run ctx env = .ok values)
    (keyX : values.lookup "result.keyX" = some (.native key.1))
    (keyY : values.lookup "result.keyY" = some (.native key.2))
    (owner1X : env.lookup "balanceC1X" = some (.native old1.1))
    (owner1Y : env.lookup "balanceC1Y" = some (.native old1.2))
    (owner2X : env.lookup "balanceC2X" = some (.native old2.1))
    (owner2Y : env.lookup "balanceC2Y" = some (.native old2.2))
    (run : burnEntry.run ctx env state = .ok (outputs, next)) :
    (∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native key.1, .native key.2])) ∧
    spendableAt state account = some (spendableCiphertext old1.1 old1.2 old2.1 old2.2) := by
  obtain ⟨after, checks⟩ := checks_from_run ctx env outputs values state next circuit run
  let combined := values ++ env
  have kept : ∀ name v, env.lookup name = some v → combined.lookup name = some v := by
    intro name v present
    exact (input_unshadowed ctx _ _ _ name circuit (by simp [present])).trans present
  have accountRead := kept _ _ accountInput
  have leftX := kept _ _ owner1X
  have leftY := kept _ _ owner1Y
  have rightX := kept _ _ owner2X
  have rightY := kept _ _ owner2Y
  have x : combined.lookup "result.keyX" = some (Value.native key.1) := by
    simp [combined, List.lookup_append, keyX]
  have y : combined.lookup "result.keyY" = some (Value.native key.2) := by
    simp [combined, List.lookup_append, keyY]
  have fresh : ∀ name ∈ readNames, combined.lookup name = none := read_fresh circuit
  have freshX := fresh "senderKey_x" (by decide)
  have freshY := fresh "senderKey_y" (by decide)
  have fresh1X := fresh "oldBalance_c1x" (by decide)
  have fresh1Y := fresh "oldBalance_c1y" (by decide)
  have fresh2X := fresh "oldBalance_c2x" (by decide)
  have fresh2Y := fresh "oldBalance_c2y" (by decide)
  change runEffectsWithEnv _ burnChecks combined _ = _ at checks
  unfold burnChecks at checks
  obtain ⟨init, reg, tail⟩ := input_before_records checks
  obtain ⟨_, _, keyRead, tail⟩ := next_input (by simp [Effect.writeTarget]) tail
  obtain ⟨keyEntries, fields, added, keyRoot, selectedKey, bindings, rfl, rfl⟩ :=
    read_record (account := account) (by simp [List.lookup, accountRead]) keyRead
  obtain ⟨coords, count, rfl, rfl⟩ :=
    native_fields (names := ["senderKey_x", "senderKey_y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | tail'⟩⟩ <;> try contradiction
  obtain ⟨guardX, tail⟩ := require_input tail
  obtain ⟨guardY, tail⟩ := require_input tail
  have ax : a = key.1 := matched_field guardX
    (by simp [List.lookup_append, List.lookup, freshX])
    (by simp [List.lookup_append, List.lookup, x])
  have by' : b = key.2 := matched_field guardY
    (by simp [List.lookup_append, List.lookup, freshY])
    (by simp [List.lookup_append, List.lookup, y])
  subst a b
  refine ⟨⟨keyEntries, keyRoot, selectedKey⟩, ?_⟩
  obtain ⟨_, _, balanceRead, tail⟩ := next_input (by simp [Effect.writeTarget]) tail
  obtain ⟨entries, fields, added, root, selected, bindings, rfl, rfl⟩ :=
    read_record (account := account)
      (by simp [List.lookup_append, List.lookup, accountRead]) balanceRead
  obtain ⟨coords, count, rfl, rfl⟩ := native_fields
    (names := ["oldBalance_c1x", "oldBalance_c1y", "oldBalance_c2x", "oldBalance_c2y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | tail'⟩⟩⟩⟩ <;> try contradiction
  obtain ⟨ha, tail⟩ := require_input tail
  obtain ⟨hb, tail⟩ := require_input tail
  obtain ⟨hc, tail⟩ := require_input tail
  obtain ⟨hd, _⟩ := require_input tail
  have ma : a = old1.1 := matched_field ha
    (by simp [List.lookup_append, List.lookup, fresh1X])
    (by simp [List.lookup_append, List.lookup, leftX])
  have mb : b = old1.2 := matched_field hb
    (by simp [List.lookup_append, List.lookup, fresh1Y])
    (by simp [List.lookup_append, List.lookup, leftY])
  have mc : c = old2.1 := matched_field hc
    (by simp [List.lookup_append, List.lookup, fresh2X])
    (by simp [List.lookup_append, List.lookup, rightX])
  have md : d = old2.2 := matched_field hd
    (by simp [List.lookup_append, List.lookup, fresh2Y])
    (by simp [List.lookup_append, List.lookup, rightY])
  subst a b c d
  change state.trees.lookup "balances" = _ at root
  simp [spendableAt, root, selected, spendableCiphertext]

end OpenZeppelinPort.ConfidentialTokenBurn
