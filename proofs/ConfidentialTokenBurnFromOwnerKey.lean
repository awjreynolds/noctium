import proofs.ConfidentialTokenBurnFromKey
import proofs.ConfidentialTokenBurnPrefix

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenBurn (readOnly reads_preserve)

private def ownerPath : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 971, 25⟩
    (.ref "fromAddress"))]

private def ownerKeyRead : Effect :=
  .readCompositePath "encryptionKeys" "storedOwnerKey" ownerPath
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("storedOwnerKey_x", .native), ("storedOwnerKey_y", .native)]

private def ownerCoordinateCheck (field : String) (index : Nat) : Effect :=
  .require (.eq (.ref field) (.jubjubCoordinate (.ref "ownerPk") index))

private def ownerKeyChecks : List Effect := [
  ownerKeyRead,
  ownerCoordinateCheck "storedOwnerKey_x" 0,
  ownerCoordinateCheck "storedOwnerKey_y" 1]

private theorem owner_key_checks_shape : burnFromEntry.effects.take 12 =
    burnFromEntry.effects.take 9 ++ ownerKeyChecks := by
  unfold burnFromEntry ownerKeyChecks ownerKeyRead ownerCoordinateCheck ownerPath
  with_unfolding_all rfl

private theorem owner_path_eval {ctx : EvalContext} {env : EvalEnv} {owner : List Nat}
    {path : List Value}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (success : (mint_semantics_helper% evaluatePath) ctx env ownerPath = .ok path) :
    path = [.bytes 32 owner] := by
  change ([_] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, complete⟩ := bind_ok success
  simp only [Expr.eval, ownerInput, Value.as] at step
  change Except.ok [head] = Except.ok path at complete
  cases complete
  split at step <;> try contradiction
  rename_i value h
  split at h <;> try contradiction
  cases h
  repeat' first | contradiction | split at step | simp only [pure_bind] at step
  cases step
  rfl

private theorem read_owner_key {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner : List Nat}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (success : runEffectWithEnv ctx ownerKeyRead env state = .ok (e, s)) :
    ∃ entries fields added, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 owner) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") fields) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx
        [("storedOwnerKey_x", .native), ("storedOwnerKey_y", .native)] fields
        "nested composite state type mismatch 'encryptionKeys'"
        "noncanonical nested composite value 'encryptionKeys'" = .ok added ∧
      e = env ++ added ∧ s = state := by
  simp only [ownerKeyRead, runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, pathEval, success⟩ := bind_ok success
  rw [owner_path_eval ownerInput pathEval] at success
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i entries
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 owner] =
      entries.lookup (.bytes 32 owner) := by
    change (entries.lookup (.bytes 32 owner)).bind some = _
    simp
  rw [lookup] at success
  split at success <;> try contradiction
  rename_i found fields selected
  split at success <;> try contradiction
  rename_i matchesType
  have sameType := eq_of_beq matchesType
  subst found
  mint_peel_success success
  cases success
  exact ⟨entries, fields, _, rootLookup, selected, by assumption, rfl, rfl⟩

private theorem owner_coordinate_eq {ctx : EvalContext} {env : EvalEnv}
    {field : String} {x a b index : Nat}
    (guard : (Expr.eq (.ref field) (.jubjubCoordinate (.ref "ownerPk") index)).eval ctx env =
      .ok _root_.Bool.true)
    (fieldAt : env.lookup field = some (.native x))
    (pointAt : env.lookup "ownerPk" = some (.jubjubPoint a b)) :
    x = if index = 0 then a else b := by
  simp only [Expr.eval, fieldAt, pointAt, Value.as, sameValue_native_eq] at guard
  repeat' first | contradiction | simp only [pure_bind] at guard | split at guard
  all_goals simpa using eq_of_beq (Except.ok.inj guard)

/-- A successful delegated burn reads the owner's registered public key at
the same owner address carried by the circuit input. -/
theorem burnFrom_registered_owner_key (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (owner : List Nat) (key : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (keyAt : env.lookup "ownerPk" = some (.jubjubPoint key.1 key.2))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 owner) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native key.1, .native key.2]) := by
  obtain ⟨values, _, _, circuit, _, checksRun⟩ :=
    read_checks_from_run 12 (by with_unfolding_all rfl) ctx env outputs state next run
  rw [owner_key_checks_shape] at checksRun
  unfold runEffectsWithEnv at checksRun
  rw [List.foldlM_append] at checksRun
  obtain ⟨⟨middle, ledger⟩, before, keyChecks⟩ := bind_ok checksRun
  change runEffectsWithEnv (mintEffectContext ctx) ownerKeyChecks middle ledger = _ at keyChecks
  have priorFrame := fun name ok =>
    reads_preserve name (mintEffectContext ctx) rfl rfl (burnFromEntry.effects.take 9)
      (values ++ env) middle (ConfidentialTokenBurn.initial state) ledger ok before
  obtain ⟨rfl, prev⟩ := priorFrame "fromAddress" (by with_unfolding_all rfl)
  have account := prev.trans ((input_unshadowed ctx _ _ _ "fromAddress" circuit
    (by simp [ownerAt])).trans ownerAt)
  have pk := (priorFrame "ownerPk" (by with_unfolding_all rfl)).2.trans
    ((input_unshadowed ctx _ _ _ "ownerPk" circuit (by simp [keyAt])).trans keyAt)
  have fresh := read_fresh circuit ["storedOwnerKey_x", "storedOwnerKey_y"]
    (by with_unfolding_all rfl)
  have fx := (priorFrame "storedOwnerKey_x" (by with_unfolding_all rfl)).2.trans
    (fresh _ (by decide))
  have fy := (priorFrame "storedOwnerKey_y" (by with_unfolding_all rfl)).2.trans
    (fresh _ (by decide))
  unfold ownerKeyChecks ownerCoordinateCheck at keyChecks
  obtain ⟨_, _, record, checks⟩ := next_input (by rfl) keyChecks
  obtain ⟨entries, fields, added, root, stored, checked, rfl, rfl⟩ :=
    read_owner_key account record
  obtain ⟨coords, count, rfl, rfl⟩ :=
    native_fields (names := ["storedOwnerKey_x", "storedOwnerKey_y"]) checked
  rcases coords with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩ <;> try contradiction
  obtain ⟨hx, checks⟩ := require_input checks
  obtain ⟨hy, _⟩ := require_input checks
  have ax : a = key.1 := owner_coordinate_eq (a := key.1) (b := key.2) hx
    (by simp [List.lookup_append, fx, List.lookup]) (by simp [List.lookup_append, pk])
  have by' : b = key.2 := owner_coordinate_eq (a := key.1) (b := key.2) hy
    (by simp [List.lookup_append, fy, List.lookup]) (by simp [List.lookup_append, pk])
  subst a b
  exact ⟨entries, root, stored⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
