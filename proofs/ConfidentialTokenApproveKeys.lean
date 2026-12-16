import proofs.ConfidentialTokenApproveBase
import proofs.ConfidentialTokenBurnPrefix
import proofs.ConfidentialTokenMintInputs

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenBurn (readOnly reads_preserve)

private theorem checked_inputs {ctx : EvalContext} {env values : EvalEnv} {c : Circuit}
    (success : c.run ctx env = .ok values) :
    ∀ arg ∈ c.inputs, ∃ raw, env.lookup arg.name = some raw ∧
      (raw.as arg.ty).isSome = _root_.Bool.true := by
  unfold Circuit.run at success
  dsimp only at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  obtain ⟨⟨⟩, _, rest⟩ := bind_ok success
  obtain ⟨⟨⟩, checked, _⟩ := bind_ok rest
  refine Verification.GenericStateAliases.forIn_extract _ (fun arg : Input =>
    ∃ raw, env.lookup arg.name = some raw ∧ (raw.as arg.ty).isSome = _root_.Bool.true)
    c.inputs ?_ checked
  intro arg step accepted
  split at accepted <;> try contradiction
  rename_i raw found
  split at accepted <;> try contradiction
  rename_i value typed
  split at accepted <;> try contradiction
  cases accepted
  exact ⟨rfl, raw, found, by rw [typed]; rfl⟩

/-- The approval circuit requires both account identifiers as 32-byte inputs. -/
theorem approval_ids {ctx : EvalContext} {env values : EvalEnv}
    (circuit : approveEntry.circuit.run ctx env = .ok values) :
    ∃ owner spender, env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) := by
  have address (name : String) (schema : (name, Ty.bytes 32) ∈
      approveEntry.circuit.inputs.map (fun arg => (arg.name, arg.ty))) :
      ∃ bytes, env.lookup name = some (.bytes 32 bytes) := by
    obtain ⟨arg, listed, pair⟩ := List.mem_map.mp schema
    obtain ⟨raw, found, typed⟩ := checked_inputs circuit arg listed
    obtain ⟨rfl, ty⟩ := Prod.mk.inj pair
    rw [ty] at typed
    cases raw <;> simp only [Value.as, Option.isSome_none, _root_.Bool.false_eq_true] at typed
    rename_i length bytes
    split at typed <;> try contradiction
    rename_i valid
    simp only [_root_.Bool.and_eq_true, beq_iff_eq] at valid
    exact ⟨bytes, by rw [found, ← valid.1.1]⟩
  obtain ⟨owner, ownerAt⟩ := address "accountId" (by with_unfolding_all exact .head _)
  obtain ⟨spender, spenderAt⟩ := address "spender" (by with_unfolding_all exact .tail _ (.head _))
  exact ⟨owner, spender, ownerAt, spenderAt⟩

private def keyPath (name : String) (line : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, 25⟩
    (.ref name))]

private def keyRead (name dest x y : String) (line : Nat) : Effect :=
  .readCompositePath "encryptionKeys" dest (keyPath name line)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [(x, .native), (y, .native)]

private def keyChecks : List Effect := [
  keyRead "accountId" "storedOwnerKey" "storedOwnerKey_x" "storedOwnerKey_y" 818,
  .require (.eq (ty := .native) (.ref "storedOwnerKey_x") (.ref "result.ownerKeyX")),
  .require (.eq (ty := .native) (.ref "storedOwnerKey_y") (.ref "result.ownerKeyY")),
  keyRead "spender" "storedSpenderKey" "storedSpenderKey_x" "storedSpenderKey_y" 821,
  .require (.eq (.ref "storedSpenderKey_x") (.jubjubCoordinate (.ref "spenderPk") 0)),
  .require (.eq (.ref "storedSpenderKey_y") (.jubjubCoordinate (.ref "spenderPk") 1))]

private def prior := approveEntry.effects.take 8

private def keyNames := ["storedOwnerKey_x", "storedOwnerKey_y",
  "storedSpenderKey_x", "storedSpenderKey_y"]

private theorem checks_shape : approveEntry.effects.take 14 = prior ++ keyChecks := by
  unfold prior keyChecks keyRead keyPath approveEntry
  with_unfolding_all rfl

private theorem key_path_eval {ctx : EvalContext} {env : EvalEnv} {name : String}
    {line : Nat} {account : List Nat} {path : List Value}
    (input : env.lookup name = some (.bytes 32 account))
    (success : (mint_semantics_helper% evaluatePath) ctx env (keyPath name line) = .ok path) :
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

/-- A successful key read appends exactly the two native coordinates from
the record selected by the disclosed account. It leaves the state intact. -/
private theorem read_key {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {name dest x y : String} {line : Nat} {account : List Nat}
    (input : env.lookup name = some (.bytes 32 account))
    (run : runEffectWithEnv ctx (keyRead name dest x y line) env state = .ok (e, s)) :
    ∃ entries a b, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 account) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native a, .native b]) ∧
      e = env ++ [(x, .native a), (y, .native b)] ∧ s = state := by
  simp only [keyRead, runEffectWithEnv, bind_pure_comp] at run
  obtain ⟨path, hp, run⟩ := bind_ok run
  rw [key_path_eval input hp] at run
  split at run <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i entries
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 account] =
      entries.lookup (.bytes 32 account) := by
    change (entries.lookup (.bytes 32 account)).bind some = _
    simp
  rw [lookup] at run
  split at run <;> try contradiction
  rename_i found fields selected
  split at run <;> try contradiction
  rename_i matchesType
  have sameType := eq_of_beq matchesType
  subst found
  obtain ⟨added, bindings, doneRun⟩ := bind_ok run
  cases doneRun
  obtain ⟨coords, count, rfl, rfl⟩ := native_fields (names := [x, y]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩ <;> try contradiction
  exact ⟨entries, a, b, rootLookup, selected, rfl, rfl⟩

private theorem spender_coordinate {ctx : EvalContext} {env : EvalEnv}
    {field : String} {index x a b : Nat}
    (guard : (Expr.eq (.ref field) (.jubjubCoordinate (.ref "spenderPk") index)).eval ctx env =
      .ok _root_.Bool.true)
    (fieldAt : env.lookup field = some (.native x))
    (pointAt : env.lookup "spenderPk" = some (.jubjubPoint a b)) :
    x = if index = 0 then a else b := by
  simp only [Expr.eval, fieldAt, pointAt, Value.as, sameValue_native_eq] at guard
  repeat' first | contradiction | simp only [pure_bind] at guard | split at guard
  all_goals simpa using eq_of_beq (Except.ok.inj guard)

/-- Approval checks the owner's circuit-derived key and the spender's
supplied key against the same entering registration map. -/
theorem approve_registered_keys (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (ownerPk spenderPk : Nat × Nat)
    (ownerInput : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spender" = some (.bytes 32 spender))
    (spenderKey : env.lookup "spenderPk" = some (.jubjubPoint spenderPk.1 spenderPk.2))
    (ownerX : values.lookup "result.ownerKeyX" = some (.native ownerPk.1))
    (ownerY : values.lookup "result.ownerKeyY" = some (.native ownerPk.2))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 owner) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native ownerPk.1, .native ownerPk.2]) ∧
      entries.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native spenderPk.1, .native spenderPk.2]) := by
  obtain ⟨_, _, after, other, _, checks⟩ :=
    approve_checks_from_run ctx env outputs state next run
  cases Except.ok.inj (circuit.symm.trans other)
  rw [checks_shape] at checks
  unfold runEffectsWithEnv at checks
  rw [List.foldlM_append] at checks
  obtain ⟨⟨middle, ledger⟩, before, checks⟩ := bind_ok checks
  change runEffectsWithEnv (mintEffectContext ctx) keyChecks middle ledger = _ at checks
  have frame := fun name ok =>
    reads_preserve name (mintEffectContext ctx) rfl rfl prior
      (values ++ env) middle (ConfidentialTokenBurn.initial state) ledger ok before
  obtain ⟨rfl, _⟩ := frame "accountId" (by with_unfolding_all rfl)
  have input (name : String) {v : Value} (given : env.lookup name = some v)
      (ok : prior.all (readOnly name) = _root_.Bool.true) : middle.lookup name = some v :=
    (frame name ok).2.trans
      ((input_unshadowed ctx _ _ _ name circuit (by simp [given])).trans given)
  have ownerAt := input _ ownerInput (by with_unfolding_all rfl)
  have spenderAt := input _ spenderInput (by with_unfolding_all rfl)
  have pk := input _ spenderKey (by with_unfolding_all rfl)
  have outX := (frame "result.ownerKeyX" (by with_unfolding_all rfl)).2
  have outY := (frame "result.ownerKeyY" (by with_unfolding_all rfl)).2
  simp [List.lookup_append, ownerX] at outX
  simp [List.lookup_append, ownerY] at outY
  have unusedNames := approve_read_fresh circuit keyNames (by with_unfolding_all rfl)
  have fresh : ∀ name ∈ keyNames, middle.lookup name = none := by
    intro name listed
    have ok : prior.all (readOnly name) = _root_.Bool.true := by
      simp only [keyNames, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
    exact (frame name ok).2.trans (unusedNames name listed)
  unfold keyChecks at checks
  obtain ⟨_, _, first, checks⟩ := next_input (by rfl) checks
  obtain ⟨entries, a, b, root, ownerRecord, rfl, rfl⟩ := read_key ownerAt first
  obtain ⟨ha, checks⟩ := require_input checks
  obtain ⟨hb, checks⟩ := require_input checks
  have ma : a = ownerPk.1 := matched_field ha
    (by simp [List.lookup_append, fresh "storedOwnerKey_x" (by decide), List.lookup])
    (by simp [List.lookup_append, outX])
  have mb : b = ownerPk.2 := matched_field hb
    (by simp [List.lookup_append, fresh "storedOwnerKey_y" (by decide), List.lookup])
    (by simp [List.lookup_append, outY])
  subst a b
  obtain ⟨_, _, second, checks⟩ := next_input (by rfl) checks
  obtain ⟨entries', c, d, root', spenderRecord, rfl, rfl⟩ :=
    read_key (account := spender) (by simp [List.lookup_append, spenderAt]) second
  cases Option.some.inj (root.symm.trans root')
  obtain ⟨hc, checks⟩ := require_input checks
  obtain ⟨hd, _⟩ := require_input checks
  have mc : c = spenderPk.1 := spender_coordinate (a := spenderPk.1) (b := spenderPk.2) hc
    (by simp [List.lookup_append, fresh "storedSpenderKey_x" (by decide), List.lookup])
    (by simp [List.lookup_append, pk])
  have md : d = spenderPk.2 := spender_coordinate (a := spenderPk.1) (b := spenderPk.2) hd
    (by simp [List.lookup_append, fresh "storedSpenderKey_y" (by decide), List.lookup])
    (by simp [List.lookup_append, pk])
  subst c d
  exact ⟨entries, root, ownerRecord, spenderRecord⟩

end OpenZeppelinPort.ConfidentialTokenApprove
