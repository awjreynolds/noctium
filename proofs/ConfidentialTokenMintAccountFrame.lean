import proofs.ConfidentialTokenMintFrame

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- Interpret an account in one of the contract's address-indexed maps. -/
def mintAccountLookup (state : LedgerState) (name : String) (account : List Nat) :
    Option LedgerValue := do
  let .map entries ← state.trees.lookup name | none
  entries.lookup (.bytes 32 account)

/-- A mint prefix may reorder tree entries. Outside the three named trees
the whole root is unchanged. Inside them every other account is unchanged. -/
structure MintAccountFrame (recipient : List Nat) (before after : LedgerState) : Prop where
  outsideTrees : {after with trees := before.trees} = before
  otherTrees : ∀ name, name ≠ "pending" → name ≠ "memos" → name ≠ "creditEpochs" →
    after.trees.lookup name = before.trees.lookup name
  otherAccounts : ∀ name account, account ≠ recipient →
    mintAccountLookup after name account = mintAccountLookup before name account

private theorem unchanged (recipient : List Nat) (state : LedgerState) :
    MintAccountFrame recipient state state :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem compose {recipient : List Nat} {a b c : LedgerState}
    (first : MintAccountFrame recipient a b) (second : MintAccountFrame recipient b c) :
    MintAccountFrame recipient a c := by
  refine ⟨?_, fun n p m e => (second.otherTrees n p m e).trans (first.otherTrees n p m e),
    fun n k h => (second.otherAccounts n k h).trans (first.otherAccounts n k h)⟩
  exact (congrArg (fun s : LedgerState => {s with trees := a.trees}) second.outsideTrees).trans
    first.outsideTrees

private theorem lookup_other {α β : Type} [BEq α] (key query : α) (value : β)
    (entries : List (α × β))
    (equal : ∀ item, (item == key) = _root_.Bool.true → item = key)
    (different : (query == key) = _root_.Bool.false) :
    (updateAssoc key value entries).lookup query = entries.lookup query := by
  simp only [updateAssoc, List.lookup_cons, different]
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨item, x⟩ := head
    rw [List.filter_cons]
    cases test : item == key with
    | «true» =>
      have same := equal _ test
      subst item
      simpa only [different, test, List.lookup_cons, _root_.Bool.not_true,
        _root_.Bool.false_eq_true, ite_false] using ih
    | «false» =>
      simp only [_root_.Bool.not_false, ite_true, List.lookup_cons, ih]

private theorem account_write (recipient : List Nat) (before : LedgerState)
    (name : String) (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (entries : List (Value × LedgerValue)) (payload : LedgerValue)
    (found : before.trees.lookup name = some (.map entries)) :
    MintAccountFrame recipient before
      {before with trees :=
        updateAssoc name (.map (updateAssoc (.bytes 32 recipient) payload entries)) before.trees} := by
  have other (n : String) (h : n ≠ name) :=
    lookup_other name n (LedgerValue.map (updateAssoc (.bytes 32 recipient) payload entries))
      before.trees (fun _ => eq_of_beq) (beq_false_of_ne h)
  refine ⟨rfl, ?_, ?_⟩
  · intro n p m e
    apply other
    rintro rfl
    exact allowed.elim p (fun h => h.elim m e)
  · intro n k h
    unfold mintAccountLookup
    by_cases same : n = name
    · subst n
      rw [found]
      simp only [updateAssoc, List.lookup_cons, beq_self_eq_true, Option.bind, Bind.bind]
      apply lookup_other
      · intro item eq
        cases item <;> try (cases eq; done)
        rename_i length bytes
        change ((length == 32) && (bytes == recipient)) = _root_.Bool.true at eq
        simp only [_root_.Bool.and_eq_true, beq_iff_eq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rfl
      · change (k == recipient) = _root_.Bool.false
        exact beq_false_of_ne h
    · dsimp only
      rw [other n same]

private def recipientKey : List PathKey → _root_.Bool
  | [.mk (.bytes 32) (.disclose _ (.ref arg))] => arg == "recipient"
  | _ => _root_.Bool.false

private theorem evaluated_recipient (ctx : EvalContext) (env : EvalEnv) (recipient : List Nat)
    (keys : List PathKey) (evaluated : List Value)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (key : recipientKey keys = _root_.Bool.true)
    (success : (mint_semantics_helper% evaluatePath) ctx env keys = .ok evaluated) :
    evaluated = [.bytes 32 recipient] := by
  unfold recipientKey at key
  split at key
  · rename_i span arg
    have argName := eq_of_beq key
    subst arg
    change List.mapM (fun (k : PathKey) => match k with
      | .mk ty expression => do
        let value ← expression.eval ctx env
        if !(mint_semantics_helper% canonical) ctx ty value then throw "noncanonical nested map key"
        pure (Value.pack ty value))
      [.mk (.bytes 32) (.disclose span (.ref "recipient"))] =
        (Except.ok evaluated : Except String (List Value)) at success
    rw [List.mapM_cons, List.mapM_nil] at success
    dsimp only at success
    simp only [Expr.eval, binding, Value.as, Value.pack, pure_bind] at success
    by_cases valid : (32 == 32 && recipient.length == 32 &&
        recipient.all (fun x => decide (x ≤ 255))) = _root_.Bool.true
    · simp only [valid, ite_true] at success
      cases canonical : (mint_semantics_helper% canonical) ctx (.bytes 32) recipient <;>
        simp only [canonical, _root_.Bool.not_false, _root_.Bool.not_true,
          _root_.Bool.false_eq_true, ite_false, ite_true, pure_bind] at success <;>
        cases success
      rfl
    · simp only [valid] at success
      cases success
  · contradiction

private def admissible : Effect → _root_.Bool
  | .readCell _ dest _ | .counterRead _ dest _ | .memberPath _ dest _ => dest != "recipient"
  | .require .. | .readCompositePath .. => _root_.Bool.true
  | .listReset name keys | .listPushFront name keys .. =>
      name == "memos" && recipientKey keys
  | .counterReset name keys | .counterAdjust name keys .. =>
      name == "creditEpochs" && recipientKey keys
  | .writeCompositePath name keys .. => name == "pending" && recipientKey keys
  | _ => _root_.Bool.false

private theorem prefix_admissible : mintPrefixEffects.all admissible = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem tree_write (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (recipient : List Nat) (name : String) (keys : List PathKey) (evaluated : List Value)
    (root payload updated : LedgerValue)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (allowed : name = "pending" ∨ name = "memos" ∨ name = "creditEpochs")
    (key : recipientKey keys = _root_.Bool.true)
    (path : (mint_semantics_helper% evaluatePath) ctx env keys = .ok evaluated)
    (found : state.trees.lookup name = some root)
    (wrote : (mint_semantics_helper% treeSet) root evaluated payload = some updated) :
    MintAccountFrame recipient state
      {state with trees := updateAssoc name updated state.trees} := by
  rw [evaluated_recipient ctx env recipient keys evaluated binding key path] at wrote
  cases root <;> try (cases wrote; done)
  rename_i entries
  change some (LedgerValue.map (updateAssoc (.bytes 32 recipient) payload entries)) =
    some updated at wrote
  cases wrote
  exact account_write recipient state name allowed entries payload found

private abbrev AccountState := EvalEnv × LedgerState

private def steppedState : ForInStep AccountState → AccountState
  | .done frame | .yield frame => frame

private theorem account_loop {α : Type} (recipient : List Nat) (items : List α)
    (before after : AccountState) (step : α → AccountState → Except String (ForInStep AccountState))
    (initial : before.1.lookup "recipient" = some (.bytes 32 recipient))
    (success : forIn items before step = .ok after)
    (preserves : ∀ item ∈ items, ∀ frame next,
      frame.1.lookup "recipient" = some (.bytes 32 recipient) →
      step item frame = .ok next →
      (steppedState next).1.lookup "recipient" = some (.bytes 32 recipient) ∧
        MintAccountFrame recipient frame.2 (steppedState next).2) :
    MintAccountFrame recipient before.2 after.2 := by
  induction items generalizing before with
  | nil =>
    cases success
    exact unchanged _ _
  | cons item items ih =>
    rw [List.forIn_cons] at success
    cases stepped : step item before with
    | error msg => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      obtain ⟨binding, same⟩ := preserves item List.mem_cons_self before next initial stepped
      cases next with
      | done next =>
        simp [stepped, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        subst after
        exact same
      | yield next =>
        simp only [stepped, Bind.bind, Except.bind] at success
        exact compose same (ih next binding success (fun current membership =>
          preserves current (List.mem_cons_of_mem item membership)))

set_option maxHeartbeats 3000000 in
/-- The actual prefix writes only the selected account's pending ciphertext,
memo list and credit epoch. Skipped effects preserve the same frame. -/
theorem mint_prefix_account_frame (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat)
    (binding : env.lookup "recipient" = some (.bytes 32 recipient))
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    MintAccountFrame recipient state state' := by
  change ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
    (_ : Effect × Nat → AccountState → Except String (ForInStep AccountState))) >>= fun
      (frame : AccountState) => (pure (frame.1, frame.2) : Except String AccountState)) = _
    at success
  have project : (fun (frame : AccountState) =>
      (pure (frame.1, frame.2) : Except String AccountState)) =
      (pure : AccountState → Except String AccountState) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  refine account_loop recipient _ (env, state) (env', state') _ binding success ?_
  rintro ⟨effect, index⟩ membership frame next current stepped
  have allowed := List.all_eq_true.mp prefix_admissible effect
    (List.fst_mem_of_mem_zipIdx membership)
  clear membership success
  cases effect <;> simp only [admissible, _root_.Bool.false_eq_true, _root_.Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at allowed
  all_goals
    dsimp only [Prod.fst, Prod.snd] at stepped
    generalize mintPrefixGuards[index]?.getD none = guard at stepped
    cases guard <;> simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
      bind_pure_comp, pure_bind] at stepped
    repeat' first | mint_peel_success stepped | split at stepped
  all_goals
    constructor
    · first
      | exact current
      | (simp only [steppedState, List.lookup_append, current]; rfl)
      | (simp only [steppedState, List.lookup_cons, beq_false_of_ne allowed.symm]; exact current)
    · first
      | exact unchanged _ _
      | (apply tree_write ctx frame.1 frame.2 recipient _ _ _ _ _ _ current
            (by first | exact .inl allowed.1 | exact .inr (.inl allowed.1) |
                          exact .inr (.inr allowed.1)) allowed.2 <;> assumption)

end OpenZeppelinPort.ConfidentialTokenMintSupply
