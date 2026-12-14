import proofs.ConfidentialTokenTransferConservation
import proofs.ConfidentialTokenMintPending

namespace OpenZeppelinPort.ConfidentialTokenTransferLedger

open Noctium
open ConfidentialTokenTransferConservation
open ConfidentialTokenMintSupply

private abbrev Frame := EvalEnv × LedgerState
private abbrev Step := (Effect × Nat) → Frame → Except String (ForInStep Frame)

private def transferPrefix := transferEntry.effects.zipIdx.take 30
private def senderWrite := transferEntry.effects[30]'(by decide)
private def recipientWrite := transferEntry.effects[31]'(by decide)
private def memoPush := transferEntry.effects[32]'(by decide)

private theorem sender_shape : senderWrite =
    .writeCompositePath "balances"
      [.mk (.bytes 32) (.disclose
        { file := "examples/openzeppelin/ConfidentialToken.lean", line := 674, column := 20 }
        (.ref "accountId"))]
      (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
      [.mk .native (.ref "result.nextOwnerC1X"),
       .mk .native (.ref "result.nextOwnerC1Y"),
       .mk .native (.ref "result.nextOwnerC2X"),
       .mk .native (.ref "result.nextOwnerC2Y")] := by
  unfold senderWrite transferEntry
  with_unfolding_all rfl

private theorem recipient_shape : recipientWrite =
    .writeCompositePath "pending"
      [.mk (.bytes 32) (.disclose
        { file := "examples/openzeppelin/ConfidentialToken.lean", line := 677, column := 19 }
        (.ref "recipient"))]
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.mk .native (.ref "result.nextRecipientC1X"),
       .mk .native (.ref "result.nextRecipientC1Y"),
       .mk .native (.ref "result.nextRecipientC2X"),
       .mk .native (.ref "result.nextRecipientC2Y")] := by
  unfold recipientWrite transferEntry
  with_unfolding_all rfl

private theorem memo_shape : memoPush =
    .listPushFront "memos"
      [.mk (.bytes 32) (.disclose
        { file := "examples/openzeppelin/ConfidentialToken.lean", line := 680, column := 21 }
        (.ref "recipient"))]
      (.structure "OpenZeppelinPort.ConfidentialToken.Memo")
      [.mk .native (.ref "result.memoX"),
       .mk .native (.ref "result.memoY"),
       .mk .native (.ref "result.memoAmount")] := by
  unfold memoPush transferEntry
  with_unfolding_all rfl

private theorem source_suffix : transferEntry.effects.zipIdx =
    transferPrefix ++ [(senderWrite, 30), (recipientWrite, 31), (memoPush, 32)] := by
  unfold transferPrefix senderWrite recipientWrite memoPush transferEntry
  with_unfolding_all rfl

private theorem source_unguarded :
    transferEntry.effectGuards[30]?.getD none = none ∧
    transferEntry.effectGuards[31]?.getD none = none ∧
    transferEntry.effectGuards[32]?.getD none = none := by
  constructor
  · unfold transferEntry
    with_unfolding_all rfl
  constructor
  · unfold transferEntry
    with_unfolding_all rfl
  · unfold transferEntry
    with_unfolding_all rfl

private theorem guards_aligned :
    (transferEntry.effectGuards.isEmpty ||
      transferEntry.effectGuards.length == transferEntry.effects.length) = _root_.Bool.true := by
  unfold transferEntry
  with_unfolding_all rfl

private theorem has_guard :
    transferEntry.effectGuards.all Option.isNone = _root_.Bool.false := by
  unfold transferEntry
  with_unfolding_all rfl

private def retainedNames : List String :=
  ["accountId", "recipient", "result.nextOwnerC1X", "result.nextOwnerC1Y",
   "result.nextOwnerC2X", "result.nextOwnerC2Y", "result.nextRecipientC1X",
   "result.nextRecipientC1Y", "result.nextRecipientC2X", "result.nextRecipientC2Y",
   "result.memoX", "result.memoY", "result.memoAmount"]

private def retains (initial : EvalEnv) (frame : Frame) : Prop :=
  ∀ name ∈ retainedNames, ∀ value, initial.lookup name = some value →
    frame.1.lookup name = some value

private def keepsNames : Effect → _root_.Bool
  | .readCell _ destination _ | .memberPath _ destination _ |
      .counterRead _ destination _ => !(retainedNames.contains destination)
  | .readCompositePath .. | .require .. | .listReset .. |
      .counterReset .. | .counterAdjust .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem prefix_keeps_names :
    transferPrefix.all (fun item => keepsNames item.1) = _root_.Bool.true := by
  unfold transferPrefix transferEntry
  with_unfolding_all rfl

private theorem retains_cons {initial : EvalEnv} {frame : Frame}
    (kept : retains initial frame) (destination : String) (value : Value)
    (fresh : (!retainedNames.contains destination) = _root_.Bool.true) :
    retains initial ((destination, value) :: frame.1, frame.2) := by
  intro name belongs old fromInitial
  have different : name ≠ destination := by
    intro equal
    subst name
    simp at fresh
    exact fresh belongs
  dsimp only
  rw [List.lookup_cons, beq_false_of_ne different]
  exact kept name belongs old fromInitial

private theorem retains_append {initial : EvalEnv} {frame : Frame}
    (kept : retains initial frame) (extra : EvalEnv) :
    retains initial (frame.1 ++ extra, frame.2) := by
  intro name belongs value fromInitial
  dsimp only
  rw [List.lookup_append, kept name belongs value fromInitial]
  rfl

/-- The sender balance path resolves to the supplied account identifier. -/
private theorem sender_path (ctx : EvalContext) (env : EvalEnv) (span : SourceSpan)
    (account : List Nat) (keys : List Value)
    (input : env.lookup "accountId" = some (.bytes 32 account))
    (evaluated : (mint_semantics_helper% evaluatePath) ctx env
      [.mk (.bytes 32) (.disclose span (.ref "accountId"))] = .ok keys) :
    keys = [.bytes 32 account] := by
  change ([_].mapM (fun key : PathKey => match key with
    | .mk ty expression => do
      let value ← expression.eval ctx env
      if !(mint_semantics_helper% canonical) ctx ty value then
        throw "noncanonical nested map key"
      pure (Value.pack ty value))) = (Except.ok keys : Except String _) at evaluated
  cases valid : (32 == 32 && account.length == 32 && account.all (· ≤ 255)) <;>
    cases flag : (mint_semantics_helper% canonical) ctx (.bytes 32) account <;>
    simp only [List.mapM_cons, List.mapM_nil, Expr.eval, input, Value.as, valid, flag,
      pure_bind, ite_true, ite_false, _root_.Bool.false_eq_true, _root_.Bool.not_true,
      _root_.Bool.not_false] at evaluated <;>
    cases evaluated
  rfl

private theorem suffix_source (ctx : EvalContext) (items : List (Effect × Nat))
    (step : Step) (initial : Frame)
    (same : ∀ item ∈ items, ∀ frame,
      step item frame = ForInStep.yield <$>
        runEffectWithEnv ctx item.1 frame.1 frame.2) :
    forIn items initial step =
      runEffectsWithEnv ctx (items.map Prod.fst) initial.1 initial.2 := by
  induction items generalizing initial with
  | nil => cases initial; rfl
  | cons item rest ih =>
    rw [List.forIn_cons, same item List.mem_cons_self]
    change _ = (runEffectWithEnv ctx item.1 initial.1 initial.2).bind
      (fun frame => runEffectsWithEnv ctx (rest.map Prod.fst) frame.1 frame.2)
    cases runEffectWithEnv ctx item.1 initial.1 initial.2 with
    | error => rfl
    | ok next =>
      exact ih next (fun x h => same x (List.mem_cons_of_mem item h))

set_option maxHeartbeats 3000000

/-- The production transfer reaches its three unconditional final effects in
order. The prefix still contains the registration, old-ciphertext and epoch
checks, so a successful suffix follows those checks. -/
theorem successful_suffix (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs preEnv preState senderEnv senderState recipientEnv recipientState memoEnv,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      retains (circuitOutputs ++ env) (preEnv, preState) ∧
      runEffectWithEnv ctx senderWrite preEnv preState = .ok (senderEnv, senderState) ∧
      runEffectWithEnv ctx recipientWrite senderEnv senderState =
        .ok (recipientEnv, recipientState) ∧
      runEffectWithEnv ctx memoPush recipientEnv recipientState =
        .ok (memoEnv, next) := by
  obtain ⟨circuitOutputs, finalEnv, _, circuit, effects, _, _⟩ :=
    transfer_run_steps ctx env outputs state next run
  rw [runEffectsWithGuardsAndEnv, guards_aligned, has_guard] at effects
  change ((forIn (m := Except String) transferEntry.effects.zipIdx
    (circuitOutputs ++ env, transferInitial state) (_ : Step)) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _ at effects
  have project : (fun (frame : Frame) =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure, source_suffix] at effects
  obtain ⟨mid, preserved, tail⟩ := mint_forIn_suffix _ _ _ _ _
    (retains (circuitOutputs ++ env)) (by intro _ _ _ h; exact h) effects (by
      intro item belongs frame progress kept stepped
      rcases item with ⟨effect, index⟩
      have admitted := List.all_eq_true.mp prefix_keeps_names (effect,index) belongs
      cases effect <;> simp only [keepsNames, _root_.Bool.false_eq_true] at admitted
      all_goals
        dsimp only [Prod.fst, Prod.snd] at stepped
        generalize transferEntry.effectGuards[index]?.getD none = guard at stepped
        cases guard <;> simp only [Option.isSome, _root_.Bool.false_eq_true,
          ite_false, ite_true, bind_pure_comp, pure_bind] at stepped
      all_goals
        repeat' first
          | exact ⟨_, rfl, kept⟩
          | exact ⟨_, rfl, retains_cons kept _ _ admitted⟩
          | exact ⟨_, rfl, retains_append kept _⟩
          | contradiction
          | mint_peel_success stepped
          | split at stepped)
  obtain ⟨preEnv, preState⟩ := mid
  have ordinary : runEffectsWithEnv ctx [senderWrite, recipientWrite, memoPush]
      preEnv preState = .ok (finalEnv, next) := by
    refine (suffix_source ctx
      [(senderWrite, 30), (recipientWrite, 31), (memoPush, 32)] _
      (preEnv, preState) ?_).symm.trans tail
    ·
      intro item belongs current
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with equal | equal | equal <;> cases equal
      all_goals
        dsimp only [Prod.fst, Prod.snd]
        first | rw [source_unguarded.1] | rw [source_unguarded.2.1] |
          rw [source_unguarded.2.2]
        first | rw [sender_shape] | rw [recipient_shape] | rw [memo_shape]
        dsimp [runEffectWithEnv, Option.isSome, Pure.pure, Except.pure,
          Functor.map, Except.map, Bind.bind, Except.bind]
        repeat' first | rfl | contradiction | split
  simp only [runEffectsWithEnv, List.foldlM_cons, List.foldlM_nil,
    bind_pure] at ordinary
  change (runEffectWithEnv ctx senderWrite preEnv preState >>= fun sender =>
    runEffectWithEnv ctx recipientWrite sender.1 sender.2 >>= fun recipient =>
    runEffectWithEnv ctx memoPush recipient.1 recipient.2) = .ok (finalEnv, next)
    at ordinary
  cases first : runEffectWithEnv ctx senderWrite preEnv preState with
  | error message => rw [first] at ordinary; contradiction
  | ok sender =>
    obtain ⟨senderEnv, senderState⟩ := sender
    rw [first] at ordinary
    simp only [Bind.bind, Except.bind] at ordinary
    cases second : runEffectWithEnv ctx recipientWrite senderEnv senderState with
    | error message => rw [second] at ordinary; contradiction
    | ok recipient =>
      obtain ⟨recipientEnv, recipientState⟩ := recipient
      rw [second] at ordinary
      simp only [] at ordinary
      cases third : runEffectWithEnv ctx memoPush recipientEnv recipientState with
      | error message => rw [third] at ordinary; contradiction
      | ok last =>
        obtain ⟨memoEnv, memoState⟩ := last
        rw [third] at ordinary
        cases ordinary
        exact ⟨circuitOutputs, preEnv, preState, senderEnv, senderState,
          recipientEnv, recipientState, finalEnv, circuit, preserved, first, second, third⟩

def spendableAt (state : LedgerState) (account : List Nat) : Option LedgerValue := do
  let .map entries ← state.trees.lookup "balances" | none
  entries.lookup (.bytes 32 account)

def spendableCiphertext (a b c d : Nat) : LedgerValue :=
  .composite (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    [.native a, .native b, .native c, .native d]

private theorem four_field_write (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name : String) (keys : List PathKey)
    (ty : Types.CompositeType) (key : Value) (a b c d : String)
    (w x y z : Nat)
    (path : (mint_semantics_helper% evaluatePath) ctx env keys = .ok [key])
    (aw : env.lookup a = some (.native w))
    (bx : env.lookup b = some (.native x))
    (cy : env.lookup c = some (.native y))
    (dz : env.lookup d = some (.native z))
    (success : runEffectWithEnv ctx
      (.writeCompositePath name keys ty
        [.mk .native (.ref a), .mk .native (.ref b),
         .mk .native (.ref c), .mk .native (.ref d)])
      env state = .ok (env', state')) :
    env' = env ∧ ∃ entries,
      state.trees.lookup name = some (.map entries) ∧
      state'.trees.lookup name = some (.map
        (updateAssoc key (.composite ty [.native w, .native x, .native y, .native z])
          entries)) := by
  dsimp only [runEffectWithEnv] at success
  mint_peel_success success
  rename_i evaluated evaluatedPath
  rw [path] at evaluatedPath
  cases evaluatedPath
  mint_peel_success success
  rename_i leaves evaluatedFields
  obtain ⟨tail1, rfl, eval1⟩ := mint_native_cons _ _ _ _ _ _ aw evaluatedFields
  obtain ⟨tail2, rfl, eval2⟩ := mint_native_cons _ _ _ _ _ _ bx eval1
  obtain ⟨tail3, rfl, eval3⟩ := mint_native_cons _ _ _ _ _ _ cy eval2
  obtain ⟨tail4, rfl, eval4⟩ := mint_native_cons _ _ _ _ _ _ dz eval3
  cases eval4
  split at success
  · rename_i root rootLookup
    split at success
    · rename_i updated written
      cases root <;> try (cases written; done)
      rename_i entries
      change some (.map (updateAssoc key
        (.composite ty [.native w, .native x, .native y, .native z]) entries)) =
        some updated at written
      cases written
      cases success
      exact ⟨rfl, entries, rootLookup, List.lookup_cons_self⟩
    · cases success
  · cases success

private theorem write_path_of_success (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name : String) (keys : List PathKey)
    (ty : Types.CompositeType) (fields : List LedgerFieldExpr)
    (success : runEffectWithEnv ctx (.writeCompositePath name keys ty fields) env state =
      .ok (env', state')) :
    ∃ selected, (mint_semantics_helper% evaluatePath) ctx env keys = .ok selected := by
  dsimp only [runEffectWithEnv] at success
  mint_peel_success success
  rename_i selected evaluated
  exact ⟨selected, evaluated⟩

/-- The selected sender write stores the four supplied circuit coordinates. -/
theorem sender_write_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (account : List Nat) (w x y z : Nat)
    (address : env.lookup "accountId" = some (.bytes 32 account))
    (wInput : env.lookup "result.nextOwnerC1X" = some (.native w))
    (xInput : env.lookup "result.nextOwnerC1Y" = some (.native x))
    (yInput : env.lookup "result.nextOwnerC2X" = some (.native y))
    (zInput : env.lookup "result.nextOwnerC2Y" = some (.native z))
    (success : runEffectWithEnv ctx senderWrite env state = .ok (env', state')) :
    env' = env ∧ spendableAt state' account = some (spendableCiphertext w x y z) := by
  rw [sender_shape] at success
  obtain ⟨selected, path⟩ := write_path_of_success ctx env env' state state'
    "balances" _ _ _ success
  have accountKey := sender_path ctx env _ account selected address path
  subst selected
  obtain ⟨envEq, entries, _, written⟩ := four_field_write ctx env env' state state'
    "balances" _ _ (.bytes 32 account)
    "result.nextOwnerC1X" "result.nextOwnerC1Y"
    "result.nextOwnerC2X" "result.nextOwnerC2Y"
    w x y z path wInput xInput yInput zInput success
  refine ⟨envEq, ?_⟩
  unfold spendableAt spendableCiphertext
  rw [written]
  change (updateAssoc (.bytes 32 account) _ entries).lookup (.bytes 32 account) = _
  have same : (Value.bytes 32 account == Value.bytes 32 account) =
      _root_.Bool.true := by
    change (32 == 32 && account == account) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

/-- The selected recipient write stores the four supplied circuit coordinates. -/
theorem recipient_write_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (recipient : List Nat) (w x y z : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (wInput : env.lookup "result.nextRecipientC1X" = some (.native w))
    (xInput : env.lookup "result.nextRecipientC1Y" = some (.native x))
    (yInput : env.lookup "result.nextRecipientC2X" = some (.native y))
    (zInput : env.lookup "result.nextRecipientC2Y" = some (.native z))
    (success : runEffectWithEnv ctx recipientWrite env state = .ok (env', state')) :
    env' = env ∧ mintPendingAt state' recipient =
      some (mintPendingCiphertext w x y z) := by
  rw [recipient_shape] at success
  obtain ⟨selected, path⟩ := write_path_of_success ctx env env' state state'
    "pending" _ _ _ success
  have recipientKey := mint_path_recipient ctx env _ recipient selected address path
  subst selected
  obtain ⟨envEq, entries, _, written⟩ := four_field_write ctx env env' state state'
    "pending" _ _ (.bytes 32 recipient)
    "result.nextRecipientC1X" "result.nextRecipientC1Y"
    "result.nextRecipientC2X" "result.nextRecipientC2Y"
    w x y z path wInput xInput yInput zInput success
  refine ⟨envEq, ?_⟩
  unfold mintPendingAt mintPendingCiphertext
  rw [written]
  change (updateAssoc (.bytes 32 recipient) _ entries).lookup (.bytes 32 recipient) = _
  have same : (Value.bytes 32 recipient == Value.bytes 32 recipient) =
      _root_.Bool.true := by
    change (32 == 32 && recipient == recipient) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

private theorem tree_lookup_other (entries : List (String × LedgerValue))
    (written query : String) (payload : LedgerValue) (different : query ≠ written) :
    (updateAssoc written payload entries).lookup query = entries.lookup query := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne different]
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨name, value⟩ := pair
    by_cases same : name = written
    · subst name
      simpa [List.lookup_cons, beq_false_of_ne different] using ih
    · simp only [List.filter_cons, beq_false_of_ne same, _root_.Bool.not_false,
        ite_true, List.lookup_cons]
      exact congrArg (fun tail => match query == name with
        | .true => some value
        | .false => tail) ih

private theorem composite_write_tree_frame (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name : String) (keys : List PathKey)
    (ty : Types.CompositeType) (fields : List LedgerFieldExpr)
    (success : runEffectWithEnv ctx (.writeCompositePath name keys ty fields) env state =
      .ok (env', state')) :
    ∃ updated, state'.trees = updateAssoc name updated state.trees := by
  dsimp only [runEffectWithEnv] at success
  repeat' first
    | exact ⟨_, rfl⟩
    | contradiction
    | mint_peel_success success
    | split at success

private theorem composite_write_other (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name query : String) (keys : List PathKey)
    (ty : Types.CompositeType) (fields : List LedgerFieldExpr)
    (different : query ≠ name)
    (success : runEffectWithEnv ctx (.writeCompositePath name keys ty fields) env state =
      .ok (env', state')) :
    state'.trees.lookup query = state.trees.lookup query := by
  obtain ⟨updated, shape⟩ := composite_write_tree_frame ctx env env' state state'
    name keys ty fields success
  rw [shape]
  exact tree_lookup_other _ _ _ _ different

private theorem recipient_write_preserves_balances (ctx : EvalContext)
    (env env' : EvalEnv) (state state' : LedgerState)
    (success : runEffectWithEnv ctx recipientWrite env state = .ok (env', state')) :
    state'.trees.lookup "balances" = state.trees.lookup "balances" := by
  rw [recipient_shape] at success
  exact composite_write_other ctx env env' state state' "pending" "balances"
    _ _ _ (by decide) success

private theorem list_push_tree_frame (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name : String) (keys : List PathKey)
    (ty : Types.CompositeType) (fields : List LedgerFieldExpr)
    (success : runEffectWithEnv ctx (.listPushFront name keys ty fields) env state =
      .ok (env', state')) :
    ∃ updated, state'.trees = updateAssoc name updated state.trees := by
  dsimp only [runEffectWithEnv] at success
  repeat' first
    | exact ⟨_, rfl⟩
    | contradiction
    | mint_peel_success success
    | split at success

/-- Appending the recipient memo preserves the sender and recipient ciphertext
trees. Its source effect targets only the memo tree. -/
theorem memo_push_preserves_ciphertext_trees (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState)
    (success : runEffectWithEnv ctx memoPush env state = .ok (env', state')) :
    state'.trees.lookup "balances" = state.trees.lookup "balances" ∧
    state'.trees.lookup "pending" = state.trees.lookup "pending" := by
  rw [memo_shape] at success
  obtain ⟨updated, shape⟩ := list_push_tree_frame ctx env env' state state'
    "memos" _ _ _ success
  rw [shape]
  exact ⟨tree_lookup_other _ _ _ _ (by decide),
    tree_lookup_other _ _ _ _ (by decide)⟩

/-- Circuit outputs and call inputs that the guarded effects consume. This
states coordinate values, not a ledger transition. -/
structure TransferWriteBindings (env : EvalEnv) (account recipient : List Nat)
    (owner1 owner2 recipient1 recipient2 : Nat × Nat) : Prop where
  accountId : env.lookup "accountId" = some (.bytes 32 account)
  recipientId : env.lookup "recipient" = some (.bytes 32 recipient)
  ownerC1X : env.lookup "result.nextOwnerC1X" = some (.native owner1.1)
  ownerC1Y : env.lookup "result.nextOwnerC1Y" = some (.native owner1.2)
  ownerC2X : env.lookup "result.nextOwnerC2X" = some (.native owner2.1)
  ownerC2Y : env.lookup "result.nextOwnerC2Y" = some (.native owner2.2)
  recipientC1X : env.lookup "result.nextRecipientC1X" = some (.native recipient1.1)
  recipientC1Y : env.lookup "result.nextRecipientC1Y" = some (.native recipient1.2)
  recipientC2X : env.lookup "result.nextRecipientC2X" = some (.native recipient2.1)
  recipientC2Y : env.lookup "result.nextRecipientC2Y" = some (.native recipient2.2)

private theorem prefix_write_bindings {initial : EvalEnv} {frame : Frame}
    {account recipient : List Nat} {owner1 owner2 recipient1 recipient2 : Nat × Nat}
    (kept : retains initial frame)
    (bindings : TransferWriteBindings initial account recipient
      owner1 owner2 recipient1 recipient2) :
    TransferWriteBindings frame.1 account recipient owner1 owner2 recipient1 recipient2 := by
  exact ⟨kept _ (by decide) _ bindings.accountId,
    kept _ (by decide) _ bindings.recipientId,
    kept _ (by decide) _ bindings.ownerC1X,
    kept _ (by decide) _ bindings.ownerC1Y,
    kept _ (by decide) _ bindings.ownerC2X,
    kept _ (by decide) _ bindings.ownerC2Y,
    kept _ (by decide) _ bindings.recipientC1X,
    kept _ (by decide) _ bindings.recipientC1Y,
    kept _ (by decide) _ bindings.recipientC2X,
    kept _ (by decide) _ bindings.recipientC2Y⟩

/-- Every successful source transfer with these actual circuit output
coordinates writes exactly the sender and recipient ciphertexts. The final
memo append leaves both records intact, and totalSupply is unchanged. -/
theorem transfer_written_ciphertexts (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (account recipient : List Nat)
    (owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (bindings : ∀ circuitOutputs,
      transferEntry.circuit.run ctx env = .ok circuitOutputs →
      TransferWriteBindings (circuitOutputs ++ env) account recipient
        owner1 owner2 recipient1 recipient2)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" ∧
    spendableAt next account = some (spendableCiphertext
      owner1.1 owner1.2 owner2.1 owner2.2) ∧
    mintPendingAt next recipient = some (mintPendingCiphertext
      recipient1.1 recipient1.2 recipient2.1 recipient2.2) := by
  obtain ⟨circuitOutputs, preEnv, preState, senderEnv, senderState,
    recipientEnv, recipientState, memoEnv, circuit, kept, senderRun, recipientRun,
    memoRun⟩ := successful_suffix ctx env outputs state next run
  have input := prefix_write_bindings kept (bindings circuitOutputs circuit)
  obtain ⟨senderEnvEq, senderStored⟩ := sender_write_lookup ctx preEnv senderEnv
    preState senderState account owner1.1 owner1.2 owner2.1 owner2.2
    input.accountId input.ownerC1X input.ownerC1Y input.ownerC2X input.ownerC2Y
    senderRun
  subst senderEnv
  obtain ⟨recipientEnvEq, recipientStored⟩ := recipient_write_lookup ctx preEnv
    recipientEnv senderState recipientState recipient recipient1.1 recipient1.2
    recipient2.1 recipient2.2 input.recipientId input.recipientC1X input.recipientC1Y
    input.recipientC2X input.recipientC2Y recipientRun
  subst recipientEnv
  have recipientFrame := recipient_write_preserves_balances ctx preEnv preEnv
    senderState recipientState recipientRun
  have memoFrame := memo_push_preserves_ciphertext_trees ctx preEnv memoEnv
    recipientState next memoRun
  refine ⟨transfer_preserves_supply ctx env outputs state next run, ?_, ?_⟩
  · unfold spendableAt at senderStored ⊢
    rw [memoFrame.1, recipientFrame]
    exact senderStored
  · unfold mintPendingAt at recipientStored ⊢
    rw [memoFrame.2]
    exact recipientStored

/-- A failed source call exposes no successor state, including after an
intermediate memo reset, epoch increment or ciphertext write fails. -/
theorem transfer_error_no_successor (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (message : String)
    (failed : transferEntry.run ctx env state = .error message) :
    ∀ outputs next, transferEntry.run ctx env state ≠ .ok (outputs, next) := by
  intro outputs next committed
  rw [failed] at committed
  cases committed

end OpenZeppelinPort.ConfidentialTokenTransferLedger
