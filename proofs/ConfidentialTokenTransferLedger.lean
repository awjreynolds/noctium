import proofs.ConfidentialTokenTransferConservation
import proofs.ConfidentialTokenMintPending
import Noctium.Verification.SourceEffects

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
private def epochAdjust := transferEntry.effects[27]'(by decide)
private def epochRead := transferEntry.effects[28]'(by decide)
private def epochCheck := transferEntry.effects[29]'(by decide)

private theorem epoch_adjust_shape : epochAdjust =
    .counterAdjust "creditEpochs"
      [.mk (.bytes 32) (.disclose
        { file := "examples/openzeppelin/ConfidentialToken.lean", line := 671, column := 28 }
        (.ref "recipient"))]
      _root_.Bool.false (.uint (2 ^ 32 - 1) 1) := by
  unfold epochAdjust transferEntry
  with_unfolding_all rfl

private theorem epoch_read_shape : epochRead =
    .counterRead "creditEpochs" "actualEpoch"
      [.mk (.bytes 32) (.disclose
        { file := "examples/openzeppelin/ConfidentialToken.lean", line := 672, column := 23 }
        (.ref "recipient"))] := by
  unfold epochRead transferEntry
  with_unfolding_all rfl

private theorem epoch_check_shape : epochCheck =
    .require (.eq (.ref "actualEpoch" : Expr (.uint (2 ^ 64 - 1)))
      (.ref "epoch")) := by
  unfold epochCheck transferEntry
  with_unfolding_all rfl

private theorem epoch_guards_absent :
    transferEntry.effectGuards[27]?.getD none = none ∧
    transferEntry.effectGuards[28]?.getD none = none ∧
    transferEntry.effectGuards[29]?.getD none = none := by
  constructor
  · unfold transferEntry
    with_unfolding_all rfl
  constructor
  · unfold transferEntry
    with_unfolding_all rfl
  · unfold transferEntry
    with_unfolding_all rfl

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

private def beforeEpoch := transferEntry.effects.zipIdx.take 27

def runBeforeWrites (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) : Except String Frame :=
  runEffectsWithGuardsAndEnv ctx (transferEntry.effects.take 30)
    (transferEntry.effectGuards.take 30) env state

def runBeforeEpoch (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) : Except String Frame :=
  runEffectsWithGuardsAndEnv ctx (transferEntry.effects.take 27)
    (transferEntry.effectGuards.take 27) env state

private theorem source_epoch_suffix : transferEntry.effects.zipIdx =
    beforeEpoch ++ [(epochAdjust, 27), (epochRead, 28), (epochCheck, 29),
      (senderWrite, 30), (recipientWrite, 31), (memoPush, 32)] := by
  unfold beforeEpoch epochAdjust epochRead epochCheck senderWrite recipientWrite memoPush
    transferEntry
  with_unfolding_all rfl

theorem source_conditional_resets :
    (transferEntry.effectGuards[24]?.getD none).isSome = _root_.Bool.true ∧
    (transferEntry.effectGuards[26]?.getD none).isSome = _root_.Bool.true := by
  constructor <;> unfold transferEntry <;> with_unfolding_all rfl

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
  ["accountId", "recipient", "epoch", "result.nextOwnerC1X", "result.nextOwnerC1Y",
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

private theorem before_epoch_keeps_names :
    beforeEpoch.all (fun item => keepsNames item.1) = _root_.Bool.true := by
  unfold beforeEpoch transferEntry
  with_unfolding_all rfl

private theorem before_epoch_zip :
    beforeEpoch = (transferEntry.effects.take 27).zipIdx := by
  unfold beforeEpoch transferEntry
  with_unfolding_all rfl

private theorem before_epoch_guards_aligned :
    ((transferEntry.effectGuards.take 27).isEmpty ||
      (transferEntry.effectGuards.take 27).length ==
        (transferEntry.effects.take 27).length) = _root_.Bool.true := by
  unfold transferEntry
  with_unfolding_all rfl

private theorem before_epoch_has_guard :
    (transferEntry.effectGuards.take 27).all Option.isNone = _root_.Bool.false := by
  unfold transferEntry
  with_unfolding_all rfl

private theorem prefix_index_lt (count : Nat) {item : Effect × Nat}
    (belongs : item ∈ transferEntry.effects.zipIdx.take count) : item.2 < count := by
  rw [List.mem_take_iff_getElem] at belongs
  obtain ⟨i, iLt, selected⟩ := belongs
  have iLtFull : i < (transferEntry.effects.zipIdx).length :=
    Nat.lt_of_lt_of_le iLt (Nat.min_le_right count _)
  have indexEq := congrArg Prod.snd selected
  rw [List.getElem_zipIdx iLtFull] at indexEq
  simp only [Nat.zero_add] at indexEq
  omega

private theorem prefix_guard_at (count : Nat) {effect : Effect} {index : Nat}
    (belongs : (effect, index) ∈ transferEntry.effects.zipIdx.take count) :
    (transferEntry.effectGuards.take count)[index]?.getD none =
      transferEntry.effectGuards[index]?.getD none := by
  have indexLt : index < count := by
    simpa using prefix_index_lt count belongs
  simp [indexLt]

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

private theorem active_retains (ctx : EvalContext) (initial : EvalEnv) (frame after : Frame)
    (effect : Effect) (admitted : keepsNames effect = _root_.Bool.true)
    (kept : retains initial frame)
    (active : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok after) : retains initial after := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [keepsNames, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only at active
    repeat' first
      | exact kept
      | exact retains_cons kept _ _ admitted
      | exact retains_append kept _
      | contradiction
      | mint_peel_success active
      | split at active

private theorem step_retains (ctx : EvalContext) (initial : EvalEnv) (frame after : Frame)
    (effect : Effect) (guard : Option (Expr .bool))
    (admitted : keepsNames effect = _root_.Bool.true)
    (supported : transferGuardAllowed effect guard = _root_.Bool.true)
    (kept : retains initial frame)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok after) : retains initial after := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact active_retains ctx initial frame after effect admitted kept success
  | some condition =>
    cases effect <;> simp [transferGuardAllowed] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at success
      repeat' first
        | exact kept
        | (apply active_retains ctx initial frame _ _ admitted kept; assumption)
        | contradiction
        | mint_peel_success success
        | split at success

private theorem suffix_source (ctx : EvalContext) (items : List (Effect × Nat))
    (step : Step) (initial : Frame)
    (same : ∀ item ∈ items, ∀ frame,
      step item frame = ForInStep.yield <$>
        runEffectWithEnv (mintEffectContext ctx) item.1 frame.1 frame.2) :
    forIn items initial step =
      runEffectsWithEnv (mintEffectContext ctx) (items.map Prod.fst) initial.1 initial.2 := by
  induction items generalizing initial with
  | nil => cases initial; rfl
  | cons item rest ih =>
    rw [List.forIn_cons, same item List.mem_cons_self]
    rw [List.map_cons, Verification.SourceEffects.runEffectsWithEnv_cons_unpaged
      (mintEffectContext ctx) rfl rfl]
    cases runEffectWithEnv (mintEffectContext ctx) item.1 initial.1 initial.2 with
    | error => rfl
    | ok next =>
      exact ih next (fun x h => same x (List.mem_cons_of_mem item h))

private theorem forIn_prefix_result {α β : Type} (before afterItems : List α)
    (step : α → β → Except String (ForInStep β)) (invariant : β → Prop)
    (initial final : β) (start : invariant initial)
    (success : forIn (before ++ afterItems) initial step = .ok final)
    (preserves : ∀ item ∈ before, ∀ current next, invariant current →
      step item current = .ok next → ∃ after, next = .yield after ∧ invariant after) :
    ∃ middle, invariant middle ∧ forIn before initial step = .ok middle ∧
      forIn afterItems middle step = .ok final := by
  induction before generalizing initial with
  | nil => exact ⟨initial, start, rfl, success⟩
  | cons item rest ih =>
    rw [List.cons_append, List.forIn_cons] at success
    cases stepped : step item initial with
    | error message => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      obtain ⟨after, rfl, holds⟩ := preserves item List.mem_cons_self initial next
        start stepped
      simp only [stepped, Bind.bind, Except.bind] at success
      obtain ⟨middle, middleInvariant, prefixRun, suffixRun⟩ := ih after holds success
        (fun current belongs =>
          preserves current (List.mem_cons_of_mem item belongs))
      have prefixRun' : forIn (item :: rest) initial step = .ok middle := by
        rw [List.forIn_cons, stepped]
        simpa only [Bind.bind, Except.bind] using prefixRun
      exact ⟨middle, middleInvariant, prefixRun', suffixRun⟩

private theorem forIn_congr_items {α β : Type} (items : List α) (initial : β)
    (left right : α → β → Except String (ForInStep β))
    (same : ∀ item ∈ items, ∀ current, left item current = right item current) :
    forIn items initial left = forIn items initial right := by
  induction items generalizing initial with
  | nil => rfl
  | cons item rest ih =>
    rw [List.forIn_cons, List.forIn_cons, same item List.mem_cons_self]
    cases stepped : right item initial with
    | error message => simp [Bind.bind, Except.bind]
    | ok next =>
      cases next with
      | done finished => simp [Bind.bind, Except.bind]
      | yield after =>
        simp only [Bind.bind, Except.bind]
        exact ih after (fun current belongs =>
          same current (List.mem_cons_of_mem item belongs))

private theorem ordinary_cons (ctx : EvalContext) (effect : Effect)
    (rest : List Effect) (env : EvalEnv) (state : LedgerState)
    (final : Frame)
    (success : runEffectsWithEnv ctx (effect :: rest) env state = .ok final) :
    ∃ nextEnv nextState,
      runEffectWithEnv ctx effect env state = .ok (nextEnv, nextState) ∧
      runEffectsWithEnv ctx rest nextEnv nextState = .ok final := by
  rw [Verification.SourceEffects.runEffectsWithEnv_cons] at success
  obtain ⟨⟨nextEnv, nextState⟩, headOk, tailOk⟩ := MintTrace.bind_ok success
  refine ⟨nextEnv, nextState, ?_, tailOk⟩
  unfold runEffectsWithEnv at headOk
  rw [List.foldlM_cons] at headOk
  obtain ⟨result, single, doneRun⟩ := MintTrace.bind_ok headOk
  change Except.ok result = Except.ok (nextEnv, nextState) at doneRun
  cases doneRun
  exact (MintTrace.bind_ok single).choose_spec.2

set_option maxHeartbeats 3000000

/-- The production transfer reaches its three unconditional final effects in
order. The prefix still contains the registration, old-ciphertext and epoch
checks, so a successful suffix follows those checks. -/
theorem successful_suffix (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs preEnv preState senderEnv senderState recipientEnv recipientState memoEnv,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      runBeforeWrites (mintEffectContext ctx) (circuitOutputs ++ env) (transferInitial state) =
        .ok (preEnv, preState) ∧
      retains (circuitOutputs ++ env) (preEnv, preState) ∧
      runEffectWithEnv (mintEffectContext ctx) senderWrite preEnv preState = .ok (senderEnv, senderState) ∧
      runEffectWithEnv (mintEffectContext ctx) recipientWrite senderEnv senderState =
        .ok (recipientEnv, recipientState) ∧
      runEffectWithEnv (mintEffectContext ctx) memoPush recipientEnv recipientState =
        .ok (memoEnv, next) := by
  obtain ⟨circuitOutputs, finalEnv, _, circuit, effects, _, _⟩ :=
    transfer_run_steps ctx env outputs state next run
  rw [runEffectsWithGuardsAndEnv, guards_aligned, has_guard] at effects
  simp only [ite_true] at effects
  mint_peel_success effects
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
  obtain ⟨mid, preserved, prefixLoop, tail⟩ := forIn_prefix_result transferPrefix
    [(senderWrite, 30), (recipientWrite, 31), (memoPush, 32)] _
    (retains (circuitOutputs ++ env)) (circuitOutputs ++ env, transferInitial state)
    (finalEnv, next) (by intro _ _ _ h; exact h) effects (by
      intro item belongs frame progress kept stepped
      rcases item with ⟨effect, index⟩
      have admitted := List.all_eq_true.mp prefix_keeps_names (effect,index) belongs
      have supported := List.all_eq_true.mp transfer_guard_shape (effect, index)
        (List.mem_of_mem_take belongs)
      dsimp only [Prod.fst, Prod.snd] at stepped supported
      obtain ⟨after, active, yielded⟩ := MintTrace.bind_ok stepped
      cases yielded
      exact ⟨_, rfl, step_retains (mintEffectContext ctx) _ frame after effect _
        admitted supported kept active⟩)
  obtain ⟨preEnv, preState⟩ := mid
  have sourcePrefix : runBeforeWrites (mintEffectContext ctx) (circuitOutputs ++ env)
      (transferInitial state) = .ok (preEnv, preState) := by
    unfold runBeforeWrites
    rw [runEffectsWithGuardsAndEnv]
    have aligned : ((transferEntry.effectGuards.take 30).isEmpty ||
        (transferEntry.effectGuards.take 30).length == (transferEntry.effects.take 30).length) =
        _root_.Bool.true := by with_unfolding_all rfl
    have guarded : (transferEntry.effectGuards.take 30).all Option.isNone =
        _root_.Bool.false := by with_unfolding_all rfl
    have indices : (transferEntry.effects.take 30).zipIdx = transferPrefix := by
      with_unfolding_all rfl
    rw [aligned, guarded, indices]
    change ((forIn (m := Except String) transferPrefix
      (circuitOutputs ++ env, transferInitial state) (_ : Step)) >>= fun
        (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _

    have project : (fun (frame : Frame) =>
        (pure (frame.1, frame.2) : Except String Frame)) =
        (pure : Frame → Except String Frame) := by
      funext frame
      cases frame
      rfl
    rw [project, bind_pure, ← prefixLoop]
    apply forIn_congr_items
    intro item belongs frame
    rcases item with ⟨effect, index⟩
    dsimp only
    rw [prefix_guard_at 30 belongs]
  have ordinary : runEffectsWithEnv (mintEffectContext ctx) [senderWrite, recipientWrite, memoPush]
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
        rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
        mint_unfold_semantics runGuardedActiveEffect
        mint_unfold_semantics protectPagedEffect
        dsimp [Effect.writeTarget, mintEffectContext, runEffectWithEnv, Option.isSome, Pure.pure, Except.pure,
          Functor.map, Except.map, Bind.bind, Except.bind]
        repeat' first | rfl | contradiction | split
  obtain ⟨senderEnv, senderState, first, rest⟩ := ordinary_cons (mintEffectContext ctx)
    senderWrite [recipientWrite, memoPush] preEnv preState (finalEnv, next) ordinary
  obtain ⟨recipientEnv, recipientState, second, rest⟩ := ordinary_cons (mintEffectContext ctx)
    recipientWrite [memoPush] senderEnv senderState (finalEnv, next) rest
  obtain ⟨memoEnv, memoState, third, doneRun⟩ := ordinary_cons (mintEffectContext ctx)
    memoPush [] recipientEnv recipientState (finalEnv, next) rest
  change Except.ok (memoEnv, memoState) = Except.ok (finalEnv, next) at doneRun
  cases doneRun
  exact ⟨circuitOutputs, preEnv, preState, senderEnv, senderState,
    recipientEnv, recipientState, finalEnv, circuit, sourcePrefix, preserved, first, second, third⟩

/-- A successful source call links the exact effects before index 27 to the
pre-adjust frame, then executes its checked epoch suffix. -/
private theorem successful_epoch_source_parts (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs preEnv preState finalEnv,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      retains (circuitOutputs ++ env) (preEnv, preState) ∧
      runBeforeEpoch (mintEffectContext ctx) (circuitOutputs ++ env) (transferInitial state) =
        .ok (preEnv, preState) ∧
      runEffectsWithEnv (mintEffectContext ctx)
        [epochAdjust, epochRead, epochCheck, senderWrite, recipientWrite, memoPush]
        preEnv preState = .ok (finalEnv, next) := by
  obtain ⟨circuitOutputs, finalEnv, _, circuit, effects, _, _⟩ :=
    transfer_run_steps ctx env outputs state next run
  rw [runEffectsWithGuardsAndEnv, guards_aligned, has_guard] at effects
  simp only [ite_true] at effects
  mint_peel_success effects
  change ((forIn (m := Except String) transferEntry.effects.zipIdx
    (circuitOutputs ++ env, transferInitial state) (_ : Step)) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _ at effects
  have project : (fun (frame : Frame) =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure, source_epoch_suffix] at effects
  obtain ⟨mid, preserved, prefixLoop, tail⟩ := forIn_prefix_result
    beforeEpoch
      [(epochAdjust, 27), (epochRead, 28), (epochCheck, 29),
        (senderWrite, 30), (recipientWrite, 31), (memoPush, 32)]
      _ (retains (circuitOutputs ++ env))
      (circuitOutputs ++ env, transferInitial state) (finalEnv, next)
      (by intro _ _ _ h; exact h) effects (by
      intro item belongs frame progress kept stepped
      rcases item with ⟨effect, index⟩
      have admitted := List.all_eq_true.mp before_epoch_keeps_names (effect,index) belongs
      have supported := List.all_eq_true.mp transfer_guard_shape (effect, index)
        (List.mem_of_mem_take belongs)
      dsimp only [Prod.fst, Prod.snd] at stepped supported
      obtain ⟨after, active, yielded⟩ := MintTrace.bind_ok stepped
      cases yielded
      exact ⟨_, rfl, step_retains (mintEffectContext ctx) _ frame after effect _
        admitted supported kept active⟩)
  obtain ⟨preEnv, preState⟩ := mid
  have sourcePrefix : runBeforeEpoch (mintEffectContext ctx) (circuitOutputs ++ env)
      (transferInitial state) = .ok (preEnv, preState) := by
    unfold runBeforeEpoch
    rw [runEffectsWithGuardsAndEnv, before_epoch_guards_aligned,
      before_epoch_has_guard, ← before_epoch_zip]
    change ((forIn (m := Except String) beforeEpoch
      (circuitOutputs ++ env, transferInitial state) (_ : Step)) >>= fun
        (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _

    have project : (fun (frame : Frame) =>
        (pure (frame.1, frame.2) : Except String Frame)) =
        (pure : Frame → Except String Frame) := by
      funext frame
      cases frame
      rfl
    rw [project, bind_pure, ← prefixLoop]
    apply forIn_congr_items
    intro item belongs frame
    rcases item with ⟨effect, index⟩
    dsimp only
    rw [prefix_guard_at 27 belongs]
  have ordinary : runEffectsWithEnv (mintEffectContext ctx)
      [epochAdjust, epochRead, epochCheck, senderWrite, recipientWrite, memoPush]
      preEnv preState = .ok (finalEnv, next) := by
    refine (suffix_source ctx
      [(epochAdjust, 27), (epochRead, 28), (epochCheck, 29),
        (senderWrite, 30), (recipientWrite, 31), (memoPush, 32)] _
      (preEnv, preState) ?_).symm.trans tail
    intro item belongs current
    simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with equal | equal | equal | equal | equal | equal <;> cases equal
    all_goals
      dsimp only [Prod.fst, Prod.snd]
      first | rw [epoch_guards_absent.1] | rw [epoch_guards_absent.2.1] |
        rw [epoch_guards_absent.2.2] | rw [source_unguarded.1] |
        rw [source_unguarded.2.1] | rw [source_unguarded.2.2]
      first | rw [epoch_adjust_shape] | rw [epoch_read_shape] |
        rw [epoch_check_shape] | rw [sender_shape] | rw [recipient_shape] |
        rw [memo_shape]
      rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
      mint_unfold_semantics runGuardedActiveEffect
      mint_unfold_semantics protectPagedEffect
      dsimp [Effect.writeTarget, mintEffectContext, runEffectWithEnv, Option.isSome, Pure.pure, Except.pure,
        Functor.map, Except.map, Bind.bind, Except.bind]
      repeat' first | rfl | contradiction | split
  exact ⟨circuitOutputs, preEnv, preState, finalEnv, circuit, preserved,
    sourcePrefix, ordinary⟩

/-- A successful source call also reaches its unconditional credit epoch
increment, read and equality check before the final ciphertext writes. -/
theorem successful_epoch_suffix (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs preEnv preState finalEnv,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      retains (circuitOutputs ++ env) (preEnv, preState) ∧
      runEffectsWithEnv (mintEffectContext ctx)
        [epochAdjust, epochRead, epochCheck, senderWrite, recipientWrite, memoPush]
        preEnv preState = .ok (finalEnv, next) := by
  obtain ⟨circuitOutputs, preEnv, preState, finalEnv, circuit, kept, _, suffix⟩ :=
    successful_epoch_source_parts ctx env outputs state next run
  exact ⟨circuitOutputs, preEnv, preState, finalEnv, circuit, kept, suffix⟩

/-- Project the three epoch effects from the successful source suffix while
keeping the exact remaining sender, recipient and memo writes. -/
theorem successful_epoch_steps (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs preEnv preState adjustedEnv adjustedState readEnv readState
      checkedEnv checkedState finalEnv,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      retains (circuitOutputs ++ env) (preEnv, preState) ∧
      runEffectWithEnv (mintEffectContext ctx) epochAdjust preEnv preState =
        .ok (adjustedEnv, adjustedState) ∧
      runEffectWithEnv (mintEffectContext ctx) epochRead adjustedEnv adjustedState =
        .ok (readEnv, readState) ∧
      runEffectWithEnv (mintEffectContext ctx) epochCheck readEnv readState =
        .ok (checkedEnv, checkedState) ∧
      runEffectsWithEnv (mintEffectContext ctx) [senderWrite, recipientWrite, memoPush]
        checkedEnv checkedState = .ok (finalEnv, next) := by
  obtain ⟨circuitOutputs, preEnv, preState, finalEnv, circuit, kept, ordinary⟩ :=
    successful_epoch_suffix ctx env outputs state next run
  obtain ⟨adjustedEnv, adjustedState, adjustRun, rest⟩ := ordinary_cons (mintEffectContext ctx)
    epochAdjust [epochRead, epochCheck, senderWrite, recipientWrite, memoPush]
    preEnv preState (finalEnv, next) ordinary
  obtain ⟨readEnv, readState, readRun, rest⟩ := ordinary_cons (mintEffectContext ctx)
    epochRead [epochCheck, senderWrite, recipientWrite, memoPush]
    adjustedEnv adjustedState (finalEnv, next) rest
  obtain ⟨checkedEnv, checkedState, checkedRun, rest⟩ := ordinary_cons (mintEffectContext ctx)
    epochCheck [senderWrite, recipientWrite, memoPush]
    readEnv readState (finalEnv, next) rest
  exact ⟨circuitOutputs, preEnv, preState, adjustedEnv, adjustedState,
    readEnv, readState, checkedEnv, checkedState, finalEnv,
    circuit, kept, adjustRun, readRun, checkedRun, rest⟩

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

private theorem composite_write_preserves_env (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (name : String) (keys : List PathKey)
    (ty : Types.CompositeType) (fields : List LedgerFieldExpr)
    (success : runEffectWithEnv ctx (.writeCompositePath name keys ty fields) env state =
      .ok (env', state')) : env' = env := by
  dsimp only [runEffectWithEnv] at success
  repeat' first
    | rfl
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

private theorem write_suffix_preserves_epoch (ctx : EvalContext)
    (env finalEnv : EvalEnv) (state finalState : LedgerState)
    (success : runEffectsWithEnv ctx [senderWrite, recipientWrite, memoPush]
      env state = .ok (finalEnv, finalState)) :
    finalState.trees.lookup "creditEpochs" = state.trees.lookup "creditEpochs" := by
  obtain ⟨senderEnv, senderState, senderRun, rest⟩ := ordinary_cons ctx
    senderWrite [recipientWrite, memoPush] env state (finalEnv, finalState) success
  obtain ⟨recipientEnv, recipientState, recipientRun, rest⟩ := ordinary_cons ctx
    recipientWrite [memoPush] senderEnv senderState (finalEnv, finalState) rest
  obtain ⟨memoEnv, memoState, memoRun, doneRun⟩ := ordinary_cons ctx
    memoPush [] recipientEnv recipientState (finalEnv, finalState) rest
  have senderFrame : senderState.trees.lookup "creditEpochs" =
      state.trees.lookup "creditEpochs" := by
    rw [sender_shape] at senderRun
    exact composite_write_other ctx env senderEnv state senderState
      "balances" "creditEpochs" _ _ _ (by decide) senderRun
  have recipientFrame : recipientState.trees.lookup "creditEpochs" =
      senderState.trees.lookup "creditEpochs" := by
    rw [recipient_shape] at recipientRun
    exact composite_write_other ctx senderEnv recipientEnv senderState recipientState
      "pending" "creditEpochs" _ _ _ (by decide) recipientRun
  have memoFrame : memoState.trees.lookup "creditEpochs" =
      recipientState.trees.lookup "creditEpochs" := by
    rw [memo_shape] at memoRun
    obtain ⟨updated, shape⟩ := list_push_tree_frame ctx recipientEnv memoEnv
      recipientState memoState "memos" _ _ _ memoRun
    rw [shape]
    exact tree_lookup_other _ _ _ _ (by decide)
  have final : memoState = finalState := by
    change Except.ok (memoEnv, memoState) =
      Except.ok (finalEnv, finalState) at doneRun
    exact congrArg Prod.snd (Except.ok.inj doneRun)
  subst memoState
  exact memoFrame.trans (recipientFrame.trans senderFrame)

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
    recipientEnv, recipientState, memoEnv, circuit, _, kept, senderRun, recipientRun,
    memoRun⟩ := successful_suffix ctx env outputs state next run
  have input := prefix_write_bindings kept (bindings circuitOutputs circuit)
  obtain ⟨senderEnvEq, senderStored⟩ := sender_write_lookup (mintEffectContext ctx) preEnv senderEnv
    preState senderState account owner1.1 owner1.2 owner2.1 owner2.2
    input.accountId input.ownerC1X input.ownerC1Y input.ownerC2X input.ownerC2Y
    senderRun
  subst senderEnv
  obtain ⟨recipientEnvEq, recipientStored⟩ := recipient_write_lookup (mintEffectContext ctx) preEnv
    recipientEnv senderState recipientState recipient recipient1.1 recipient1.2
    recipient2.1 recipient2.2 input.recipientId input.recipientC1X input.recipientC1Y
    input.recipientC2X input.recipientC2Y recipientRun
  subst recipientEnv
  have recipientFrame := recipient_write_preserves_balances (mintEffectContext ctx) preEnv preEnv
    senderState recipientState recipientRun
  have memoFrame := memo_push_preserves_ciphertext_trees (mintEffectContext ctx) preEnv memoEnv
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

def memoAt (state : LedgerState) (recipient : List Nat) : Option LedgerValue := do
  let .map entries ← state.trees.lookup "memos" | none
  entries.lookup (.bytes 32 recipient)

def epochAt (state : LedgerState) (recipient : List Nat) : Option LedgerValue := do
  let .map entries ← state.trees.lookup "creditEpochs" | none
  entries.lookup (.bytes 32 recipient)

/-- The production memo push prepends its three circuit fields to the
recipient's list observed immediately before the push. -/
theorem memo_push_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (recipient : List Nat)
    (entries : List (Value × LedgerValue)) (old : List (List Value))
    (x y amount : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "memos" = some (.map entries))
    (prior : entries.lookup (.bytes 32 recipient) = some (.list old))
    (memoX : env.lookup "result.memoX" = some (.native x))
    (memoY : env.lookup "result.memoY" = some (.native y))
    (memoAmount : env.lookup "result.memoAmount" = some (.native amount))
    (success : runEffectWithEnv ctx memoPush env state = .ok (env', state')) :
    env' = env ∧ memoAt state' recipient =
      some (.list ([.native x, .native y, .native amount] :: old)) := by
  rw [memo_shape] at success
  simp only [runEffectWithEnv, root] at success
  mint_peel_success success
  rename_i selected path
  rw [mint_path_recipient ctx env _ recipient selected address path] at success
  mint_peel_success success
  rename_i leaves evaluated
  obtain ⟨tail1, rfl, eval1⟩ := mint_native_cons _ _ _ _ _ _ memoX evaluated
  obtain ⟨tail2, rfl, eval2⟩ := mint_native_cons _ _ _ _ _ _ memoY eval1
  obtain ⟨tail3, rfl, eval3⟩ := mint_native_cons _ _ _ _ _ _ memoAmount eval2
  cases eval3
  have selected : (mint_semantics_helper% treeLookup) (.map entries)
      [.bytes 32 recipient] = some (.list old) := by
    change (entries.lookup (.bytes 32 recipient)).bind some = _
    rw [prior]
    rfl
  have payload : (mint_semantics_helper% listPayloadAt) (.map entries)
      [.bytes 32 recipient] = .ok old := by
    conv => lhs; whnf
    rw [selected]
    rfl
  simp only [List.isEmpty_cons, _root_.Bool.false_eq_true, ite_false, payload,
    Bind.bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · rename_i updated written
      change some (.map (updateAssoc (.bytes 32 recipient)
        (.list ([.native x, .native y, .native amount] :: old)) entries)) =
        some updated at written
      cases written
      cases success
      refine ⟨rfl, ?_⟩
      unfold memoAt
      change (updateAssoc (.bytes 32 recipient) _ entries).lookup
        (.bytes 32 recipient) = _
      have same : (Value.bytes 32 recipient == Value.bytes 32 recipient) =
          _root_.Bool.true := by
        change (32 == 32 && recipient == recipient) = _root_.Bool.true
        simp
      rw [updateAssoc, List.lookup_cons, same]
    · cases success

structure TransferMemoBindings (env : EvalEnv) (recipient : List Nat)
    (x y amount : Nat) : Prop where
  recipientId : env.lookup "recipient" = some (.bytes 32 recipient)
  memoX : env.lookup "result.memoX" = some (.native x)
  memoY : env.lookup "result.memoY" = some (.native y)
  memoAmount : env.lookup "result.memoAmount" = some (.native amount)

/-- The pre-push state is linked to the actual source prefix and its two
ordered ciphertext writes. Supplying only a tree record is insufficient. -/
structure MemoSourceTrace (ctx : EvalContext) (env : EvalEnv)
    (state next : LedgerState) where
  circuitOutputs : EvalEnv
  preEnv : EvalEnv
  preState : LedgerState
  senderEnv : EvalEnv
  senderState : LedgerState
  recipientEnv : EvalEnv
  beforeMemo : LedgerState
  memoEnv : EvalEnv
  circuit : transferEntry.circuit.run ctx env = .ok circuitOutputs
  prefixRun : runBeforeWrites (mintEffectContext ctx) (circuitOutputs ++ env) (transferInitial state) =
    .ok (preEnv, preState)
  kept : retains (circuitOutputs ++ env) (preEnv, preState)
  sender : runEffectWithEnv (mintEffectContext ctx) senderWrite preEnv preState =
    .ok (senderEnv, senderState)
  recipient : runEffectWithEnv (mintEffectContext ctx) recipientWrite senderEnv senderState =
    .ok (recipientEnv, beforeMemo)
  memo : runEffectWithEnv (mintEffectContext ctx) memoPush recipientEnv beforeMemo =
    .ok (memoEnv, next)

/-- Every successful transfer supplies the actual pre-memo state and both
ciphertext writes. No intermediate-state witness is assumed. -/
theorem successful_memo_source_trace (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    Nonempty (MemoSourceTrace ctx env state next) := by
  obtain ⟨circuitOutputs, preEnv, preState, senderEnv, senderState, recipientEnv,
    beforeMemo, memoEnv, circuit, prefixRun, kept, sender, recipient, memo⟩ :=
    successful_suffix ctx env outputs state next run
  exact ⟨⟨circuitOutputs, preEnv, preState, senderEnv, senderState, recipientEnv,
    beforeMemo, memoEnv, circuit, prefixRun, kept, sender, recipient, memo⟩⟩

/-- With a prefix-linked pre-push state and its matching list record, the
successful source call fixes the exact final memo payload. -/
theorem transfer_memo_from_entering (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (recipient : List Nat) (x y amount : Nat)
    (trace : MemoSourceTrace ctx env state next)
    (bindings : TransferMemoBindings (trace.circuitOutputs ++ env)
      recipient x y amount)
    (entries : List (Value × LedgerValue)) (old : List (List Value))
    (root : trace.beforeMemo.trees.lookup "memos" = some (.map entries))
    (prior : entries.lookup (.bytes 32 recipient) = some (.list old))
    (_run : transferEntry.run ctx env state = .ok (outputs, next)) :
    memoAt next recipient =
      some (.list ([.native x, .native y, .native amount] :: old)) := by
  have address := trace.kept "recipient" (by decide) _ bindings.recipientId
  have xInput := trace.kept "result.memoX" (by decide) _ bindings.memoX
  have yInput := trace.kept "result.memoY" (by decide) _ bindings.memoY
  have amountInput := trace.kept "result.memoAmount" (by decide) _ bindings.memoAmount
  have senderRun := trace.sender
  rw [sender_shape] at senderRun
  have senderEnvEq := composite_write_preserves_env (mintEffectContext ctx) trace.preEnv trace.senderEnv
    trace.preState trace.senderState "balances" _ _ _ senderRun
  have recipientRun := trace.recipient
  rw [recipient_shape] at recipientRun
  have recipientEnvEq := composite_write_preserves_env (mintEffectContext ctx) trace.senderEnv
    trace.recipientEnv trace.senderState trace.beforeMemo "pending" _ _ _ recipientRun
  have memoRun := trace.memo
  rw [recipientEnvEq, senderEnvEq] at memoRun
  exact (memo_push_lookup (mintEffectContext ctx) trace.preEnv trace.memoEnv trace.beforeMemo next
    recipient entries old x y amount address root prior xInput yInput amountInput
    memoRun).2

private theorem counter_at (ctx : EvalContext)
    (entries : List (Value × LedgerValue)) (recipient : List Nat)
    (old value : Nat)
    (present : entries.lookup (.bytes 32 recipient) =
      some (.scalar (.uint (2 ^ 64 - 1) old)))
    (ok : (mint_semantics_helper% counterValueAt) ctx (.map entries)
      [.bytes 32 recipient] = .ok value) : value = old := by
  have selected : (mint_semantics_helper% treeLookup) (.map entries)
      [.bytes 32 recipient] = some (.scalar (.uint (2 ^ 64 - 1) old)) := by
    change (entries.lookup (.bytes 32 recipient)).bind some = _
    rw [present]
    rfl
  conv at ok => lhs; whnf
  rw [selected] at ok
  cases flag : (mint_semantics_helper% canonical) ctx (.uint (2 ^ 64 - 1)) old <;>
    simp only [Value.as, beq_self_eq_true, ite_true, flag, _root_.Bool.not_true,
      _root_.Bool.not_false, _root_.Bool.false_eq_true, ite_false] at ok <;> cases ok
  rfl

/-- The exact production effect at index 27 increments the selected recipient
counter by one after the guarded reset decision. -/
theorem epoch_adjust_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (recipient : List Nat)
    (entries : List (Value × LedgerValue)) (old : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) =
      some (.scalar (.uint (2 ^ 64 - 1) old)))
    (success : runEffectWithEnv ctx epochAdjust env state = .ok (env', state')) :
    old + 1 ≤ 2 ^ 64 - 1 ∧ env' = env ∧
    state'.trees.lookup "creditEpochs" = some (.map
      (updateAssoc (.bytes 32 recipient)
        (.scalar (.uint (2 ^ 64 - 1) (old + 1))) entries)) := by
  rw [epoch_adjust_shape] at success
  simp only [runEffectWithEnv, root] at success
  mint_peel_success success
  rename_i keys path
  rw [mint_path_recipient ctx env _ recipient keys address path] at success
  mint_peel_success success
  rename_i current currentEval
  have equal := counter_at ctx entries recipient old current present currentEval
  subst current
  mint_peel_success success
  rename_i amount amountEval
  have one : amount = 1 := by
    simp only [Expr.eval] at amountEval
    split at amountEval <;> cases amountEval
    rfl
  subst amount
  mint_peel_success success
  rename_i charged chargedEval
  change (do
    if old > (2 ^ 64 - 1) - 1 then throw "Counter addition overflow"
    pure (old + 1)) = (Except.ok charged : Except String Nat) at chargedEval
  split at chargedEval
  · cases chargedEval
  · cases chargedEval
    cases success
    refine ⟨by omega, rfl, ?_⟩
    simp [updateAssoc]

/-- The next source effect reads the counter that the increment wrote. -/
theorem epoch_read_lookup (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (recipient : List Nat)
    (entries : List (Value × LedgerValue)) (epoch : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (root : state.trees.lookup "creditEpochs" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) =
      some (.scalar (.uint (2 ^ 64 - 1) epoch)))
    (success : runEffectWithEnv ctx epochRead env state = .ok (env', state')) :
    env' = ("actualEpoch", .uint (2 ^ 64 - 1) epoch) :: env ∧ state' = state := by
  rw [epoch_read_shape] at success
  simp only [runEffectWithEnv, root] at success
  mint_peel_success success
  rename_i keys path
  rw [mint_path_recipient ctx env _ recipient keys address path] at success
  mint_peel_success success
  rename_i actual evaluated
  have same := counter_at ctx entries recipient epoch actual present evaluated
  subst actual
  cases success
  exact ⟨rfl, rfl⟩

/-- The checked source comparison makes the input epoch equal the counter
value read after this transfer's increment. -/
theorem epoch_check_equal (ctx : EvalContext) (env env' : EvalEnv)
    (state state' : LedgerState) (actual expected : Nat)
    (given : env.lookup "epoch" = some (.uint (2 ^ 64 - 1) expected))
    (success : runEffectWithEnv ctx epochCheck
      (("actualEpoch", .uint (2 ^ 64 - 1) actual) :: env) state =
      .ok (env', state')) :
    actual = expected ∧
      env' = ("actualEpoch", .uint (2 ^ 64 - 1) actual) :: env ∧
      state' = state := by
  let frame := ("actualEpoch", Value.uint (2 ^ 64 - 1) actual) :: env
  have named : frame.lookup "epoch" = some (.uint (2 ^ 64 - 1) expected) := given
  have actualNamed : frame.lookup "actualEpoch" =
      some (.uint (2 ^ 64 - 1) actual) := rfl
  have same (a b : Nat) : (mint_semantics_helper% sameValue)
      (.uint (2 ^ 64 - 1)) a b = (a == b) := rfl
  change runEffectWithEnv ctx epochCheck frame state = .ok (env', state') at success
  cases a : (mint_semantics_helper% canonical) ctx (.uint (2 ^ 64 - 1)) actual <;>
    cases b : (mint_semantics_helper% canonical) ctx (.uint (2 ^ 64 - 1)) expected <;>
    simp only [runEffectWithEnv, epoch_check_shape, Expr.eval, named, actualNamed,
      Value.as, same, beq_self_eq_true, ite_true, a, b, _root_.Bool.not_true,
      _root_.Bool.not_false, _root_.Bool.false_eq_true, ite_false, Bind.bind,
      Except.bind, Pure.pure, Except.pure] at success
  all_goals
    try cases success; done
  split at success
  · cases success
  · rename_i matched
    have pair := Except.ok.inj success
    exact ⟨by simpa using matched, (congrArg Prod.fst pair).symm,
      (congrArg Prod.snd pair).symm⟩

structure TransferEpochBindings (env : EvalEnv) (recipient : List Nat)
    (epoch : Nat) : Prop where
  recipientId : env.lookup "recipient" = some (.bytes 32 recipient)
  epochInput : env.lookup "epoch" = some (.uint (2 ^ 64 - 1) epoch)

/-- The pre-adjust state is linked to the source prefix from the call's
initial ledger and to all subsequent ordered effects. -/
structure EpochSourceTrace (ctx : EvalContext) (env : EvalEnv)
    (state next : LedgerState) where
  circuitOutputs : EvalEnv
  preEnv : EvalEnv
  preState : LedgerState
  adjustedEnv : EvalEnv
  adjustedState : LedgerState
  readEnv : EvalEnv
  readState : LedgerState
  checkedEnv : EvalEnv
  checkedState : LedgerState
  finalEnv : EvalEnv
  circuit : transferEntry.circuit.run ctx env = .ok circuitOutputs
  prefixRun : runBeforeEpoch (mintEffectContext ctx) (circuitOutputs ++ env) (transferInitial state) =
    .ok (preEnv, preState)
  kept : retains (circuitOutputs ++ env) (preEnv, preState)
  adjust : runEffectWithEnv (mintEffectContext ctx) epochAdjust preEnv preState =
    .ok (adjustedEnv, adjustedState)
  readRun : runEffectWithEnv (mintEffectContext ctx) epochRead adjustedEnv adjustedState =
    .ok (readEnv, readState)
  check : runEffectWithEnv (mintEffectContext ctx) epochCheck readEnv readState =
    .ok (checkedEnv, checkedState)
  writes : runEffectsWithEnv (mintEffectContext ctx) [senderWrite, recipientWrite, memoPush]
    checkedEnv checkedState = .ok (finalEnv, next)

/-- Every successful transfer has a source trace from the original ledger
through the epoch check and the final writes. -/
theorem successful_epoch_source_trace (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    Nonempty (EpochSourceTrace ctx env state next) := by
  obtain ⟨circuitOutputs, preEnv, preState, finalEnv, circuit, kept, prefixRun,
      ordinary⟩ := successful_epoch_source_parts ctx env outputs state next run
  obtain ⟨adjustedEnv, adjustedState, adjustRun, rest⟩ := ordinary_cons (mintEffectContext ctx)
    epochAdjust [epochRead, epochCheck, senderWrite, recipientWrite, memoPush]
    preEnv preState (finalEnv, next) ordinary
  obtain ⟨readEnv, readState, readRun, rest⟩ := ordinary_cons (mintEffectContext ctx)
    epochRead [epochCheck, senderWrite, recipientWrite, memoPush]
    adjustedEnv adjustedState (finalEnv, next) rest
  obtain ⟨checkedEnv, checkedState, checkedRun, writes⟩ := ordinary_cons (mintEffectContext ctx)
    epochCheck [senderWrite, recipientWrite, memoPush]
    readEnv readState (finalEnv, next) rest
  exact ⟨{
    circuitOutputs := circuitOutputs
    preEnv := preEnv
    preState := preState
    adjustedEnv := adjustedEnv
    adjustedState := adjustedState
    readEnv := readEnv
    readState := readState
    checkedEnv := checkedEnv
    checkedState := checkedState
    finalEnv := finalEnv
    circuit := circuit
    prefixRun := prefixRun
    kept := kept
    adjust := adjustRun
    readRun := readRun
    check := checkedRun
    writes := writes
  }⟩

/-- With a prefix-linked pre-adjust state and its matching counter record,
the successful source call fixes the final credit epoch. -/
theorem transfer_epoch_from_entering (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (recipient : List Nat) (epoch : Nat)
    (trace : EpochSourceTrace ctx env state next)
    (bindings : TransferEpochBindings (trace.circuitOutputs ++ env) recipient epoch)
    (entries : List (Value × LedgerValue)) (old : Nat)
    (root : trace.preState.trees.lookup "creditEpochs" = some (.map entries))
    (present : entries.lookup (.bytes 32 recipient) =
      some (.scalar (.uint (2 ^ 64 - 1) old)))
    (_run : transferEntry.run ctx env state = .ok (outputs, next)) :
    old + 1 ≤ 2 ^ 64 - 1 ∧ epoch = old + 1 ∧
    epochAt next recipient = some (.scalar (.uint (2 ^ 64 - 1) epoch)) := by
  have address := trace.kept "recipient" (by decide) _ bindings.recipientId
  have epochInput := trace.kept "epoch" (by decide) _ bindings.epochInput
  obtain ⟨fits, adjustedEnvEq, adjustedRoot⟩ := epoch_adjust_lookup (mintEffectContext ctx)
    trace.preEnv trace.adjustedEnv trace.preState trace.adjustedState recipient
    entries old address root present trace.adjust
  have presentNext : (updateAssoc (.bytes 32 recipient)
      (.scalar (.uint (2 ^ 64 - 1) (old + 1))) entries).lookup
      (.bytes 32 recipient) =
      some (.scalar (.uint (2 ^ 64 - 1) (old + 1))) := by
    have same : (Value.bytes 32 recipient == Value.bytes 32 recipient) =
        _root_.Bool.true := by
      change (32 == 32 && recipient == recipient) = _root_.Bool.true
      simp
    rw [updateAssoc, List.lookup_cons, same]
  have readRun := trace.readRun
  rw [adjustedEnvEq] at readRun
  obtain ⟨readEnvEq, readStateEq⟩ := epoch_read_lookup (mintEffectContext ctx) trace.preEnv
    trace.readEnv trace.adjustedState trace.readState recipient _ (old + 1)
    address adjustedRoot presentNext readRun
  have checkRun := trace.check
  rw [readEnvEq, readStateEq] at checkRun
  obtain ⟨matched, checkedEnvEq, checkedStateEq⟩ := epoch_check_equal (mintEffectContext ctx)
    trace.preEnv trace.checkedEnv trace.adjustedState trace.checkedState
    (old + 1) epoch epochInput checkRun
  have tailRun := trace.writes
  rw [checkedStateEq] at tailRun
  have finalEpoch := write_suffix_preserves_epoch (mintEffectContext ctx) trace.checkedEnv trace.finalEnv
    trace.adjustedState next tailRun
  refine ⟨fits, matched.symm, ?_⟩
  rw [← matched]
  unfold epochAt
  rw [finalEpoch, adjustedRoot]
  exact presentNext

end OpenZeppelinPort.ConfidentialTokenTransferLedger
