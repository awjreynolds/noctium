import proofs.ConfidentialTokenMintFrame

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- The checked path extracts the supplied recipient on success. -/
theorem mint_path_recipient (ctx : EvalContext) (env : EvalEnv) (span : SourceSpan)
    (recipient : List Nat) (keys : List Value)
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (evaluated : (mint_semantics_helper% evaluatePath) ctx env
      [.mk (.bytes 32) (.disclose span (.ref "recipient"))] = .ok keys) :
    keys = [.bytes 32 recipient] := by
  change ([_].mapM (fun key : PathKey => match key with
    | .mk ty expression => do
      let value ← expression.eval ctx env
      if !(mint_semantics_helper% canonical) ctx ty value then throw "noncanonical nested map key"
      pure (Value.pack ty value))) = (Except.ok keys : Except String _) at evaluated
  cases valid : (32 == 32 && recipient.length == 32 && recipient.all (· ≤ 255)) <;>
    cases flag : (mint_semantics_helper% canonical) ctx (.bytes 32) recipient <;>
    simp only [List.mapM_cons, List.mapM_nil, Expr.eval, input, Value.as, valid, flag,
      pure_bind, ite_true, ite_false, _root_.Bool.false_eq_true, _root_.Bool.not_true,
      _root_.Bool.not_false] at evaluated <;>
    cases evaluated
  rfl

/-- The successful field evaluator returns exactly its named native input. -/
theorem mint_native_leaf (ctx : EvalContext) (env : EvalEnv) (name : String)
    (n : Nat) (leaf : Value) (input : env.lookup name = some (.native n))
    (evaluated : (mint_semantics_helper% evalLedgerField) ctx env
      (.mk .native (.ref name)) = .ok leaf) :
    leaf = .native n := by
  change (do
      let value ← (Expr.ref name : Expr .native).eval ctx env
      unless (mint_semantics_helper% canonical) ctx .native value do
        throw "noncanonical ledger record field"
      pure (Value.pack .native value)) = (Except.ok leaf : Except String _) at evaluated
  cases flag : (mint_semantics_helper% canonical) ctx .native n <;>
    simp only [Expr.eval, input, Value.as, flag, pure_bind, ite_true, ite_false,
      _root_.Bool.false_eq_true, _root_.Bool.not_true, _root_.Bool.not_false] at evaluated <;>
    cases evaluated
  rfl

/-- Run a guarded loop through a prefix of yielding, invariant-preserving steps.
The remaining steps keep their original indices. -/
theorem mint_forIn_suffix {α β : Type} (pre suffix : List α) (initial final : β)
    (step : α → β → Except String (ForInStep β)) (invariant : β → Prop)
    (start : invariant initial) (success : forIn (pre ++ suffix) initial step = .ok final)
    (preserves : ∀ item ∈ pre, ∀ frame next, invariant frame →
      step item frame = .ok next → ∃ after, next = .yield after ∧ invariant after) :
    ∃ mid, invariant mid ∧ forIn suffix mid step = .ok final := by
  induction pre generalizing initial with
  | nil => exact ⟨initial, start, success⟩
  | cons item rest ih =>
    rw [List.cons_append, List.forIn_cons] at success
    cases stepped : step item initial with
    | error msg => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      obtain ⟨after, rfl, holds⟩ := preserves item List.mem_cons_self initial next start stepped
      simp only [stepped, Bind.bind, Except.bind] at success
      exact ih after holds success (fun current membership =>
        preserves current (List.mem_cons_of_mem item membership))

private abbrev PendingFrame := EvalEnv × LedgerState
private abbrev PendingStep := (Effect × Nat) → PendingFrame → Except String (ForInStep PendingFrame)

private def pendingInputs :=
  ["recipient", "result.nextC1X", "result.nextC1Y", "result.nextC2X", "result.nextC2Y"]

private def beforePending (env : EvalEnv) (state : LedgerState) (current : PendingFrame) : Prop :=
  current.2.trees.lookup "pending" = state.trees.lookup "pending" ∧
    ∀ name ∈ pendingInputs, ∀ value, env.lookup name = some value →
      current.1.lookup name = some value

private def beforePendingEffect : Effect → _root_.Bool
  | .readCell _ destination _ | .memberPath _ destination _ | .counterRead _ destination _ =>
    !(pendingInputs.contains destination)
  | .readCompositePath .. | .require .. => _root_.Bool.true
  | .listReset name .. | .counterReset name .. | .counterAdjust name .. | .listPushFront name .. =>
    name != "pending"
  | _ => _root_.Bool.false

private def pendingGuardShape (item : Effect × Nat) : _root_.Bool :=
  let present := (mintPrefixGuards[item.2]?.getD none).isSome
  match item.1 with
  | .listReset .. | .counterReset .. => present
  | _ => !present

private theorem pending_map_success {α β : Type} (mapper : α → β)
    {action : Except String α} {final : β}
    (success : (mapper <$> action) = .ok final) :
    ∃ value, action = .ok value ∧ mapper value = final := by
  cases action with
  | error message => cases success
  | ok value => exact ⟨value, rfl, Except.ok.inj success⟩

private def initialEffects := mintPrefixEffects.take 20

private theorem beforePendingEffects : initialEffects.all beforePendingEffect = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem initialGuardShapes :
    initialEffects.zipIdx.all pendingGuardShape = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem beforePending_cons {env state} {current : PendingFrame}
    (preserved : beforePending env state current) {destination : String} (binding : Value)
    (fresh : (!pendingInputs.contains destination) = _root_.Bool.true) :
    beforePending env state ((destination, binding) :: current.1, current.2) := by
  refine ⟨preserved.1, ?_⟩
  intro name belongs value given
  have ne : name ≠ destination := by
    intro equal
    subst name
    simp at fresh
    exact fresh belongs
  dsimp only
  rw [List.lookup_cons, beq_false_of_ne ne]
  exact preserved.2 name belongs value given

private theorem beforePending_append {env state} {current : PendingFrame}
    (preserved : beforePending env state current) (extra : EvalEnv) :
    beforePending env state (current.1 ++ extra, current.2) := by
  refine ⟨preserved.1, ?_⟩
  intro name belongs value given
  dsimp only
  rw [List.lookup_append, preserved.2 name belongs value given]
  rfl

private theorem pending_update_other (entries : List (String × LedgerValue))
    (name : String) (replacement : LedgerValue) (ne : name ≠ "pending") :
    (updateAssoc name replacement entries).lookup "pending" = entries.lookup "pending" := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne ne.symm]
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    by_cases equal : key = name
    · subst key
      simpa [List.lookup_cons, beq_false_of_ne ne.symm] using ih
    · simp only [List.filter_cons, beq_false_of_ne equal, _root_.Bool.not_false, ite_true,
        List.lookup_cons]
      exact congrArg (fun tail => match "pending" == key with
        | .true => some value
        | .false => tail) ih

private theorem beforePending_update {env state} {current : PendingFrame}
    (preserved : beforePending env state current) {name : String} (replacement : LedgerValue)
    (other : (name != "pending") = _root_.Bool.true) :
    beforePending env state (current.1,
      { current.2 with trees := updateAssoc name replacement current.2.trees }) :=
  ⟨(pending_update_other _ _ _ (bne_iff_ne.mp other)).trans preserved.1, preserved.2⟩

private theorem pending_counterReset_active_preserves (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (current result : PendingFrame)
    (name : String) (keys : List PathKey) (notPending : name ≠ "pending")
    (preserved : beforePending env state current)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx current.1 current.2
      (.counterReset name keys) = .ok result) :
    beforePending env state result := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx current.2
      (.counterReset name keys) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx current.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : current.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases updated : (mint_semantics_helper% treeSet) root evaluated
            (.scalar (.uint (2 ^ 64 - 1) 0)) with
        | none => simp [preflight, path, rootLookup, updated, Except.bind,
            Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          exact beforePending_update preserved _ (bne_iff_ne.mpr notPending)

private theorem pending_listReset_active_preserves (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (current result : PendingFrame)
    (name : String) (keys : List PathKey) (notPending : name ≠ "pending")
    (preserved : beforePending env state current)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx current.1 current.2
      (.listReset name keys) = .ok result) :
    beforePending env state result := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx current.2
      (.listReset name keys) with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    cases path : (mint_semantics_helper% evaluatePath) ctx current.1 keys with
    | error message => simp [preflight, path, Except.bind, Bind.bind] at success
    | ok evaluated =>
      cases rootLookup : current.2.trees.lookup name with
      | none => simp [preflight, path, rootLookup, Except.bind, Bind.bind] at success
      | some root =>
        cases updated : (mint_semantics_helper% treeSet) root evaluated (.list []) with
        | none => simp [preflight, path, rootLookup, updated, Except.bind,
            Bind.bind] at success
        | some nextTree =>
          simp [preflight, path, rootLookup, updated, Except.bind, Bind.bind] at success
          cases success
          exact beforePending_update preserved _ (bne_iff_ne.mpr notPending)

private theorem pending_counterReset_some_preserves (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (current result : PendingFrame)
    (name : String) (keys : List PathKey) (guard : Expr .bool)
    (notPending : name ≠ "pending") (preserved : beforePending env state current)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx current.1 current.2
      (.counterReset name keys) (some guard) = .ok result) :
    beforePending env state result := by
  mint_unfold_semantics runGuardedEffectStep
  mint_unfold_semantics runGuardedActiveEffect
  dsimp only at success
  repeat' first
    | (cases success; exact preserved)
    | mint_peel_success success
    | split at success
  all_goals
    first
    | (apply pending_counterReset_active_preserves <;> assumption; done)
    | simp_all [Option.isSome]

private theorem pending_listReset_some_preserves (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (current result : PendingFrame)
    (name : String) (keys : List PathKey) (guard : Expr .bool)
    (notPending : name ≠ "pending") (preserved : beforePending env state current)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx current.1 current.2
      (.listReset name keys) (some guard) = .ok result) :
    beforePending env state result := by
  mint_unfold_semantics runGuardedEffectStep
  mint_unfold_semantics runGuardedActiveEffect
  dsimp only at success
  repeat' first
    | (cases success; exact preserved)
    | mint_peel_success success
    | split at success
  all_goals
    first
    | (apply pending_listReset_active_preserves <;> assumption; done)
    | simp_all [Option.isSome]

private def pendingSpan : SourceSpan :=
  { file := "examples/openzeppelin/ConfidentialToken.lean", line := 607, column := 19 }

private def pendingType := Types.CompositeType.structure
  "OpenZeppelinPort.ConfidentialToken.PendingCiphertext"

private def pendingFields : List LedgerFieldExpr :=
  [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
   .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")]

private def pendingWrite : Effect :=
  .writeCompositePath "pending" [.mk (.bytes 32) (.disclose pendingSpan (.ref "recipient"))]
    pendingType pendingFields

private theorem pending_write_active_success (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (result : PendingFrame)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx env state pendingWrite =
      .ok result) :
    runEffectWithEnv ctx pendingWrite env state = .ok result := by
  mint_unfold_semantics runGuardedActiveEffect
  cases preflight : (mint_semantics_helper% protectPagedEffect) ctx state pendingWrite with
  | error message => simp [preflight, Except.bind, Bind.bind] at success
  | ok ignored =>
    simp only [preflight, Except.bind, Bind.bind] at success
    dsimp [pendingWrite] at success ⊢
    unfold runEffectWithEnv
    simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using success

private theorem pendingSplit :
    mintPrefixEffects.zipIdx = initialEffects.zipIdx ++ [(pendingWrite, 20)] := by
  with_unfolding_all rfl

private theorem pendingUnguarded : mintPrefixGuards[20]?.getD none = none := by
  with_unfolding_all rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2200000 in
/-- Before the unconditional write, only the memo list and credit counter have
changed. Reads preserve the supplied recipient and ciphertext outputs. -/
private theorem pending_write_reached (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState)
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    ∃ mid, beforePending env state mid ∧
      runEffectWithEnv ctx pendingWrite mid.1 mid.2 = .ok (env', state') := by
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = _root_.Bool.true := by
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = _root_.Bool.false := by
    with_unfolding_all rfl
  unfold runMintPrefix at success
  rw [runEffectsWithGuardsAndEnv, valid, guarded] at success
  simp only [ite_true] at success
  mint_peel_success success
  change ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
      (_ : PendingStep)) >>= fun (frame : PendingFrame) => pure (frame.1, frame.2)) =
      .ok (env', state') at success
  have project : (fun (frame : PendingFrame) =>
      (pure (frame.1, frame.2) : Except String PendingFrame)) =
      (pure : PendingFrame → Except String PendingFrame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at success
  rw [pendingSplit] at success
  have start : beforePending env state (env, state) := ⟨rfl, fun _ _ _ h => h⟩
  obtain ⟨mid, kept, last⟩ := mint_forIn_suffix _ _ _ _ _ _ start success (by
    rintro ⟨effect, index⟩ membership current next preserved stepped
    have admitted := List.all_eq_true.mp beforePendingEffects effect
      (List.fst_mem_of_mem_zipIdx membership)
    have guardAdmitted := List.all_eq_true.mp initialGuardShapes (effect, index) membership
    clear membership success
    cases effect <;> simp only [beforePendingEffect, _root_.Bool.false_eq_true] at admitted
    case counterReset name keys =>
      dsimp only [Prod.fst, Prod.snd] at stepped guardAdmitted
      generalize guardValue : mintPrefixGuards[index]?.getD none = guard at stepped guardAdmitted
      cases guard with
      | none => simp [pendingGuardShape, guardValue] at guardAdmitted
      | some condition =>
        simp [pendingGuardShape, guardValue] at guardAdmitted
        simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
          bind_pure_comp, pure_bind] at stepped
        obtain ⟨frame, stepSuccess, frameIsNext⟩ := pending_map_success _ stepped
        cases frameIsNext
        refine ⟨frame, rfl, ?_⟩
        exact pending_counterReset_some_preserves ctx env state current frame name keys
          condition (bne_iff_ne.mp admitted) preserved stepSuccess
    case listReset name keys =>
      dsimp only [Prod.fst, Prod.snd] at stepped guardAdmitted
      generalize guardValue : mintPrefixGuards[index]?.getD none = guard at stepped guardAdmitted
      cases guard with
      | none => simp [pendingGuardShape, guardValue] at guardAdmitted
      | some condition =>
        simp [pendingGuardShape, guardValue] at guardAdmitted
        simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
          bind_pure_comp, pure_bind] at stepped
        obtain ⟨frame, stepSuccess, frameIsNext⟩ := pending_map_success _ stepped
        cases frameIsNext
        refine ⟨frame, rfl, ?_⟩
        exact pending_listReset_some_preserves ctx env state current frame name keys
          condition (bne_iff_ne.mp admitted) preserved stepSuccess
    all_goals
      dsimp only [Prod.fst, Prod.snd] at stepped guardAdmitted
      generalize guardValue : mintPrefixGuards[index]?.getD none = guard at stepped guardAdmitted
      cases guard <;> simp [pendingGuardShape, guardValue] at guardAdmitted <;>
        simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
          bind_pure_comp, pure_bind] at stepped
      all_goals
        try (simp [guardValue] at guardAdmitted)
        try (simp [guardAdmitted] at guardValue)
        obtain ⟨frame, stepSuccess, frameIsNext⟩ := pending_map_success _ stepped
        cases frameIsNext
        refine ⟨frame, rfl, ?_⟩
        try (rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at stepSuccess)
        try mint_unfold_semantics runGuardedEffectStep
        mint_unfold_semantics runGuardedActiveEffect
        mint_unfold_semantics protectPagedEffect
        dsimp [Effect.writeTarget] at stepSuccess
        repeat' first
          | mint_peel_success stepSuccess
          | split at stepSuccess
        all_goals
          first
          | exact preserved
          | exact beforePending_cons preserved _ admitted
          | exact beforePending_append preserved _
          | exact beforePending_update preserved _ admitted
          | (simp_all [beforePending, List.lookup_cons, updateAssoc,
              List.lookup_append, beq_false_of_ne, Bool.or_eq_true, beq_iff_eq,
              Bind.bind, Except.bind, Pure.pure, Except.pure])
    )
  refine ⟨mid, kept, ?_⟩
  have reached : (mint_semantics_helper% runGuardedEffectStep) ctx mid.1 mid.2
      pendingWrite none = .ok (env', state') := by
    cases runnerValue : (mint_semantics_helper% runGuardedEffectStep) ctx mid.1 mid.2
        pendingWrite none with
    | error message =>
      simp only [List.forIn_cons, List.forIn_nil, pendingUnguarded, runnerValue,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at last
      cases last
    | ok frame =>
      simp only [List.forIn_cons, List.forIn_nil, pendingUnguarded, runnerValue,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at last
      cases last
      cases frame
      rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at reached
  exact pending_write_active_success ctx mid.1 mid.2 (env', state') reached

/-- Peel one supplied native output from a successful ledger record evaluation. -/
theorem mint_native_cons (ctx : EvalContext) (env : EvalEnv) (name : String)
    (n : Nat) (rest : List LedgerFieldExpr) (leaves : List Value)
    (input : env.lookup name = some (.native n))
    (evaluated : (LedgerFieldExpr.mk .native (.ref name) :: rest).mapM
      ((mint_semantics_helper% evalLedgerField) ctx env) = .ok leaves) :
    ∃ tail, leaves = .native n :: tail ∧
      rest.mapM ((mint_semantics_helper% evalLedgerField) ctx env) = .ok tail := by
  rw [List.mapM_cons] at evaluated
  cases head : (mint_semantics_helper% evalLedgerField) ctx env (.mk .native (.ref name)) with
  | error => rw [head] at evaluated; cases evaluated
  | ok leaf =>
    rw [head] at evaluated
    cases tail : rest.mapM ((mint_semantics_helper% evalLedgerField) ctx env) with
    | error => simp [tail, Bind.bind, Except.bind] at evaluated
    | ok values =>
      refine ⟨values, ?_, rfl⟩
      rw [tail] at evaluated
      cases evaluated
      rw [mint_native_leaf _ _ _ _ _ input head]

/-- The concrete ledger encoding of the pending ciphertext, in field order. -/
def mintPendingCiphertext (c1x c1y c2x c2y : Nat) : LedgerValue :=
  .composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
    [.native c1x, .native c1y, .native c2x, .native c2y]

private theorem pending_root (root updated : LedgerValue) (key : Value) (payload : LedgerValue)
    (written : (mint_semantics_helper% treeSet) root [key] payload = some updated) :
    ∃ entries, root = .map entries ∧ updated = .map (updateAssoc key payload entries) := by
  cases root <;> cases written
  exact ⟨_, rfl, rfl⟩

private theorem pending_write_success (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat) (c1x c1y c2x c2y : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (x1 : env.lookup "result.nextC1X" = some (.native c1x))
    (y1 : env.lookup "result.nextC1Y" = some (.native c1y))
    (x2 : env.lookup "result.nextC2X" = some (.native c2x))
    (y2 : env.lookup "result.nextC2Y" = some (.native c2y))
    (success : runEffectWithEnv ctx pendingWrite env state = .ok (env', state')) :
    ∃ entries, state.trees.lookup "pending" = some (.map entries) ∧
      state'.trees.lookup "pending" = some (.map (updateAssoc (.bytes 32 recipient)
        (mintPendingCiphertext c1x c1y c2x c2y) entries)) := by
  dsimp only [pendingWrite, runEffectWithEnv] at success
  mint_peel_success success
  rename_i keys path
  rw [mint_path_recipient _ _ _ _ _ address path] at success
  mint_peel_success success
  rename_i leaves evaluated
  obtain ⟨tail1, rfl, eval1⟩ := mint_native_cons _ _ _ _ _ _ x1 evaluated
  obtain ⟨tail2, rfl, eval2⟩ := mint_native_cons _ _ _ _ _ _ y1 eval1
  obtain ⟨tail3, rfl, eval3⟩ := mint_native_cons _ _ _ _ _ _ x2 eval2
  obtain ⟨tail4, rfl, eval4⟩ := mint_native_cons _ _ _ _ _ _ y2 eval3
  cases eval4
  split at success
  · rename_i root rootLookup
    split at success
    · rename_i updated written
      obtain ⟨entries, rfl, rfl⟩ := pending_root _ _ _ _ written
      cases success
      exact ⟨entries, rootLookup, List.lookup_cons_self⟩
    · cases success
  · cases success

/-- Successful mint updates exactly the recipient key in the entering pending
map. The values are the four supplied circuit outputs, even when preceding
guards reset the memo list or counter. -/
theorem mint_prefix_writes_pending (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat) (c1x c1y c2x c2y : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (x1 : env.lookup "result.nextC1X" = some (.native c1x))
    (y1 : env.lookup "result.nextC1Y" = some (.native c1y))
    (x2 : env.lookup "result.nextC2X" = some (.native c2x))
    (y2 : env.lookup "result.nextC2Y" = some (.native c2y))
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    ∃ entries, state.trees.lookup "pending" = some (.map entries) ∧
      state'.trees.lookup "pending" = some (.map (updateAssoc (.bytes 32 recipient)
        (mintPendingCiphertext c1x c1y c2x c2y) entries)) := by
  obtain ⟨mid, kept, written⟩ := pending_write_reached _ _ _ _ _ success
  rw [← kept.1]
  exact pending_write_success ctx mid.1 mid.2 env' state' recipient c1x c1y c2x c2y
    (kept.2 _ (by decide) _ address) (kept.2 _ (by decide) _ x1)
    (kept.2 _ (by decide) _ y1) (kept.2 _ (by decide) _ x2)
    (kept.2 _ (by decide) _ y2) written

def mintPendingAt (state : LedgerState) (recipient : List Nat) : Option LedgerValue := do
  let .map entries ← state.trees.lookup "pending" | none
  entries.lookup (.bytes 32 recipient)

/-- The recipient observes the new ciphertext after a successful guarded prefix. -/
theorem mint_prefix_pending_lookup (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat) (c1x c1y c2x c2y : Nat)
    (address : env.lookup "recipient" = some (.bytes 32 recipient))
    (x1 : env.lookup "result.nextC1X" = some (.native c1x))
    (y1 : env.lookup "result.nextC1Y" = some (.native c1y))
    (x2 : env.lookup "result.nextC2X" = some (.native c2x))
    (y2 : env.lookup "result.nextC2Y" = some (.native c2y))
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    mintPendingAt state' recipient = some (mintPendingCiphertext c1x c1y c2x c2y) := by
  obtain ⟨entries, _, written⟩ := mint_prefix_writes_pending ctx env state env' state'
    recipient c1x c1y c2x c2y address x1 y1 x2 y2 success
  unfold mintPendingAt
  rw [written]
  change (updateAssoc (.bytes 32 recipient) (mintPendingCiphertext c1x c1y c2x c2y) entries).lookup
    (.bytes 32 recipient) = _
  have same : (Value.bytes 32 recipient == Value.bytes 32 recipient) = _root_.Bool.true := by
    change (32 == 32 && recipient == recipient) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

end OpenZeppelinPort.ConfidentialTokenMintSupply
