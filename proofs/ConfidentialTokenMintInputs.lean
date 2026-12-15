import proofs.ConfidentialTokenMintFrame
import Noctium.Verification.SourceEffects

namespace OpenZeppelinPort.ConfidentialTokenMintSupply

open Noctium

/-- Composite reads append fields to the environment. Their six destinations
must be fresh so an earlier binding cannot shadow the ledger observation. -/
structure MintInputBindings (env : EvalEnv) (recipient : List Nat)
    (pkX pkY c1x c1y c2x c2y : Nat) : Prop where
  recipientInput : env.lookup "recipient" = some (.bytes 32 recipient)
  publicKey : env.lookup "recipientPk" = some (.jubjubPoint pkX pkY)
  previousC1X : env.lookup "previousC1X" = some (.native c1x)
  previousC1Y : env.lookup "previousC1Y" = some (.native c1y)
  previousC2X : env.lookup "previousC2X" = some (.native c2x)
  previousC2Y : env.lookup "previousC2Y" = some (.native c2y)
  freshKeyX : env.lookup "recipientKey_x" = none
  freshKeyY : env.lookup "recipientKey_y" = none
  freshC1X : env.lookup "previousPending_c1x" = none
  freshC1Y : env.lookup "previousPending_c1y" = none
  freshC2X : env.lookup "previousPending_c2x" = none
  freshC2Y : env.lookup "previousPending_c2y" = none

/-- These are the entering records for the same recipient, before any writes. -/
structure MintEnteringRecords (state : LedgerState) (recipient : List Nat)
    (pkX pkY c1x c1y c2x c2y : Nat) : Prop where
  registered : ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 recipient) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native pkX, .native pkY])
  pending : ∃ entries, state.trees.lookup "pending" = some (.map entries) ∧
    entries.lookup (.bytes 32 recipient) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.native c1x, .native c1y, .native c2x, .native c2y])

private abbrev InputFrame := EvalEnv × LedgerState
private abbrev InputStep := (Effect × Nat) → InputFrame → Except String (ForInStep InputFrame)

private def inputPreflight (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) : Except String PUnit :=
  forIn effects.zipIdx PUnit.unit fun (effect, index) _ => do
    if (guards[index]?.getD none).isSome then
      if let some target := effect.writeTarget then
        if ctx.pagedBindings.any (fun binding => binding.pages == target) then
          throw "guarded paged OpaqueBytes Map writes unsupported"
    pure (.yield PUnit.unit)

private theorem runEffectsWithEnv_cons_noWriteTarget (ctx : EvalContext)
    (head : Effect) (tail : List Effect) (env : EvalEnv) (state : LedgerState)
    (noWriteTarget : head.writeTarget = none) :
    runEffectsWithEnv ctx (head :: tail) env state =
      (runEffectWithEnv ctx head env state).bind fun frame =>
        runEffectsWithEnv ctx tail frame.1 frame.2 := by
  rw [Noctium.Verification.SourceEffects.runEffectsWithEnv_cons]
  rw [runEffectsWithEnv_singleton_no_writeTarget ctx head env state noWriteTarget]
  rfl

private theorem bind_inputs {α β : Type} {first : Except String α}
    {rest : α → Except String β} {final : β}
    (success : (first >>= rest) = .ok final) :
    ∃ value, first = .ok value ∧ rest value = .ok final := by
  cases first <;> simp_all [Bind.bind, Except.bind]

private def recipientPath (line column : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, column⟩
    (.ref "recipient"))]

private def inputChecks : List Effect := [
  .readCell "initialized" "isInitialized" .bool,
  .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)),
  .memberPath "encryptionKeys" "registered" (recipientPath 582 27),
  .require (.eq (.ref "registered") (.bool _root_.Bool.true)),
  .readCompositePath "encryptionKeys" "recipientKey" (recipientPath 584 25)
    (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [("recipientKey_x", .native), ("recipientKey_y", .native)],
  .require (.eq (.ref "recipientKey_x") (.jubjubCoordinate (.ref "recipientPk") 0)),
  .require (.eq (.ref "recipientKey_y") (.jubjubCoordinate (.ref "recipientPk") 1)),
  .readCompositePath "pending" "previousPending" (recipientPath 587 18)
    (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
    [("previousPending_c1x", .native), ("previousPending_c1y", .native),
     ("previousPending_c2x", .native), ("previousPending_c2y", .native)],
  .require (.eq (ty := .native) (.ref "previousPending_c1x") (.ref "previousC1X")),
  .require (.eq (ty := .native) (.ref "previousPending_c1y") (.ref "previousC1Y")),
  .require (.eq (ty := .native) (.ref "previousPending_c2x") (.ref "previousC2X")),
  .require (.eq (ty := .native) (.ref "previousPending_c2y") (.ref "previousC2Y"))]

private theorem first_checks (ctx : EvalContext) (items rest : List (Effect × Nat))
    (step : InputStep) (start finish : InputFrame)
    (success : forIn (items ++ rest) start step = .ok finish)
    (same : ∀ item ∈ items, ∀ frame, step item frame =
      ForInStep.yield <$> runEffectsWithEnv ctx [item.1] frame.1 frame.2) :
    ∃ after, runEffectsWithEnv ctx (items.map Prod.fst) start.1 start.2 = .ok after := by
  induction items generalizing start with
  | nil => exact ⟨_, rfl⟩
  | cons head tail ih =>
    rw [List.cons_append, List.forIn_cons, same head List.mem_cons_self] at success
    change ∃ after, runEffectsWithEnv ctx (head.1 :: tail.map Prod.fst)
      start.1 start.2 = .ok after
    rw [Noctium.Verification.SourceEffects.runEffectsWithEnv_cons]
    change ∃ after, ((runEffectsWithEnv ctx [head.1] start.1 start.2).bind fun frame =>
      runEffectsWithEnv ctx (tail.map Prod.fst) frame.1 frame.2) = .ok after
    cases action : runEffectsWithEnv ctx [head.1] start.1 start.2 with
    | error => rw [action] at success; contradiction
    | ok middle =>
      rw [action] at success
      exact ih middle success
        (fun item inside => same item (List.mem_cons_of_mem head inside))

private def isInputCheck : Effect → _root_.Bool
  | .readCell .. | .require .. | .readCompositePath .. | .memberPath .. => _root_.Bool.true
  | _ => _root_.Bool.false

set_option maxHeartbeats 1600000 in
private theorem input_checks_run (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState)
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    ∃ after, runEffectsWithEnv ctx inputChecks env state = .ok after := by
  have source : mintPrefixEffects.zipIdx =
      inputChecks.zipIdx ++ (mintPrefixEffects.zipIdx.drop 12) := by with_unfolding_all rfl
  have unguarded : ∀ item ∈ inputChecks.zipIdx,
      mintPrefixGuards[item.2]?.getD none = none ∧
        isInputCheck item.1 = _root_.Bool.true ∧ item.1.writeTarget = none := by
    have checked : inputChecks.zipIdx.all (fun item =>
        (mintPrefixGuards[item.2]?.getD none).isNone && isInputCheck item.1 &&
          item.1.writeTarget.isNone) = _root_.Bool.true := by
      with_unfolding_all rfl
    intro item belongs
    simpa [and_assoc] using List.all_eq_true.mp checked item belongs
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = _root_.Bool.true := by
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = _root_.Bool.false := by
    with_unfolding_all rfl
  unfold runMintPrefix at success
  simp only [runEffectsWithGuardsAndEnv, valid, guarded] at success
  change (inputPreflight ctx mintPrefixEffects mintPrefixGuards).bind
      (fun _ => ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
        (_ : InputStep)) >>= fun (frame : InputFrame) => pure (frame.1, frame.2))) =
      .ok (env', state') at success
  obtain ⟨_, _, loopSuccess⟩ := bind_inputs success
  have eta : (fun frame : InputFrame =>
      (pure (frame.1, frame.2) : Except String InputFrame)) = pure := by
    funext frame
    cases frame
    rfl
  rw [eta, bind_pure] at loopSuccess
  rw [source] at loopSuccess
  have effects : inputChecks = inputChecks.zipIdx.map Prod.fst := by rfl
  rw [effects]
  refine first_checks ctx _ _ _ (env, state) _ loopSuccess ?_
  rintro ⟨effect, index⟩ belongs frame
  obtain ⟨guarded, kind, _⟩ := unguarded _ belongs
  dsimp only [Prod.fst, Prod.snd] at kind guarded ⊢
  rw [guarded]
  cases effect <;> simp only [isInputCheck, _root_.Bool.false_eq_true] at kind
  all_goals
    try dsimp [runEffectsWithEnv, runEffectWithEnv, Option.isSome, Pure.pure, Except.pure,
      Functor.map, Except.map, Bind.bind, Except.bind]
    repeat' first | rfl | contradiction | split


private theorem next_input {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {head : Effect} {tail : List Effect} {after : InputFrame}
    (noWriteTarget : head.writeTarget = none)
    (success : runEffectsWithEnv ctx (head :: tail) env state = .ok after) :
    ∃ env' state', runEffectWithEnv ctx head env state = .ok (env', state') ∧
      runEffectsWithEnv ctx tail env' state' = .ok after := by
  rw [runEffectsWithEnv_cons_noWriteTarget ctx head tail env state noWriteTarget] at success
  change ((runEffectWithEnv ctx head env state) >>= fun frame =>
    runEffectsWithEnv ctx tail frame.1 frame.2) = .ok after at success
  obtain ⟨⟨e, s⟩, he, hs⟩ := bind_inputs success
  exact ⟨e, s, he, hs⟩

private theorem require_input {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {guard : Expr .bool} {tail : List Effect} {after : InputFrame}
    (success : runEffectsWithEnv ctx (.require guard :: tail) env state = .ok after) :
    guard.eval ctx env = .ok _root_.Bool.true ∧
    runEffectsWithEnv ctx tail env state = .ok after := by
  obtain ⟨e, s, he, hs⟩ := next_input (by simp [Effect.writeTarget]) success
  cases evaluated : guard.eval ctx env with
  | error => simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind] at he
  | ok b =>
    cases b <;> simp [runEffectWithEnv, evaluated, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at he
    cases he.1
    cases he.2
    exact ⟨rfl, hs⟩

private theorem input_before_records {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {tail : List Effect} {after : InputFrame}
    (success : runEffectsWithEnv ctx
      (.readCell "initialized" "isInitialized" .bool ::
       .require (.eq (.ref "isInitialized") (.bool _root_.Bool.true)) ::
       .memberPath "encryptionKeys" "registered" (recipientPath 582 27) ::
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

private theorem recipient_path_eval {ctx : EvalContext} {env : EvalEnv}
    {line column : Nat} {recipient : List Nat} {path : List Value}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (success : (mint_semantics_helper% evaluatePath) ctx env (recipientPath line column) =
      .ok path) :
    path = [.bytes 32 recipient] := by
  change ([_] : List PathKey).mapM (m := Except String) _ = Except.ok path at success
  rw [List.mapM_cons] at success
  obtain ⟨head, step, complete⟩ := bind_inputs success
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
    {destinations : List (String × Ty)} {recipient : List Nat}
    (input : env.lookup "recipient" = some (.bytes 32 recipient))
    (success : runEffectWithEnv ctx (.readCompositePath name dest
      (recipientPath line column) recordType destinations) env state = .ok (e, s)) :
    ∃ entries fields added, state.trees.lookup name = some (.map entries) ∧
      entries.lookup (.bytes 32 recipient) = some (.composite recordType fields) ∧
      (mint_semantics_helper% checkedRecordBindings) ctx destinations fields
        s!"nested composite state type mismatch '{name}'"
        s!"noncanonical nested composite value '{name}'" = .ok added ∧
      e = env ++ added ∧ s = state := by
  simp only [runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_inputs success
  rw [recipient_path_eval input hp] at success
  clear hp
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i entries
  have lookup : (mint_semantics_helper% treeLookup) (.map entries) [.bytes 32 recipient] =
      entries.lookup (.bytes 32 recipient) := by
    change (entries.lookup (.bytes 32 recipient)).bind some = _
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
      obtain ⟨pair, hp, more⟩ := bind_inputs success
      obtain ⟨pairs, hps, donePairs⟩ := bind_inputs more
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

private theorem matched_coordinate {ctx : EvalContext} {env : EvalEnv}
    {left : String} {x pkX pkY i : Nat}
    (guard : (Expr.eq (.ref left) (.jubjubCoordinate (.ref "recipientPk") i)).eval ctx env =
      .ok _root_.Bool.true)
    (lhs : env.lookup left = some (.native x))
    (rhs : env.lookup "recipientPk" = some (.jubjubPoint pkX pkY)) :
    x = if i = 0 then pkX else pkY := by
  simp only [Expr.eval, lhs, rhs, Value.as, sameValue_native_eq] at guard
  repeat' first | contradiction | simp only [pure_bind] at guard | split at guard
  all_goals simpa using eq_of_beq (Except.ok.inj guard)

/-- An accepted mint prefix ties the supplied recipient key and old ciphertext
to the two entering records selected by the same disclosed recipient. -/
theorem mint_prefix_inputs (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (env' : EvalEnv) (state' : LedgerState) (recipient : List Nat)
    (pkX pkY c1x c1y c2x c2y : Nat)
    (inputs : MintInputBindings env recipient pkX pkY c1x c1y c2x c2y)
    (success : runMintPrefix ctx env state = .ok (env', state')) :
    MintEnteringRecords state recipient pkX pkY c1x c1y c2x c2y := by
  obtain ⟨after, checks⟩ := input_checks_run ctx env state env' state' success
  unfold inputChecks at checks
  obtain ⟨init, reg, tail⟩ := input_before_records checks
  obtain ⟨e, s, keyRead, tail⟩ :=
    next_input (by simp [Effect.writeTarget]) tail
  obtain ⟨keyEntries, values, added, keyRoot, selectedKey, bindings, rfl, rfl⟩ :=
    read_record (recipient := recipient) (by simp [List.lookup, inputs.recipientInput]) keyRead
  obtain ⟨coords, count, rfl, rfl⟩ :=
    native_fields (names := ["recipientKey_x", "recipientKey_y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | tail'⟩⟩ <;> try contradiction
  obtain ⟨keyX, tail⟩ := require_input tail
  obtain ⟨keyY, tail⟩ := require_input tail
  have ax : a = pkX := matched_coordinate (pkX := pkX) (pkY := pkY) keyX
    (by simp [List.lookup_append, List.lookup, inputs.freshKeyX])
    (by simp [List.lookup_append, List.lookup, inputs.publicKey])
  have by' : b = pkY := matched_coordinate (pkX := pkX) (pkY := pkY) keyY
    (by simp [List.lookup_append, List.lookup, inputs.freshKeyY])
    (by simp [List.lookup_append, List.lookup, inputs.publicKey])
  subst a b
  refine ⟨⟨keyEntries, keyRoot, selectedKey⟩, ?_⟩
  obtain ⟨e, s, pendingRead, tail⟩ :=
    next_input (by simp [Effect.writeTarget]) tail
  obtain ⟨entries, values, added, root, selected, bindings, rfl, rfl⟩ :=
    read_record (recipient := recipient)
      (by simp [List.lookup_append, List.lookup, inputs.recipientInput]) pendingRead
  obtain ⟨coords, count, rfl, rfl⟩ := native_fields
    (names := ["previousPending_c1x", "previousPending_c1y",
               "previousPending_c2x", "previousPending_c2y"]) bindings
  rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | tail'⟩⟩⟩⟩ <;> try contradiction
  obtain ⟨ha, tail⟩ := require_input tail
  obtain ⟨hb, tail⟩ := require_input tail
  obtain ⟨hc, tail⟩ := require_input tail
  obtain ⟨hd, _⟩ := require_input tail
  have ma : a = c1x := matched_field ha
    (by simp [List.lookup_append, List.lookup, inputs.freshC1X])
    (by simp [List.lookup_append, List.lookup, inputs.previousC1X])
  have mb : b = c1y := matched_field hb
    (by simp [List.lookup_append, List.lookup, inputs.freshC1Y])
    (by simp [List.lookup_append, List.lookup, inputs.previousC1Y])
  have mc : c = c2x := matched_field hc
    (by simp [List.lookup_append, List.lookup, inputs.freshC2X])
    (by simp [List.lookup_append, List.lookup, inputs.previousC2X])
  have md : d = c2y := matched_field hd
    (by simp [List.lookup_append, List.lookup, inputs.freshC2Y])
    (by simp [List.lookup_append, List.lookup, inputs.previousC2Y])
  subst a b c d
  exact ⟨entries, root, selected⟩

end OpenZeppelinPort.ConfidentialTokenMintSupply
