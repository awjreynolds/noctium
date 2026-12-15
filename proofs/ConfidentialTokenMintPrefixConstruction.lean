import proofs.ConfidentialTokenMintHistory
import proofs.ConfidentialTokenMintInputs
import proofs.ConfidentialTokenMintSourceInputs
import proofs.ConfidentialTokenMintTranscript

namespace OpenZeppelinPort.ConfidentialTokenMintPrefixConstruction

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintSourceInputs (environment)
open ConfidentialTokenMintTranscript (results)
open ConfidentialTokenMintNativeReads (recipient)
open ConfidentialTokenMintNativeGuards (GuardFacts)

private abbrev Frame := EvalEnv × LedgerState
private abbrev Item := Effect × Nat
private abbrev Entries := List (Value × LedgerValue)
private abbrev epochMax : Nat := 2 ^ 64 - 1

private def stepWithGuard (ctx : EvalContext) (f : Frame) (effect : Effect)
    (guard : Option (Expr .bool)) : Except String Frame := do
  let active ← match guard with
    | some e => e.eval ctx f.1
    | none => pure Bool.true
  if active then runEffectWithEnv ctx effect f.1 f.2 else pure f

private def step (ctx : EvalContext) (f : Frame) (i : Item) : Except String Frame :=
  stepWithGuard ctx f i.1 (mintPrefixGuards[i.2]?.getD none)

private def guardedSourceStep (ctx : EvalContext) (i : Item) (f : Frame) :
    Except String (ForInStep Frame) :=
  ForInStep.yield <$> (mint_semantics_helper% runGuardedEffectStep) ctx f.1 f.2 i.1
    (mintPrefixGuards[i.2]?.getD none)

private def accounted : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .counterRead .. |
    .counterAdjust .. | .require .. | .listPushFront .. | .writeCompositePath .. |
    .listReset .. | .counterReset .. => Bool.true
  | _ => Bool.false

private def resetGuardEffect : Effect → _root_.Bool
  | .listReset .. | .counterReset .. => Bool.true
  | _ => Bool.false

private def supportedGuardShape (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  guard.isNone || resetGuardEffect effect

private theorem activeStep_same (ctx : EvalContext) (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (env : EvalEnv) (state : LedgerState) (effect : Effect)
    (supported : accounted effect = Bool.true) :
    (mint_semantics_helper% runGuardedActiveEffect) ctx env state effect =
      runEffectWithEnv ctx effect env state := by
  cases effect <;> simp only [accounted, _root_.Bool.false_eq_true] at supported
  all_goals
    mint_unfold_semantics runGuardedActiveEffect
    mint_unfold_semantics protectPagedEffect
    mint_unfold_semantics protectPagedBindings
    mint_unfold_semantics protectPagedV2Effect
    mint_unfold_semantics protectPagedV2Bindings
    simp [empty, emptyV2, runEffectsWithEnv, runEffectWithEnv, Effect.writeTarget,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem guardedStep_same (ctx : EvalContext) (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (frame : Frame) (effect : Effect) (guard : Option (Expr .bool))
    (supported : accounted effect = Bool.true)
    (shape : supportedGuardShape effect guard = Bool.true) :
    (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      stepWithGuard ctx frame effect guard := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
    simpa [stepWithGuard] using activeStep_same ctx empty emptyV2 frame.1 frame.2 effect supported
  | some condition =>
    cases effect with
    | listReset name keys =>
      mint_unfold_semantics runGuardedEffectStep
      cases evaluated : condition.eval ctx frame.1 with
      | error message => simp [evaluated, stepWithGuard, Bind.bind, Except.bind]
      | ok active =>
        cases active with
        | «false» => simp [evaluated, stepWithGuard, Bind.bind, Except.bind, Pure.pure,
            Except.pure, _root_.Bool.false_eq_true]
        | «true» =>
          have same := activeStep_same ctx empty emptyV2 frame.1 frame.2
            (.listReset name keys) (by simp [accounted])
          cases actual : runEffectWithEnv ctx (.listReset name keys) frame.1 frame.2 <;>
            simp [evaluated, same, actual, stepWithGuard, Bind.bind, Except.bind,
              Pure.pure, Except.pure]
    | counterReset name keys =>
      mint_unfold_semantics runGuardedEffectStep
      cases evaluated : condition.eval ctx frame.1 with
      | error message => simp [evaluated, stepWithGuard, Bind.bind, Except.bind]
      | ok active =>
        cases active with
        | «false» => simp [evaluated, stepWithGuard, Bind.bind, Except.bind, Pure.pure,
            Except.pure, _root_.Bool.false_eq_true]
        | «true» =>
          have same := activeStep_same ctx empty emptyV2 frame.1 frame.2
            (.counterReset name keys) (by simp [accounted])
          cases actual : runEffectWithEnv ctx (.counterReset name keys) frame.1 frame.2 <;>
            simp [evaluated, same, actual, stepWithGuard, Bind.bind, Except.bind,
              Pure.pure, Except.pure]
    | _ =>
      have impossible : False := by
        simpa [supportedGuardShape, resetGuardEffect] using shape
      exact False.elim impossible

private theorem guardedSourceStep_same (ctx : EvalContext) (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    {item : Item} (belongs : item ∈ mintPrefixEffects.zipIdx) (frame : Frame) :
    guardedSourceStep ctx item frame = ForInStep.yield <$> step ctx frame item := by
  have all : mintPrefixEffects.zipIdx.all (fun item => accounted item.1 &&
      supportedGuardShape item.1 (mintPrefixGuards[item.2]?.getD none)) = Bool.true := by
    with_unfolding_all rfl
  have good := List.all_eq_true.mp all item belongs
  have supported := (_root_.Bool.and_eq_true_iff.mp good).1
  have shape := (_root_.Bool.and_eq_true_iff.mp good).2
  dsimp only [guardedSourceStep, step]
  rw [guardedStep_same ctx empty emptyV2 frame item.1 _ supported shape]

private theorem loop {items : List Item} (g : Item → Frame → Except String (ForInStep Frame))
    (ctx : EvalContext) (f : Frame)
    (same : ∀ i ∈ items, ∀ x, g i x = ForInStep.yield <$> step ctx x i) :
    forIn items f g = items.foldlM (step ctx) f := by
  induction items generalizing f with
  | nil => rfl
  | cons head tail ih =>
    rw [List.forIn_cons, same head List.mem_cons_self, List.foldlM_cons]
    cases step ctx f head with
    | error => rfl
    | ok next => exact ih next (fun i h => same i (List.mem_cons_of_mem head h))

private def initialChecks := mintPrefixEffects.zipIdx.take 12
private def historySteps := mintPrefixEffects.zipIdx.drop 12

private theorem actualStepShapes : mintPrefixEffects.zipIdx.all (fun i => accounted i.1 &&
    supportedGuardShape i.1 (mintPrefixGuards[i.2]?.getD none)) = Bool.true := by
  with_unfolding_all rfl

set_option maxHeartbeats 2000000 in
private theorem split_prefix (ctx : EvalContext) (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (env : EvalEnv) (state : LedgerState) :
    runMintPrefix ctx env state =
      (initialChecks.foldlM (step ctx) (env, state)).bind
        (fun f => historySteps.foldlM (step ctx) f) := by
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = Bool.true := by
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = Bool.false := by
    with_unfolding_all rfl
  unfold runMintPrefix
  rw [Noctium.runEffectsWithGuardsAndEnv, valid, guarded]
  simp only [ite_true]
  simp only [empty, emptyV2, List.any_nil, Effect.writeTarget]
  change ((forIn (m := Except String) mintPrefixEffects.zipIdx (env, state)
    (guardedSourceStep ctx)) >>= fun
      (x : Frame) => (pure (x.1, x.2) : Except String Frame)) = _
  have proj : (fun (x : Frame) => (pure (x.1, x.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by funext x; rfl
  rw [proj, bind_pure, loop _ ctx]
  · have parts : mintPrefixEffects.zipIdx = initialChecks ++ historySteps :=
      (List.take_append_drop 12 _).symm
    rw [parts, List.foldlM_append]
    rfl
  rintro item h x
  exact guardedSourceStep_same ctx empty emptyV2 h x

private theorem advance {ctx : EvalContext} {e : Effect} {n : Nat}
    {items : List Item} {env : EvalEnv} {s : LedgerState} {next last : Frame}
    (active : mintPrefixGuards[n]?.getD none = none)
    (ok : runEffectWithEnv ctx e env s = .ok next)
    (rest : items.foldlM (step ctx) next = .ok last) :
    ((e,n) :: items).foldlM (step ctx) (env,s) = .ok last := by
  rw [List.foldlM_cons]
  simp only [step, stepWithGuard, active, pure_bind, ite_true, ok]
  exact rest

private def path (line col : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col⟩
    (.ref "recipient"))]

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {addr : List Nat} {es : Entries} {l c : Nat}

private theorem path_ok (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr)) (l c : Nat) :
    (mint_semantics_helper% evaluatePath) ctx env (path l c) = .ok [.bytes 32 addr] := by
  change ([_].mapM (fun key : PathKey => match key with
    | .mk ty expression => do
      let v ← expression.eval ctx env
      if !(mint_semantics_helper% canonical) ctx ty v then throw "noncanonical nested map key"
      pure (Value.pack ty v))) = (Except.ok _ : Except String _)
  have all : addr.all (· ≤ 255) = Bool.true :=
    List.all_eq_true.mpr fun b mem => decide_eq_true (Nat.le_of_lt_succ (valid.2 b mem))
  simp only [List.mapM_cons, Expr.eval, input, Value.as, canonical_eq, valid.1, all, beq_self_eq_true,
    Bool.and_self, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
  rfl

private theorem member_ok {name dst : String} {present : _root_.Bool}
    (valid : ValidDigest addr) (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup name = some (.map es))
    (existsKey : (es.lookup (.bytes 32 addr)).isSome = present) :
    runEffectWithEnv ctx (.memberPath name dst (path l c)) env state =
      .ok ((dst, .bool present) :: env, state) := by
  have mem : (mint_semantics_helper% treeMember) (.map es) [.bytes 32 addr] =
      .ok present := by rw [← existsKey]; rfl
  simp only [runEffectWithEnv, path_ok valid input, root, mem, Bind.bind, Except.bind]
  rfl

private theorem lookup_ok {value : LedgerValue}
    (found : es.lookup (.bytes 32 addr) = some value) :
    (mint_semantics_helper% treeLookup) (.map es) [.bytes 32 addr] = some value := by
  change (es.lookup (.bytes 32 addr)).bind (fun v => some v) = _
  rw [found]
  rfl

private theorem bind_record (modulus : ctx.modulus = Field.modulus)
    (xs : List (String × Scalar)) (te ce : String) :
    (mint_semantics_helper% checkedRecordBindings) ctx (xs.map fun x => (x.1, .native))
      (xs.map fun x => .native x.2.val) te ce =
      .ok (xs.map fun x => (x.1, .native x.2.val)) := by
  change (if ((xs.map _).length == (xs.map _).length) = Bool.true then
    ((xs.map _).zip (xs.map _)).mapM _ else Except.error te) = _
  simp only [List.length_map, beq_self_eq_true, ite_true]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih]
    simp [Value.as, canonical_eq, x.2.isLt, modulus] <;> rfl

private theorem read_ok {name dst : String} {ty : Types.CompositeType}
    (xs : List (String × Scalar)) (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest addr) (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup name = some (.map es))
    (found : es.lookup (.bytes 32 addr) = some (.composite ty (xs.map fun x => .native x.2.val))) :
    runEffectWithEnv ctx (.readCompositePath name dst (path l c) ty
      (xs.map fun x => (x.1, .native))) env state =
      .ok (env ++ xs.map (fun x => (x.1, .native x.2.val)), state) := by
  simp only [runEffectWithEnv, path_ok valid input, root, lookup_ok found,
    beq_self_eq_true, bind_record modulus,
    Bind.bind, Except.bind]
  rfl

private theorem native_eq {lhs rhs : String} {x : Scalar}
    (modulus : ctx.modulus = Field.modulus)
    (left : env.lookup lhs = some (.native x.val)) (right : env.lookup rhs = some (.native x.val)) :
    runEffectWithEnv ctx (.require (.eq (ty := .native) (.ref lhs) (.ref rhs)))
      env state = .ok (env, state) := by
  simp [runEffectWithEnv, Expr.eval, left, right, Value.as, canonical_eq,
    modulus, x.isLt, sameValue_native_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem coord_eq {name : String} {x y : Scalar} (i : Nat) (idx : i = 0 ∨ i = 1)
    (modulus : ctx.modulus = Field.modulus) (point : ValidPoint ctx (x.val, y.val))
    (left : env.lookup name = some (.native (if i = 0 then x.val else y.val)))
    (right : env.lookup "recipientPk" = some (.jubjubPoint x.val y.val)) :
    runEffectWithEnv ctx (.require (.eq (.ref name) (.jubjubCoordinate (.ref "recipientPk") i)))
      env state = .ok (env, state) := by
  rcases idx with rfl | rfl <;>
    simp [runEffectWithEnv, Expr.eval, left, right, Value.as, canonical_eq, modulus, x.isLt,
      y.isLt, point.2.2, Except.isOk, Except.toBool, sameValue_native_eq, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private def keys (x y : Scalar) : List (String × Scalar) :=
  [("recipientKey_x", x), ("recipientKey_y", y)]

private def prior (a b c d : Scalar) : List (String × Scalar) :=
  [("previousPending_c1x", a), ("previousPending_c1y", b),
   ("previousPending_c2x", c), ("previousPending_c2y", d)]

private def add (env : EvalEnv) (fields : List (String × Scalar)) : EvalEnv :=
  env ++ fields.map (fun x => (x.1, .native x.2.val))

private theorem keep {name : String} {v : Value} (fields : List (String × Scalar))
    (h : env.lookup name = some v) : (add env fields).lookup name = some v := by
  rw [add, List.lookup_append, h]
  rfl

private def flags (env : EvalEnv) : EvalEnv :=
  ("registered", .bool Bool.true) :: ("isInitialized", .bool Bool.true) :: env

private def checkedEnv (env : EvalEnv) (x y a b c d : Scalar) : EvalEnv :=
  add (add (flags env) (keys x y)) (prior a b c d)

private theorem initialized_ok (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (ok : state.cells.lookup "initialized" = some (.bool Bool.true)) :
    runEffectWithEnv ctx (.readCell "initialized" "isInitialized" .bool) env state =
      .ok (("isInitialized", .bool Bool.true) :: env, state) := by
  simp [runEffectWithEnv, ok, empty, emptyV2, List.any_nil]
  rfl

set_option maxHeartbeats 1000000 in
private theorem prelude {x y a b c d : Scalar}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (point : ValidPoint ctx (x.val, y.val))
    (empty : ctx.pagedBindings = [])
    (emptyV2 : ctx.pagedBindingsV2 = [])
    (init : state.cells.lookup "initialized" = some (.bool Bool.true))
    (inputs : MintInputBindings env addr x.val y.val a.val b.val c.val d.val)
    (records : MintEnteringRecords state addr x.val y.val a.val b.val c.val d.val) :
    initialChecks.foldlM (step ctx) (env, state) =
      .ok (checkedEnv env x y a b c d, state) := by
  obtain ⟨⟨ks, keyRoot, key⟩, ⟨ps, pendingRoot, pending⟩⟩ := records
  let e := add (flags env) (keys x y)
  have fresh (name : String) (h : (flags env).lookup name = none)
      (k : (((keys x y).map fun t => (t.1, Value.native t.2.val))).lookup name = none) :
      e.lookup name = none := by unfold e; rw [add, List.lookup_append, h]; exact k
  have readX : e.lookup "recipientKey_x" = some (.native x.val) := by
    unfold e; rw [add, List.lookup_append,
      show (flags env).lookup "recipientKey_x" = none from inputs.freshKeyX]; rfl
  have readY : e.lookup "recipientKey_y" = some (.native y.val) := by
    unfold e; rw [add, List.lookup_append,
      show (flags env).lookup "recipientKey_y" = none from inputs.freshKeyY]; rfl
  have pub : e.lookup "recipientPk" = some (.jubjubPoint x.val y.val) :=
    keep _ (show (flags env).lookup "recipientPk" = _ from inputs.publicKey)
  refine advance (by with_unfolding_all rfl) (initialized_ok empty emptyV2 init) ?_
  refine advance (by with_unfolding_all rfl) (next := (("isInitialized", .bool Bool.true) :: env,
    state)) (by with_unfolding_all rfl) ?_
  refine advance (by with_unfolding_all rfl)
    (member_ok (present := Bool.true) valid (by exact inputs.recipientInput)
      keyRoot (by rw [key]; rfl)) ?_
  refine advance (by with_unfolding_all rfl) (next := (flags env,state))
    (by with_unfolding_all rfl) ?_
  refine advance (by with_unfolding_all rfl) (read_ok (keys x y) modulus valid
    (by exact inputs.recipientInput) keyRoot key) ?_
  refine advance (by with_unfolding_all rfl)
    (coord_eq 0 (Or.inl rfl) modulus point readX pub) ?_
  refine advance (by with_unfolding_all rfl)
    (coord_eq 1 (Or.inr rfl) modulus point readY pub) ?_
  refine advance (by with_unfolding_all rfl) (read_ok (prior a b c d) modulus valid
    (keep _ (show (flags env).lookup "recipient" = _ from inputs.recipientInput))
    pendingRoot pending) ?_
  refine advance (by with_unfolding_all rfl) (native_eq (x := a) modulus ?_
    (keep _ (keep _ (show (flags env).lookup "previousC1X" = _ from inputs.previousC1X)))) ?_
  · change (add e _).lookup "previousPending_c1x" = _
    rw [add, List.lookup_append, fresh _ inputs.freshC1X rfl]; rfl
  refine advance (by with_unfolding_all rfl) (native_eq (x := b) modulus ?_
    (keep _ (keep _ (show (flags env).lookup "previousC1Y" = _ from inputs.previousC1Y)))) ?_
  · change (add e _).lookup "previousPending_c1y" = _
    rw [add, List.lookup_append, fresh _ inputs.freshC1Y rfl]; rfl
  refine advance (by with_unfolding_all rfl) (native_eq (x := c) modulus ?_
    (keep _ (keep _ (show (flags env).lookup "previousC2X" = _ from inputs.previousC2X)))) ?_
  · change (add e _).lookup "previousPending_c2x" = _
    rw [add, List.lookup_append, fresh _ inputs.freshC2X rfl]; rfl
  refine advance (by with_unfolding_all rfl) (native_eq (x := d) modulus ?_
    (keep _ (keep _ (show (flags env).lookup "previousC2Y" = _ from inputs.previousC2Y)))) ?_
  · change (add e _).lookup "previousPending_c2y" = _
    rw [add, List.lookup_append, fresh _ inputs.freshC2Y rfl]; rfl
  rfl

private def replace (s : LedgerState) (name : String) (xs : Entries)
    (addr : List Nat) (v : LedgerValue) : LedgerState :=
  {s with trees := updateAssoc name (.map (updateAssoc (.bytes 32 addr) v xs)) s.trees}

private theorem other {a b : String} (ne : a ≠ b) (v : LedgerValue)
    (trees : List (String × LedgerValue)) :
    (updateAssoc b v trees).lookup a = trees.lookup a := by
  rw [updateAssoc, List.lookup_cons, beq_false_of_ne ne]
  dsimp only
  induction trees with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, x⟩ := head
    by_cases same : k = b
    · subst k
      simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ite_false, List.lookup_cons, beq_false_of_ne ne]
      exact ih
    · simp only [List.filter_cons, beq_false_of_ne same, Bool.not_false, ite_true, List.lookup_cons]
      rw [ih]

private theorem front (addr : List Nat) (v : LedgerValue) (xs : Entries) :
    (updateAssoc (.bytes 32 addr) v xs).lookup (.bytes 32 addr) = some v := by
  have same : (Value.bytes 32 addr == Value.bytes 32 addr) = Bool.true := by
    change ((32 : Nat) == 32 && addr == addr) = Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, same]

private theorem primed_memos {ms : Option (List (List Value))}
    (ctx : EvalContext) (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "memos" = some (.map es))
    (prev : es.lookup (.bytes 32 addr) = ms.map LedgerValue.list) :
    let e := ("memoListPresent", Value.bool ms.isSome) :: env
    ∃ s xs, step ctx (e, state) (.listReset "memos" (path 594 19), 13) = .ok (e,s) ∧
      s.trees.lookup "memos" = some (.map xs) ∧
      xs.lookup (.bytes 32 addr) = some (.list (ms.getD [])) ∧
      s.trees.lookup "creditEpochs" = state.trees.lookup "creditEpochs" ∧
      s.trees.lookup "pending" = state.trees.lookup "pending" := by
  cases ms with
  | some xs => exact ⟨state, es, by with_unfolding_all rfl, root, prev, rfl, rfl⟩
  | none =>
    let e := ("memoListPresent", Value.bool Bool.false) :: env
    refine ⟨replace state "memos" es addr (.list []), _, ?_, rfl, front ..,
      other (by decide : "creditEpochs" ≠ "memos") _ _,
      other (by decide : "pending" ≠ "memos") _ _⟩
    with_unfolding_all change runEffectWithEnv ctx (.listReset "memos" (path 594 19)) e state = _
    have given : e.lookup "recipient" = some (.bytes 32 addr) := input
    simp only [runEffectWithEnv, path_ok valid given, root, Bind.bind, Except.bind]
    rfl

private theorem primed_epochs {old : Option Nat}
    (ctx : EvalContext) (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "creditEpochs" = some (.map es))
    (prev : es.lookup (.bytes 32 addr) = old.map (fun n => LedgerValue.scalar (.uint epochMax n))) :
    let e := ("epochPresent", Value.bool old.isSome) :: env
    ∃ s xs, step ctx (e, state) (.counterReset "creditEpochs" (path 599 26), 15) = .ok (e,s) ∧
      s.trees.lookup "creditEpochs" = some (.map xs) ∧
      xs.lookup (.bytes 32 addr) = some (.scalar (.uint epochMax (old.getD 0))) ∧
      s.trees.lookup "memos" = state.trees.lookup "memos" ∧
      s.trees.lookup "pending" = state.trees.lookup "pending" := by
  cases old with
  | some n => exact ⟨state, es, by with_unfolding_all rfl, root, prev, rfl, rfl⟩
  | none =>
    let e := ("epochPresent", Value.bool Bool.false) :: env
    refine ⟨replace state "creditEpochs" es addr (.scalar (.uint epochMax 0)), _, ?_, rfl, front ..,
      other (by decide : "memos" ≠ "creditEpochs") _ _,
      other (by decide : "pending" ≠ "creditEpochs") _ _⟩
    with_unfolding_all change runEffectWithEnv ctx (.counterReset "creditEpochs" (path 599 26)) e state = _
    have given : e.lookup "recipient" = some (.bytes 32 addr) := input
    simp only [runEffectWithEnv, path_ok valid given, root, Bind.bind, Except.bind]
    rfl

private theorem epoch_valid {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (bound : n ≤ epochMax) :
    (mint_semantics_helper% canonical) ctx (.uint epochMax) n = Bool.true := by
  have small : n < Field.modulus := Nat.lt_of_le_of_lt bound (by decide)
  simp [canonical_eq, modulus, small, bound, show epochMax ≤ ScalarPolicy.maxUint by decide]

private theorem counter_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (bound : n ≤ epochMax)
    (stored : es.lookup (.bytes 32 addr) = some (.scalar (.uint epochMax n))) :
    (mint_semantics_helper% counterValueAt) ctx (.map es) [.bytes 32 addr] = .ok n := by
  conv => lhs; whnf
  rw [lookup_ok stored]
  simp only [Value.as, beq_self_eq_true, ite_true, epoch_valid modulus bound]
  rfl

private theorem adjust_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest addr) (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "creditEpochs" = some (.map es))
    (stored : es.lookup (.bytes 32 addr) = some (.scalar (.uint epochMax n)))
    (bound : n + 1 ≤ epochMax) :
    runEffectWithEnv ctx (.counterAdjust "creditEpochs" (path 602 28) Bool.false
      (.uint (2 ^ 32 - 1) 1)) env state = .ok (env,
        replace state "creditEpochs" es addr (.scalar (.uint epochMax (n + 1)))) := by
  have val : (Expr.uint (2 ^ 32 - 1) 1).eval ctx env = .ok 1 := by
    simp [Expr.eval, canonical_eq, modulus] <;> decide
  have plus : (mint_semantics_helper% adjustCounter) n 1 Bool.false = .ok (n + 1) := by
    change (do
      if n > epochMax - 1 then throw "Counter addition overflow"
      pure (n + 1)) = (Except.ok _ : Except String Nat)
    rw [ite_eq_right (show ¬ n > epochMax - 1 by omega)]
    rfl
  simp only [runEffectWithEnv, path_ok valid input, root,
    counter_ok modulus (by omega : n ≤ epochMax) stored, val, plus, Bind.bind, Except.bind]
  rfl

private theorem observe_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest addr) (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "creditEpochs" = some (.map es))
    (stored : es.lookup (.bytes 32 addr) = some (.scalar (.uint epochMax n)))
    (bound : n ≤ epochMax) :
    runEffectWithEnv ctx (.counterRead "creditEpochs" "actualEpoch" (path 603 23))
      env state = .ok (("actualEpoch", .uint epochMax n) :: env, state) := by
  simp only [runEffectWithEnv, path_ok valid input, root, counter_ok modulus bound stored,
    Bind.bind, Except.bind]
  rfl

private theorem confirm_ok {n : Nat} (modulus : ctx.modulus = Field.modulus)
    (expected : env.lookup "epoch" = some (.uint epochMax n))
    (observed : env.lookup "actualEpoch" = some (.uint epochMax n))
    (bound : n ≤ epochMax) :
    runEffectWithEnv ctx (.require (.eq (ty := .uint epochMax)
      (.ref "actualEpoch") (.ref "epoch"))) env state = .ok (env,state) := by
  have eq (a b : Nat) : (mint_semantics_helper% sameValue) (.uint epochMax) a b = (a == b) := rfl
  simp [runEffectWithEnv, Expr.eval, expected, observed, Value.as, epoch_valid modulus bound,
    eq, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem field_ok {name : String} {x : Scalar}
    (modulus : ctx.modulus = Field.modulus) (input : env.lookup name = some (.native x.val)) :
    (mint_semantics_helper% evalLedgerField) ctx env (.mk .native (.ref name)) =
      .ok (.native x.val) := by
  change (do
    let value ← (Expr.ref name : Expr .native).eval ctx env
    unless (mint_semantics_helper% canonical) ctx .native value do
      throw "noncanonical ledger record field"
    pure (Value.pack .native value)) = (Except.ok _ : Except String _)
  simp [Expr.eval, input, Value.as, canonical_eq, modulus, x.isLt] <;> rfl

private theorem push_ok {x y z : Scalar} {ms : List (List Value)}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "memos" = some (.map es))
    (stored : es.lookup (.bytes 32 addr) = some (.list ms)) (room : ms.length < epochMax)
    (mx : env.lookup "result.memoX" = some (.native x.val))
    (my : env.lookup "result.memoY" = some (.native y.val))
    (ma : env.lookup "result.memoAmount" = some (.native z.val)) :
    runEffectWithEnv ctx (.listPushFront "memos" (path 605 21)
      (.structure "OpenZeppelinPort.ConfidentialToken.Memo")
      [.mk .native (.ref "result.memoX"), .mk .native (.ref "result.memoY"),
       .mk .native (.ref "result.memoAmount")]) env state =
      .ok (env, replace state "memos" es addr
        (.list ([.native x.val, .native y.val, .native z.val] :: ms))) := by
  have payload : (mint_semantics_helper% listPayloadAt) (.map es) [.bytes 32 addr] =
      .ok ms := by
    conv => lhs; whnf
    rw [lookup_ok stored]
    rfl
  simp only [runEffectWithEnv, path_ok valid input, root, List.mapM_cons, List.mapM_nil,
    field_ok modulus mx, field_ok modulus my, field_ok modulus ma, payload, Bind.bind,
    Except.bind, Pure.pure, Except.pure, List.isEmpty_cons, Bool.false_eq_true, ite_false,
    ite_eq_right (Nat.not_le_of_lt room)]
  rfl

private theorem store_ok {a b c d : Scalar}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr))
    (root : state.trees.lookup "pending" = some (.map es))
    (nextX : env.lookup "result.nextC1X" = some (.native a.val))
    (nextY : env.lookup "result.nextC1Y" = some (.native b.val))
    (otherX : env.lookup "result.nextC2X" = some (.native c.val))
    (otherY : env.lookup "result.nextC2Y" = some (.native d.val)) :
    runEffectWithEnv ctx (.writeCompositePath "pending" (path 607 19)
      (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.mk .native (.ref "result.nextC1X"), .mk .native (.ref "result.nextC1Y"),
       .mk .native (.ref "result.nextC2X"), .mk .native (.ref "result.nextC2Y")]) env state =
      .ok (env, replace state "pending" es addr
        (.composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
          [.native a.val,.native b.val,.native c.val,.native d.val])) := by
  simp only [runEffectWithEnv, path_ok valid input, root, List.mapM_cons, List.mapM_nil,
    field_ok modulus nextX, field_ok modulus nextY, field_ok modulus otherX,
    field_ok modulus otherY, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private def succeeds (ctx : EvalContext) (f : Frame) (is : List Item) : Prop :=
  ∃ last, is.foldlM (step ctx) f = .ok last

private theorem more {item : Item} {items : List Item} {start next : Frame}
    (ok : step ctx start item = .ok next) (rest : succeeds ctx next items) :
    succeeds ctx start (item :: items) := by
  obtain ⟨last, h⟩ := rest
  refine ⟨last, ?_⟩
  rw [List.foldlM_cons, ok]
  exact h

private theorem plain {e : Effect} {n : Nat} {items : List Item} {next : Frame}
    (active : mintPrefixGuards[n]?.getD none = none)
    (ok : runEffectWithEnv ctx e env state = .ok next) (rest : succeeds ctx next items) :
    succeeds ctx (env,state) ((e,n) :: items) := by
  obtain ⟨last, h⟩ := rest
  exact ⟨last, advance active ok h⟩

set_option maxHeartbeats 1000000 in
private theorem history_ok {old : Option Nat} {ms : Option (List (List Value))}
    {a b c d x y z : Scalar}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (input : env.lookup "recipient" = some (.bytes 32 addr))
    (epoch : env.lookup "epoch" = some (.uint epochMax (old.getD 0 + 1)))
    (pending : state.trees.lookup "pending" = some (.map es))
    (history : MintHistory state addr ms old)
    (room : (ms.getD []).length < epochMax) (bound : old.getD 0 + 1 ≤ epochMax)
    (nextX : env.lookup "result.nextC1X" = some (.native a.val))
    (nextY : env.lookup "result.nextC1Y" = some (.native b.val))
    (otherX : env.lookup "result.nextC2X" = some (.native c.val))
    (otherY : env.lookup "result.nextC2Y" = some (.native d.val))
    (mx : env.lookup "result.memoX" = some (.native x.val))
    (my : env.lookup "result.memoY" = some (.native y.val))
    (ma : env.lookup "result.memoAmount" = some (.native z.val)) :
    succeeds ctx (env,state) historySteps := by
  obtain ⟨memos, epochs, rootM, rootE, oldM, oldE⟩ := history
  refine plain (by with_unfolding_all rfl)
    (member_ok (present := ms.isSome) valid input rootM (by rw [oldM]; simp)) ?_
  obtain ⟨s₁, xs, okM, firstM, items, keepE, firstP⟩ := primed_memos ctx valid input rootM oldM
  refine more okM ?_
  let e₁ := ("memoListPresent", Value.bool ms.isSome) :: env
  have addr₁ : e₁.lookup "recipient" = some (.bytes 32 addr) := input
  refine plain (by with_unfolding_all rfl)
    (member_ok (present := old.isSome) valid addr₁ (keepE.trans rootE) (by rw [oldE]; simp)) ?_
  obtain ⟨s₂, ys, okE, secondE, count, keepM, secondP⟩ :=
    primed_epochs ctx valid addr₁ (keepE.trans rootE) oldE
  refine more okE ?_
  let e₂ := ("epochPresent", Value.bool old.isSome) :: e₁
  have addr₂ : e₂.lookup "recipient" = some (.bytes 32 addr) := input
  refine plain (by with_unfolding_all rfl)
    (adjust_ok modulus valid addr₂ secondE count bound) ?_
  let n := old.getD 0 + 1
  let charged := replace s₂ "creditEpochs" ys addr (.scalar (.uint epochMax n))
  have stored : charged.trees.lookup "creditEpochs" =
      some (.map (updateAssoc (.bytes 32 addr) (.scalar (.uint epochMax n)) ys)) := rfl
  refine plain (by with_unfolding_all rfl)
    (observe_ok modulus valid addr₂ stored (front ..) bound) ?_
  let e₃ := ("actualEpoch", Value.uint epochMax n) :: e₂
  refine plain (by with_unfolding_all rfl)
    (confirm_ok (env := e₃) modulus epoch rfl bound) ?_
  have root₃ : charged.trees.lookup "memos" = some (.map xs) :=
    (other (by decide : "memos" ≠ "creditEpochs") _ _).trans (keepM.trans firstM)
  refine plain (by with_unfolding_all rfl)
    (push_ok (env := e₃) (x := x) (y := y) (z := z) modulus valid input root₃ items room mx my ma) ?_
  let pushed := replace charged "memos" xs addr
    (.list ([.native x.val, .native y.val, .native z.val] :: ms.getD []))
  have root₄ : pushed.trees.lookup "pending" = some (.map es) :=
    (other (by decide : "pending" ≠ "memos") _ _).trans
      ((other (by decide : "pending" ≠ "creditEpochs") _ _).trans
        (secondP.trans (firstP.trans pending)))
  refine plain (by with_unfolding_all rfl)
    (store_ok (env := e₃) (a := a) (b := b) (c := c) (d := d) modulus valid input root₄
      nextX nextY otherX otherY) ?_
  exact ⟨_, rfl⟩

/-- Construct all twenty-one source effects from entering records and
canonical call data. Existing memo children need one free length unit.
The supply suffix starts only after this prefix and imposes its own bounds. -/
theorem prefix_from_records {x y a b c d u v r t mx my ma : Scalar}
    {old : Option Nat} {ms : Option (List (List Value))}
    (modulus : ctx.modulus = Field.modulus) (valid : ValidDigest addr)
    (point : ValidPoint ctx (x.val, y.val))
    (init : state.cells.lookup "initialized" = some (.bool Bool.true))
    (inputs : MintInputBindings env addr x.val y.val a.val b.val c.val d.val)
    (records : MintEnteringRecords state addr x.val y.val a.val b.val c.val d.val)
    (history : MintHistory state addr ms old)
    (epoch : env.lookup "epoch" = some (.uint (2 ^ 64 - 1) (old.getD 0 + 1)))
    (room : (ms.getD []).length < 2 ^ 64 - 1) (bound : old.getD 0 + 1 ≤ 2 ^ 64 - 1) :
    let outputs := mintCircuitOutputs (u.val, v.val) (r.val, t.val) (mx.val, my.val) ma.val
    ∃ e s, runMintPrefix (mintEffectContext ctx) (outputs ++ env) state = .ok (e,s) := by
  let outputs := mintCircuitOutputs (u.val, v.val) (r.val, t.val) (mx.val, my.val) ma.val
  let effectCtx := mintEffectContext ctx
  have effectCtxEmpty : effectCtx.pagedBindings = [] := rfl
  have effectCtxV2Empty : effectCtx.pagedBindingsV2 = [] := rfl
  have effectModulus : effectCtx.modulus = Field.modulus := by
    simpa [effectCtx, mintEffectContext] using modulus
  have effectPoint : ValidPoint effectCtx (x.val, y.val) := by
    simpa [effectCtx, ValidPoint, mintEffectContext] using point
  have full : MintInputBindings (outputs ++ env) addr x.val y.val a.val b.val c.val d.val :=
    ⟨inputs.recipientInput, inputs.publicKey, inputs.previousC1X, inputs.previousC1Y,
      inputs.previousC2X, inputs.previousC2Y, inputs.freshKeyX, inputs.freshKeyY,
      inputs.freshC1X, inputs.freshC1Y, inputs.freshC2X, inputs.freshC2Y⟩
  have first := prelude (ctx := effectCtx) effectModulus valid effectPoint effectCtxEmpty
    effectCtxV2Empty init full records
  let e := checkedEnv (outputs ++ env) x y a b c d
  have address : e.lookup "recipient" = some (.bytes 32 addr) :=
    keep _ (keep _ (show (flags (outputs ++ env)).lookup "recipient" = _ from inputs.recipientInput))
  have time : e.lookup "epoch" = some (.uint epochMax (old.getD 0 + 1)) :=
    keep _ (keep _ (show (flags (outputs ++ env)).lookup "epoch" = _ from epoch))
  obtain ⟨_, pending, _⟩ := records.pending
  obtain ⟨⟨finalEnv, finalState⟩, doneSteps⟩ :=
    history_ok (a := u) (b := v) (c := r) (d := t) (x := mx) (y := my) (z := ma)
      (ctx := effectCtx) effectModulus valid address time pending history room bound
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨finalEnv, finalState, ?_⟩
  rw [split_prefix effectCtx effectCtxEmpty effectCtxV2Empty, first]
  exact doneSteps

/-- Only the state observations needed to construct the source prefix.
Registration follows from the selected encryption key. The source computes
both presence flags from the optional children. No phase of source execution
or intermediate state is a premise. -/
structure AccountReads (state : LedgerState) (w : Witness)
    (ms : Option (List (List Value))) (old : Option Nat) : Prop where
  initialized : state.cells.lookup "initialized" =
    some (.bool (decide (w.native "%input_isInitialized" = one)))
  records : MintEnteringRecords state (recipient w.native)
    (w.native "%input_recipientKey_x").val (w.native "%input_recipientKey_y").val
    (w.native "%input_previousPending_c1x").val (w.native "%input_previousPending_c1y").val
    (w.native "%input_previousPending_c2x").val (w.native "%input_previousPending_c2y").val
  history : MintHistory state (recipient w.native) ms old
  advanced : (w.native "%input_actualEpoch").val = old.getD 0 + 1
  room : (ms.getD []).length < 2 ^ 64 - 1

variable {w : Witness} {streams : InputStreams} {ms : Option (List (List Value))} {old : Option Nat}

theorem source_bindings (w : Witness) (streams : InputStreams) :
    MintInputBindings (environment w streams) (recipient w.native)
      (w.native "%input_recipientPk_x").val (w.native "%input_recipientPk_y").val
      (w.native "%input_previousC1X").val (w.native "%input_previousC1Y").val
      (w.native "%input_previousC2X").val (w.native "%input_previousC2Y").val := by
  constructor <;> rfl

theorem from_guards (modulus : ctx.modulus = Field.modulus)
    (valid : ValidDigest (recipient w.native))
    (point : ValidPoint ctx ((w.native "%input_recipientPk_x").val, (w.native "%input_recipientPk_y").val))
    (facts : GuardFacts w) (account : AccountReads state w ms old) :
    ∃ e s, runMintPrefix (mintEffectContext ctx) (results w ++ environment w streams) (mintInitial state) =
      .ok (e,s) := by
  obtain ⟨init, records, history, advanced, room⟩ := account
  rw [facts.initialized] at init
  rw [facts.keyX, facts.keyY, facts.previous1X, facts.previous1Y,
    facts.previous2X, facts.previous2Y] at records
  have time : (environment w streams).lookup "epoch" =
      some (.uint epochMax (old.getD 0 + 1)) := by
    rw [← advanced, facts.epoch]
    rfl
  have bound : old.getD 0 + 1 ≤ epochMax := advanced ▸ Nat.le_sub_one_of_lt facts.width
  have lifted : MintEnteringRecords (mintInitial state) (recipient w.native)
      (w.native "%input_recipientPk_x").val (w.native "%input_recipientPk_y").val
      (w.native "%input_previousC1X").val (w.native "%input_previousC1Y").val
      (w.native "%input_previousC2X").val (w.native "%input_previousC2Y").val :=
    ⟨records.registered, records.pending⟩
  exact prefix_from_records (u := w.native "%v110") (v := w.native "%v111")
    (r := w.native "%v112") (t := w.native "%v113") (mx := w.native "%v114")
    (my := w.native "%v115") (ma := w.native "%v116") modulus valid point init
    (source_bindings w streams) lifted history time room bound

/-- A satisfying assignment to the checked program constructs the source
prefix from the reconstructed entry inputs and the seven native outputs.
The supply cell plays no role until the remaining two effects. -/
theorem checked_prefix {zkir impact : ArtifactBytes.Bytes}
    (reads : ConfidentialTokenMintNativeReads.check zkir impact = Bool.true)
    (guards : ConfidentialTokenMintNativeGuards.check zkir = Bool.true)
    {p : ConfidentialTokenMintRelation.MintProgram}
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    {hash : Hash} {args : List Scalar} {groups : List (List Scalar)}
    (sat : Satisfies ctx hash p w args streams groups)
    (account : AccountReads state w ms old) :
    ∃ e s, runMintPrefix (mintEffectContext ctx) (results w ++ environment w streams) (mintInitial state) =
      .ok (e,s) := by
  obtain ⟨_, _, _, _, _, found, _, layout, covers⟩ :=
    ConfidentialTokenMintNativeReads.check_sound reads
  rw [decoded] at found
  cases found
  have rowLayout := (ConfidentialTokenMintNativeGuards.check_sound guards decoded).2.2
  exact from_guards sat.modulus (ConfidentialTokenMintNativeReads.recipient_valid layout sat)
    (ConfidentialTokenMintNativeReads.bounded covers sat).point
    (ConfidentialTokenMintNativeGuards.guard_facts rowLayout sat) account

end OpenZeppelinPort.ConfidentialTokenMintPrefixConstruction
