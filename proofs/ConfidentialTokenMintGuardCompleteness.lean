import proofs.ConfidentialTokenMintPrefixConstruction
import Noctium.Verification.GuardedSourceEffects

namespace OpenZeppelinPort.ConfidentialTokenMintGuardCompleteness

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeMeaning ConfidentialTokenMintNativeGuards
open ConfidentialTokenMintSupply ConfidentialTokenMintRelation

private abbrev Frame := EvalEnv × LedgerState
private abbrev Step := (Effect × Nat) → Frame → Except String (ForInStep Frame)

variable {ctx : EvalContext} {state next : LedgerState} {env outputs : EvalEnv}


private def initRead := Effect.readCell "initialized" "isInitialized" .bool
private def initCheck := Effect.require (.eq (.ref "isInitialized") (.bool Bool.true))

private abbrev guardedPrefixStep (ctx : EvalContext) :
    (Effect × Nat) → Frame → Except String (ForInStep Frame) := fun item current => do
  let guard := mintPrefixGuards[item.2]?.getD none
  let (updatedEnv, updatedState) ← (mint_semantics_helper% runGuardedEffectStep) ctx
    current.1 current.2 item.1 guard
  pure (ForInStep.yield (updatedEnv, updatedState))

private abbrev guardedPrefixLoop (ctx : EvalContext) (frame : Frame) : Except String Frame :=
  forIn mintPrefixEffects.zipIdx frame (guardedPrefixStep ctx)

private abbrev prefixPageWritePreflight (ctx : EvalContext) : Except String Unit :=
  Noctium.Verification.GuardedSourceEffects.guardedPageWritePreflight
    ctx mintPrefixGuards mintPrefixEffects.zipIdx

private abbrev productionPrefixPageWritePreflight (ctx : EvalContext) : Except String PUnit :=
  forIn mintPrefixEffects.zipIdx PUnit.unit fun item _ =>
    if (mintPrefixGuards[item.2]?.getD none).isSome = Bool.true then
      match item.1.writeTarget with
      | some target =>
        if (ctx.pagedBindings.any (fun binding => binding.pages == target)) = Bool.true then do
          throw "guarded paged OpaqueBytes Map writes unsupported"
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit)
      | _ => pure (ForInStep.yield PUnit.unit)
    else pure (ForInStep.yield PUnit.unit)

private theorem productionPrefixPageWritePreflight_eq (ctx : EvalContext) :
    productionPrefixPageWritePreflight ctx = prefixPageWritePreflight ctx := by
  unfold productionPrefixPageWritePreflight prefixPageWritePreflight
  congr 1

private theorem initial_loop {frame : Frame} {items : List (Effect × Nat)}
    (ctx : EvalContext) (g : Step)
    (ok : forIn ((initRead,0) :: (initCheck,1) :: items) (env,state) g = .ok frame)
    (first : g (initRead,0) (env,state) =
       ForInStep.yield <$> runEffectWithEnv ctx initRead env state)
    (second : ∀ f, g (initCheck,1) f =
       ForInStep.yield <$> runEffectWithEnv ctx initCheck f.1 f.2) :
    state.cells.lookup "initialized" = some (.bool Bool.true) := by
  rw [List.forIn_cons, first] at ok
  by_cases blocked : "initialized" ∈ state.pagedPublished ∧
      ((∃ binding ∈ ctx.pagedBindings, binding.root = "initialized") ∨
       (∃ binding ∈ ctx.pagedBindingsV2, binding.root = "initialized"))
  · simp [runEffectWithEnv, initRead, blocked, List.any_eq_true,
      Bind.bind, Except.bind,
      Functor.map, Except.map, Pure.pure, Except.pure] at ok
  · simp [runEffectWithEnv, initRead, Value.as, canonical_eq, blocked,
      List.any_eq_true] at ok
    cases h : state.cells.lookup "initialized" with
    | none => simp [h, Bind.bind, Except.bind, Functor.map, Except.map] at ok
    | some v =>
      simp only [h] at ok
      cases v
      case bool b =>
        cases b with
        | «true» => rfl
        | «false» =>
          simp [Value.pack] at ok
          rw [second] at ok
          have failed : runEffectWithEnv ctx initCheck
              (("isInitialized", Value.bool Bool.false) :: env) state =
                .error "state transition guard failed" := by with_unfolding_all rfl
          rw [failed] at ok
          cases ok
      all_goals
        simp [Bind.bind, Except.bind, Functor.map,
          Except.map, Pure.pure, Except.pure] at ok

private theorem yieldFrame_map (action : Except String Frame) :
    (do
      let (updatedEnv, updatedState) ← action
      pure (ForInStep.yield (updatedEnv, updatedState))) =
      ForInStep.yield <$> action := by
  cases action with
  | error message => rfl
  | ok frame => cases frame; rfl

/-- The successful guarded loop forces the entering initialization flag. -/
theorem initialized {frame : Frame} (ok : runMintPrefix ctx env state = .ok frame) :
    state.cells.lookup "initialized" = some (.bool Bool.true) := by
  have valid : (mintPrefixGuards.isEmpty ||
      mintPrefixGuards.length == mintPrefixEffects.length) = Bool.true := by
    with_unfolding_all rfl
  have guarded : mintPrefixGuards.all Option.isNone = Bool.false := by
    with_unfolding_all rfl
  have runShape : runMintPrefix ctx env state =
      prefixPageWritePreflight ctx >>= fun _ => guardedPrefixLoop ctx (env, state) := by
    unfold runMintPrefix Noctium.runEffectsWithGuardsAndEnv
    simp only [valid, guarded, Bool.false_eq_true, ite_true, ite_false]
    rw [← productionPrefixPageWritePreflight_eq]
    congr 1
    funext _
    have project : (fun (suffix : Frame) =>
        (pure (suffix.1, suffix.2) : Except String Frame)) =
        (pure : Frame → Except String Frame) := by
      funext suffix
      cases suffix
      rfl
    simp only [project, bind_pure]
  rw [runShape] at ok
  cases preflight : prefixPageWritePreflight ctx with
  | error message => simp [preflight, Bind.bind, Except.bind] at ok
  | ok _ =>
    have loopOk : guardedPrefixLoop ctx (env, state) = .ok frame := by
      simpa [preflight, Bind.bind, Except.bind] using ok
    have first : mintPrefixEffects.zipIdx =
        (initRead,0) :: (initCheck,1) :: mintPrefixEffects.zipIdx.drop 2 := by
      with_unfolding_all rfl
    have split := loopOk
    unfold guardedPrefixLoop at split
    rw [first] at split
    refine initial_loop (ctx := ctx) (state := state) (env := env)
      (frame := frame) (items := mintPrefixEffects.zipIdx.drop 2)
      (guardedPrefixStep ctx) ?_ ?_ ?_
    · simpa using split
    · dsimp only [guardedPrefixStep, initRead, Prod.fst, Prod.snd]
      rw [show mintPrefixGuards[0]?.getD none = none by with_unfolding_all rfl]
      rw [Noctium.runGuardedEffectStep_unguarded_readCell]
      rw [Noctium.runEffectsWithEnv_singleton_no_writeTarget ctx
        (.readCell "initialized" "isInitialized" .bool) env state rfl]
      exact yieldFrame_map _
    · intro f
      rcases f with ⟨frameEnv, frameState⟩
      dsimp only [guardedPrefixStep, initCheck, Prod.fst, Prod.snd]
      rw [show mintPrefixGuards[1]?.getD none = none by with_unfolding_all rfl]
      rw [Noctium.runGuardedEffectStep_unguarded_require]
      rw [Noctium.runEffectsWithEnv_singleton_no_writeTarget ctx
        (.require (.eq (.ref "isInitialized") (.bool Bool.true))) frameEnv frameState rfl]
      exact yieldFrame_map _

def readNames : List String :=
  ["%input_isInitialized", "%input_registered", "%input_recipientKey_x", "%input_recipientKey_y",
   "%input_previousPending_c1x", "%input_previousPending_c1y", "%input_previousPending_c2x", "%input_previousPending_c2y",
   "%input_memoListPresent", "%input_epochPresent", "%input_actualEpoch", "%input_oldSupply"]

def wireNames : List String :=
  ["%v117", "%v118", "%v119", "%v120",
   "%v121", "%v122", "%v123", "%v124",
   "%v125", "%v126", "%v127", "%v128",
   "%v129", "%v130", "%v131", "%v132",
   "%v133", "%v134", "%v135", "%v136"]

def names := readNames ++ wireNames

def dependencies : List String :=
  ["%input_recipientPk_x", "%input_recipientPk_y", "%input_previousC1X", "%input_previousC1Y",
   "%input_previousC2X", "%input_previousC2Y", "%input_epoch",
   "%input_recipient_call_chunk_1", "%input_recipient_call_chunk_0"]

theorem read_names : publicNames.drop 7 = readNames := rfl

theorem distinct : (names ++ dependencies).Nodup := by decide

/-- Source success fixes the two required flags and the matching records.
Presence selects either the original address or a zero-padded reset path. -/
def fields (w : Assignment) (memos epochs : _root_.Bool) (supply : Scalar) :
    List (String × Scalar) :=
  [("%input_isInitialized", one),
   ("%input_registered", one),
   ("%input_recipientKey_x", w "%input_recipientPk_x"),
   ("%input_recipientKey_y", w "%input_recipientPk_y"),
   ("%input_previousPending_c1x", w "%input_previousC1X"),
   ("%input_previousPending_c1y", w "%input_previousC1Y"),
   ("%input_previousPending_c2x", w "%input_previousC2X"),
   ("%input_previousPending_c2y", w "%input_previousC2Y"),
   ("%input_memoListPresent", bit memos),
   ("%input_epochPresent", bit epochs),
   ("%input_actualEpoch", w "%input_epoch"),
   ("%input_oldSupply", supply),
   ("%v117", one),
   ("%v118", one),
   ("%v119", one),
   ("%v120", one),
   ("%v121", one),
   ("%v122", one),
   ("%v123", one),
   ("%v124", one),
   ("%v125", one),
   ("%v126", one),
   ("%v127", bit memos),
   ("%v128", bit (!memos)),
   ("%v129", bit (!memos)),
   ("%v130", if memos then zero else w "%input_recipient_call_chunk_1"),
   ("%v131", if memos then zero else w "%input_recipient_call_chunk_0"),
   ("%v132", bit epochs),
   ("%v133", bit (!epochs)),
   ("%v134", bit (!epochs)),
   ("%v135", if epochs then zero else w "%input_recipient_call_chunk_1"),
   ("%v136", if epochs then zero else w "%input_recipient_call_chunk_0")]

def install (base : Assignment) (memos epochs : _root_.Bool) (supply : Scalar) : Assignment :=
  fun name => ((fields base memos epochs supply).lookup name).getD (base name)

theorem frame (base : Assignment) (memos epochs : _root_.Bool) (supply : Scalar)
    {name : String} (outside : name ∉ names) :
    install base memos epochs supply name = base name := by
  have miss : (fields base memos epochs supply).lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p h
    apply bne_iff_ne.mpr
    intro eq
    rw [eq] at outside
    exact outside (List.mem_map_of_mem (f := Prod.fst) h)
  rw [install, miss]
  rfl

structure Bound (w : Assignment) (memos epochs : _root_.Bool) (supply : Scalar) : Prop where
  initialized : w "%input_isInitialized" = one
  registered : w "%input_registered" = one
  keyX : w "%input_recipientKey_x" = w "%input_recipientPk_x"
  keyY : w "%input_recipientKey_y" = w "%input_recipientPk_y"
  previous1X : w "%input_previousPending_c1x" = w "%input_previousC1X"
  previous1Y : w "%input_previousPending_c1y" = w "%input_previousC1Y"
  previous2X : w "%input_previousPending_c2x" = w "%input_previousC2X"
  previous2Y : w "%input_previousPending_c2y" = w "%input_previousC2Y"
  memoPresent : w "%input_memoListPresent" = bit memos
  epochPresent : w "%input_epochPresent" = bit epochs
  actualEpoch : w "%input_actualEpoch" = w "%input_epoch"
  oldSupply : w "%input_oldSupply" = supply
  v117 : w "%v117" = one
  v118 : w "%v118" = one
  v119 : w "%v119" = one
  v120 : w "%v120" = one
  v121 : w "%v121" = one
  v122 : w "%v122" = one
  v123 : w "%v123" = one
  v124 : w "%v124" = one
  v125 : w "%v125" = one
  v126 : w "%v126" = one
  v127 : w "%v127" = bit memos
  v128 : w "%v128" = bit (!memos)
  v129 : w "%v129" = bit (!memos)
  v130 : w "%v130" = (if memos then zero else w "%input_recipient_call_chunk_1")
  v131 : w "%v131" = (if memos then zero else w "%input_recipient_call_chunk_0")
  v132 : w "%v132" = bit epochs
  v133 : w "%v133" = bit (!epochs)
  v134 : w "%v134" = bit (!epochs)
  v135 : w "%v135" = (if epochs then zero else w "%input_recipient_call_chunk_1")
  v136 : w "%v136" = (if epochs then zero else w "%input_recipient_call_chunk_0")

theorem installed (base : Assignment) (memos epochs : _root_.Bool) (supply : Scalar) :
    Bound (install base memos epochs supply) memos epochs supply := by
  constructor <;> rfl

theorem Bound.congr {w w' : Assignment} {memos epochs : _root_.Bool} {supply : Scalar}
    (h : Bound w memos epochs supply)
    (same : ∀ n ∈ names ++ dependencies, w' n = w n) : Bound w' memos epochs supply := by
  cases h
  constructor <;> repeat' rw [same _ (by decide)]
  all_goals assumption

variable {w : Witness} {memos epochs : _root_.Bool} {supply : Scalar} {hash : Hash}

private theorem binary {x : Scalar} {b : _root_.Bool} (eq : x = bit b) : x = zero ∨ x = one := by
  cases b <;> simp [eq, bit]

private theorem tested {z x y : Scalar} (result : z = one) (same : x = y) :
    z = bit (decide (x = y)) := by rw [same, decide_eq_true (rfl : y = y)]; exact result

private theorem required {z : Scalar} (result : z = one) : z ≠ zero := result.symm ▸ zero_ne_one.symm

private theorem selected {x y : Scalar} {b : _root_.Bool} (flag : x = bit b) (result : y = bit b) :
    (x = zero ∨ x = one) ∧ y = (if x = one then one else zero) := by
  cases b <;> simp [flag, result, bit, zero_ne_one]

private theorem reset_test {x y : Scalar} {b : _root_.Bool} (flag : x = bit b)
    (result : y = bit (!b)) : y = bit (decide (x = zero)) := by
  cases b <;> simp [flag, result, bit, zero_ne_one.symm]

private theorem enabled {x y : Scalar} {b : _root_.Bool} (flag : x = bit b) (result : y = bit b) :
    (one = zero ∨ one = one) ∧ y = (if one = one then x else zero) :=
  ⟨Or.inr rfl, result.trans flag.symm⟩

private theorem chunk {x y : Scalar} {b : _root_.Bool} (v : Scalar) (flag : x = bit (!b))
    (result : y = if b then zero else v) :
    (x = zero ∨ x = one) ∧ y = (if x = one then v else zero) := by
  cases b <;> simp [flag, result, bit, zero_ne_one]

set_option maxHeartbeats 1000000 in
theorem constraints (h : Bound w.native memos epochs supply)
    (keyX : w.native "%input_recipientPk_x" = w.native "%v1")
    (keyY : w.native "%input_recipientPk_y" = w.native "%v2")
    (time : (w.native "%input_epoch").val < 2 ^ 64) (amount : supply.val < 2 ^ 128) :
    ∀ row ∈ expectedRows, Holds ctx hash w row := by
  repeat' first
    | exact True.intro
    | exact Eq.refl _
    | exact Or.inr rfl
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    | exact List.forall_mem_nil _


  · exact Or.inr h.initialized
  · exact Or.inr h.registered
  · exact binary h.memoPresent
  · exact binary h.epochPresent
  · change (w.native "%input_actualEpoch").val < 2 ^ 64
    rwa [h.actualEpoch]
  · change (w.native "%input_oldSupply").val < 2 ^ 128
    rwa [h.oldSupply]
  · exact tested h.v117 h.initialized
  · exact required h.v117
  · exact tested h.v118 h.registered
  · exact required h.v118
  · exact tested h.v119 (h.keyX.trans keyX)
  · exact required h.v119
  · exact tested h.v120 (h.keyY.trans keyY)
  · exact required h.v120
  · exact tested h.v121 h.previous1X
  · exact required h.v121
  · exact tested h.v122 h.previous1Y
  · exact required h.v122
  · exact tested h.v123 h.previous2X
  · exact required h.v123
  · exact tested h.v124 h.previous2Y
  · exact required h.v124
  · exact tested h.v125 h.actualEpoch
  · exact required h.v125
  · exact selected (b := Bool.true) h.registered h.v126
  · exact selected h.memoPresent h.v127
  · exact reset_test h.memoPresent h.v128
  · exact enabled h.v128 h.v129
  · exact binary h.v129
  · exact chunk (w.native "%input_recipient_call_chunk_1") h.v129 h.v130
  · exact chunk (w.native "%input_recipient_call_chunk_0") h.v129 h.v131
  · exact binary h.v129
  · exact binary h.v129
  · exact binary h.v129
  · exact selected h.epochPresent h.v132
  · exact reset_test h.epochPresent h.v133
  · exact enabled h.v133 h.v134
  · exact binary h.v134
  · exact chunk (w.native "%input_recipient_call_chunk_1") h.v134 h.v135
  · exact chunk (w.native "%input_recipient_call_chunk_0") h.v134 h.v136
  · exact binary h.v134
  · exact binary h.v134
  · exact binary h.v134

open ConfidentialTokenMintSourceInputs (environment)
open ConfidentialTokenMintPrefixConstruction (AccountReads)
open ConfidentialTokenMintNativeReads (recipient)

variable {streams : InputStreams} {ms : Option (List (List Value))} {old : Option Nat}

/-- Source acceptance fixes the initialized flag, registered key, previous
ciphertext, successor epoch, and their stored representations. The entering
supply and optional child observations identify the ledger being read. -/
theorem from_source (bound : Bound w.native ms.isSome old.isSome supply)
    (keyX : w.native "%input_recipientPk_x" = w.native "%v1")
    (keyY : w.native "%input_recipientPk_y" = w.native "%v2")
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (fits : supply.val ≤ uint128Max)
    (history : MintHistory state (recipient w.native) ms old)
    (success : mintEntry.run ctx (environment w streams) state = .ok (outputs,next)) :
    (∀ row ∈ expectedRows, Holds ctx hash w row) ∧
    state.cells.lookup "initialized" = some (.bool Bool.true) ∧
    state.cells.lookup "totalSupply" = some (.uint uint128Max (w.native "%input_oldSupply").val) ∧
    (w.native "%input_actualEpoch").val = old.getD 0 + 1 ∧
    MintEnteringRecords state (recipient w.native)
      (w.native "%input_recipientKey_x").val (w.native "%input_recipientKey_y").val
      (w.native "%input_previousPending_c1x").val (w.native "%input_previousPending_c1y").val
      (w.native "%input_previousPending_c2x").val (w.native "%input_previousPending_c2y").val := by
  obtain ⟨time, width, _⟩ :=
    mint_history_success ctx _ outputs state next _ _ (w.native "%input_epoch").val
      ms old modulus supplyCell fits rfl rfl history success
  obtain ⟨_, circuit, _⟩ := mint_run_steps ctx _ state outputs next success
  obtain ⟨value, _, _, _, n₁, n₂, memo, amount, _, input, _, _, _, _, _, result, credit⟩ :=
    mint_circuit_success ctx _ outputs circuit
  obtain ⟨_, _, _, _, pre, _⟩ := mint_run_success ctx _ state outputs next supply.val value
    modulus supplyCell input fits credit.1 success
  have init := initialized pre
  rw [result] at pre
  have before := mint_prefix_inputs (mintEffectContext ctx)
    (mintCircuitOutputs n₁ n₂ memo amount ++ environment w streams) (mintInitial state) _ _
    (recipient w.native)
    (w.native "%input_recipientPk_x").val (w.native "%input_recipientPk_y").val
    (w.native "%input_previousC1X").val (w.native "%input_previousC1Y").val
    (w.native "%input_previousC2X").val (w.native "%input_previousC2Y").val
    (show MintInputBindings (mintCircuitOutputs n₁ n₂ memo amount ++ environment w streams)
      (recipient w.native) (w.native "%input_recipientPk_x").val (w.native "%input_recipientPk_y").val
      (w.native "%input_previousC1X").val (w.native "%input_previousC1Y").val
      (w.native "%input_previousC2X").val (w.native "%input_previousC2Y").val by
        constructor <;> rfl) pre
  refine ⟨constraints bound keyX keyY (by omega) (by unfold uint128Max at fits; omega),
    init, ?_, ?_, ?_⟩
  · rwa [bound.oldSupply]
  · rwa [bound.actualEpoch]
  · rw [bound.keyX, bound.keyY, bound.previous1X, bound.previous1Y, bound.previous2X, bound.previous2Y]
    exact ⟨before.registered, before.pending⟩

/-- Only the native scalar assignment changes. The other three lanes
are shared with the witness for the earlier rows. -/
def extend (base : Witness) (memos epochs : _root_.Bool) (supply : Scalar) : Witness :=
  {base with native := install base.native memos epochs supply}

theorem source_unchanged (base : Witness) (memos epochs : _root_.Bool) (supply : Scalar)
    (streams : InputStreams) :
    environment (extend base memos epochs supply) streams = environment base streams := rfl

/-- Construct all 32 scalar lanes for the decoded interval. The source
environment and private tape are unchanged. No row constraint or read
equality on the new lanes is assumed. -/
theorem checked_extension {bytes : ArtifactBytes.Bytes} {p : MintProgram}
    (checked : ConfidentialTokenMintNativeGuards.check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (base : Witness) (hash : Hash)
    (keyX : base.native "%input_recipientPk_x" = base.native "%v1")
    (keyY : base.native "%input_recipientPk_y" = base.native "%v2")
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (fits : supply.val ≤ uint128Max)
    (history : MintHistory state (recipient base.native) ms old)
    (success : mintEntry.run ctx (environment base streams) state = .ok (outputs,next)) :
    let w := extend base ms.isSome old.isSome supply
    (∀ row ∈ (p.rows.drop 189).take 116, Holds ctx hash w row) ∧
    (∀ name ∉ names, w.native name = base.native name) ∧
    w.native "%input_memoListPresent" = bit ms.isSome ∧
    w.native "%input_epochPresent" = bit old.isSome ∧
    state.cells.lookup "totalSupply" = some (.uint uint128Max (w.native "%input_oldSupply").val) ∧
    ((ms.getD []).length < 2 ^ 64 - 1 → AccountReads state w ms old) := by
  let w := extend base ms.isSome old.isSome supply
  have bound : Bound w.native ms.isSome old.isSome supply := installed ..
  obtain ⟨rows, init, supplyRead, actual, records⟩ :=
    from_source (w := w) (streams := streams) (hash := hash) bound keyX keyY modulus supplyCell fits
      history success
  rw [(ConfidentialTokenMintNativeGuards.check_sound checked decoded).2.2.2.2]
  refine ⟨rows, fun _ h => frame _ _ _ _ h, bound.memoPresent, bound.epochPresent,
    supplyRead, fun room => ⟨?_, records, history, actual, room⟩⟩
  change state.cells.lookup "initialized" = some (.bool (decide (w.native "%input_isInitialized" = one)))
  rw [bound.initialized]
  exact init

end OpenZeppelinPort.ConfidentialTokenMintGuardCompleteness
