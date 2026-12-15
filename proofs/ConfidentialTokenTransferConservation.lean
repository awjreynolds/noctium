import proofs.ConfidentialTokenMintDecryption
import proofs.ConfidentialTokenMintFrame
import proofs.ConfidentialTokenMintRun
import proofs.ConfidentialTokenMintBalanceConstruction

namespace OpenZeppelinPort.ConfidentialTokenTransferConservation

open Noctium
open ConfidentialTokenMintSupply

variable {G : Type}

/-- Select the production transfer entrypoint, including its circuit,
    assertions, guarded ledger effects and return expression. -/
def transferEntry : Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints[3]'(by decide)

private theorem transfer_entry_no_paged_bindings : transferEntry.pagedBindings = [] := by
  unfold transferEntry
  with_unfolding_all rfl

private theorem transfer_entry_no_paged_bindings_v2 : transferEntry.pagedBindingsV2 = [] := by
  unfold transferEntry
  with_unfolding_all rfl

def transferInitial (state : LedgerState) : LedgerState :=
  mintInitial state

private def transferAllowed : Effect → _root_.Bool
  | .readCell .. | .memberPath .. | .readCompositePath .. | .require .. |
      .listReset .. | .counterReset .. | .counterAdjust .. |
      .counterRead .. | .writeCompositePath .. | .listPushFront .. => _root_.Bool.true
  | _ => _root_.Bool.false

private theorem transfer_effects_allowed :
    transferEntry.effects.all transferAllowed = _root_.Bool.true := by
  unfold transferEntry
  with_unfolding_all rfl

def transferGuardAllowed (effect : Effect) (guard : Option (Expr .bool)) : _root_.Bool :=
  match effect with
  | .listReset .. | .counterReset .. => _root_.Bool.true
  | _ => guard.isNone

theorem transfer_guard_shape :
    transferEntry.effects.zipIdx.all (fun item =>
      transferGuardAllowed item.1 (transferEntry.effectGuards[item.2]?.getD none)) =
      _root_.Bool.true := by
  unfold transferGuardAllowed transferEntry
  with_unfolding_all rfl

private abbrev Frame := EvalEnv × LedgerState

private def nextFrame : ForInStep Frame → Frame
  | .yield frame | .done frame => frame

private theorem forIn_cells {α : Type} (items : List α) (before after : Frame)
    (step : α → Frame → Except String (ForInStep Frame))
    (success : forIn items before step = .ok after)
    (preserves : ∀ item ∈ items, ∀ frame next,
      step item frame = .ok next → (nextFrame next).2.cells = frame.2.cells) :
    after.2.cells = before.2.cells := by
  induction items generalizing before with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at success
    rw [success]
  | cons item items ih =>
    rw [List.forIn_cons] at success
    cases stepped : step item before with
    | error msg => simp [stepped, Bind.bind, Except.bind] at success
    | ok next =>
      have same := preserves item List.mem_cons_self before next stepped
      cases next with
      | done next =>
        simp [stepped, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        simpa [nextFrame, success] using same
      | yield next =>
        simp only [stepped, Bind.bind, Except.bind] at success
        exact (ih next success (fun current membership =>
          preserves current (List.mem_cons_of_mem item membership))).trans same

private theorem transfer_active_cells (ctx : EvalContext) (frame result : Frame)
    (effect : Effect) (admitted : transferAllowed effect = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedActiveEffect) ctx frame.1 frame.2 effect =
      .ok result) : result.2.cells = frame.2.cells := by
  mint_unfold_semantics runGuardedActiveEffect
  cases effect <;> simp only [transferAllowed, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only at success
    repeat' first
      | (cases success; rfl)
      | mint_peel_success success
      | split at success

private theorem transfer_step_cells (ctx : EvalContext) (frame result : Frame)
    (effect : Effect) (guard : Option (Expr .bool))
    (admitted : transferAllowed effect = _root_.Bool.true)
    (supported : transferGuardAllowed effect guard = _root_.Bool.true)
    (success : (mint_semantics_helper% runGuardedEffectStep) ctx frame.1 frame.2 effect guard =
      .ok result) : result.2.cells = frame.2.cells := by
  cases guard with
  | none =>
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)] at success
    exact transfer_active_cells ctx frame result effect admitted success
  | some condition =>
    cases effect <;> simp [transferGuardAllowed] at supported
    all_goals
      mint_unfold_semantics runGuardedEffectStep
      dsimp only at success
      repeat' first
        | (cases success; rfl)
        | (apply transfer_active_cells ctx frame _ _ admitted; assumption)
        | contradiction
        | mint_peel_success success
        | split at success

private theorem effects_preserve_cells (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState)
    (run : runEffectsWithGuardsAndEnv ctx transferEntry.effects transferEntry.effectGuards
      env state = .ok (env', next)) : next.cells = state.cells := by
  have valid : (transferEntry.effectGuards.isEmpty ||
      transferEntry.effectGuards.length == transferEntry.effects.length) =
      _root_.Bool.true := by
    unfold transferEntry
    with_unfolding_all rfl
  have guarded : transferEntry.effectGuards.all Option.isNone = _root_.Bool.false := by
    unfold transferEntry
    with_unfolding_all rfl
  rw [runEffectsWithGuardsAndEnv, valid, guarded] at run
  simp only [ite_true] at run
  mint_peel_success run
  change ((forIn (m := Except String) transferEntry.effects.zipIdx (env, state)
    (_ : Effect × Nat → Frame → Except String (ForInStep Frame))) >>= fun
      (frame : Frame) => (pure (frame.1, frame.2) : Except String Frame)) = _ at run
  have project : (fun (frame : Frame) =>
      (pure (frame.1, frame.2) : Except String Frame)) =
      (pure : Frame → Except String Frame) := by
    funext frame
    cases frame
    rfl
  rw [project, bind_pure] at run
  refine forIn_cells _ _ _ _ run ?_
  rintro ⟨effect, index⟩ membership frame next stepped
  have admitted := List.all_eq_true.mp transfer_effects_allowed effect
    (List.fst_mem_of_mem_zipIdx membership)
  have supported := List.all_eq_true.mp transfer_guard_shape (effect, index) membership
  clear membership run
  dsimp only [Prod.fst, Prod.snd] at stepped
  obtain ⟨after, active, yielded⟩ := MintTrace.bind_ok stepped
  cases yielded
  exact transfer_step_cells ctx frame after effect
    (transferEntry.effectGuards[index]?.getD none) admitted supported active

/-- Every successful source transfer leaves every cell untouched, including
    totalSupply. The result uses the source effects rather than a supply premise. -/
theorem transfer_preserves_supply (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    next.cells.lookup "totalSupply" = state.cells.lookup "totalSupply" := by
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint transferEntry with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok value =>
    rw [disclosure] at run
    cases value
    simp only [Bind.bind, Except.bind] at run
    cases circuit : transferEntry.circuit.run ctx env with
    | error message => rw [circuit] at run; contradiction
    | ok values =>
      rw [circuit] at run
      rw [transfer_entry_no_paged_bindings, transfer_entry_no_paged_bindings_v2] at run
      dsimp only at run
      cases effects : runEffectsWithGuardsAndEnv (mintEffectContext ctx) transferEntry.effects
          transferEntry.effectGuards (values ++ env) (transferInitial state) with
      | error message =>
        simp only [transferInitial, mintInitial, mintEffectContext] at effects
        rw [effects] at run
        contradiction
      | ok frame =>
        obtain ⟨finalEnv, finalState⟩ := frame
        simp only [transferInitial, mintInitial, mintEffectContext] at effects
        rw [effects] at run
        dsimp only at run
        cases returns : Entrypoint.evalReturns (mintEffectContext ctx) transferEntry finalEnv with
        | error message =>
          unfold mintEffectContext at returns
          rw [returns] at run
          contradiction
        | ok returned =>
          unfold mintEffectContext at returns
          rw [returns] at run
          have same := effects_preserve_cells (mintEffectContext ctx) (values ++ env) finalEnv
            (transferInitial state) finalState (by
              simpa only [transferInitial, mintInitial, mintEffectContext] using effects)
          cases run
          simpa only [transferInitial, mintInitial, mintEffectContext] using
            congrArg (fun cells => cells.lookup "totalSupply") same

private theorem zero_add (g : MintGroup G) (x : G) : g.add g.zero x = x := by
  rw [g.comm, g.add_zero]

private theorem neg_add (g : MintGroup G) (x : G) :
    g.add (g.neg x) x = g.zero := by
  rw [g.comm, g.add_neg]

private theorem unique_neg (g : MintGroup G) (x y : G)
    (h : g.add x y = g.zero) : y = g.neg x := by
  calc
    y = g.add y g.zero := (g.add_zero y).symm
    _ = g.add y (g.add x (g.neg x)) := by rw [g.add_neg]
    _ = g.add (g.add y x) (g.neg x) := (g.assoc _ _ _).symm
    _ = g.add g.zero (g.neg x) := by rw [g.comm y x, h]
    _ = g.neg x := zero_add g _

private theorem neg_neg (g : MintGroup G) (x : G) : g.neg (g.neg x) = x := by
  have h := unique_neg g (g.neg x) x (neg_add g x)
  exact h.symm

private theorem rearrange (g : MintGroup G) (a b c d : G) :
    g.add (g.add a b) (g.add c d) =
      g.add (g.add a c) (g.add b d) := by
  rw [g.assoc, ← g.assoc b, g.comm b c, g.assoc c, ← g.assoc]

private theorem neg_pair (g : MintGroup G) (x y : G) :
    g.neg (g.add x y) = g.add (g.neg x) (g.neg y) := by
  apply (unique_neg g (g.add x y) (g.add (g.neg x) (g.neg y)) ?_).symm
  rw [rearrange, g.add_neg, g.add_neg, g.add_zero]

private theorem scale_zero (g : MintGroup G) (n : Nat) :
    g.scale n g.zero = g.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MintGroup.scale, ih, g.add_zero]

private theorem scale_neg (g : MintGroup G) (n : Nat) (x : G) :
    g.scale n (g.neg x) = g.neg (g.scale n x) := by
  apply unique_neg g (g.scale n x) (g.scale n (g.neg x))
  rw [← g.scale_add, g.add_neg, scale_zero]

private theorem cancel_pair (g : MintGroup G) (x y : G) :
    g.add (g.add x (g.neg y)) y = x := by
  rw [g.assoc, neg_add, g.add_zero]

/-! The only new group oracle law required by transfer is negation. The
    existing mint model supplies addition and both scalar multiplications. -/
structure TransferJubjubModel (ctx : EvalContext) (G : Type) where
  base : MintJubjubModel ctx G
  pointNeg : ∀ {p q}, ctx.jubjub.neg p = .ok q →
    base.point q = base.group.neg (base.point p)

/-- Successful source calls for both ciphertext updates. This relation records
    oracle results, not a postulated balance transition. -/
structure TransferOracleCalls (ctx : EvalContext)
    (value senderSecret debitR creditR : Nat)
    (senderKey recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2
      nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat) where
  valueBound : value ≤ uint128Max
  secretBound : senderSecret < Jubjub.scalarOrder
  debitBound : debitR < Jubjub.scalarOrder
  creditBound : creditR < Jubjub.scalarOrder
  senderKeyFromSecret : ctx.jubjub.mulGenerator senderSecret = .ok senderKey
  ownerRead1 : ctx.jubjub.fromCoordinates oldOwner1.1 oldOwner1.2 = .ok oldOwner1
  ownerRead2 : ctx.jubjub.fromCoordinates oldOwner2.1 oldOwner2.2 = .ok oldOwner2
  recipientRead1 : ctx.jubjub.fromCoordinates oldRecipient1.1 oldRecipient1.2 = .ok oldRecipient1
  recipientRead2 : ctx.jubjub.fromCoordinates oldRecipient2.1 oldRecipient2.2 = .ok oldRecipient2
  amount : Nat × Nat
  amountMul : ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount
  debitMask : Nat × Nat
  debitMaskMul : ctx.jubjub.mulGenerator debitR = .ok debitMask
  debitMaskNeg : Nat × Nat
  debitMaskNegRun : ctx.jubjub.neg debitMask = .ok debitMaskNeg
  ownerNext1 : ctx.jubjub.add oldOwner1 debitMaskNeg = .ok nextOwner1
  debitShared : Nat × Nat
  debitSharedMul : ctx.jubjub.mul senderKey debitR = .ok debitShared
  debitAmount : Nat × Nat
  debitAmountAdd : ctx.jubjub.add amount debitShared = .ok debitAmount
  debitAmountNeg : Nat × Nat
  debitAmountNegRun : ctx.jubjub.neg debitAmount = .ok debitAmountNeg
  ownerNext2 : ctx.jubjub.add oldOwner2 debitAmountNeg = .ok nextOwner2
  creditMask : Nat × Nat
  creditMaskMul : ctx.jubjub.mulGenerator creditR = .ok creditMask
  recipientNext1 : ctx.jubjub.add oldRecipient1 creditMask = .ok nextRecipient1
  recipientWithAmount : Nat × Nat
  recipientAmountAdd : ctx.jubjub.add oldRecipient2 amount = .ok recipientWithAmount
  creditShared : Nat × Nat
  creditSharedMul : ctx.jubjub.mul recipientKey creditR = .ok creditShared
  recipientNext2 : ctx.jubjub.add recipientWithAmount creditShared = .ok nextRecipient2

private theorem debit_delta {ctx : EvalContext} (model : TransferJubjubModel ctx G)
    {value senderSecret debitR creditR : Nat}
    {senderKey recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2
      nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat}
    (calls : TransferOracleCalls ctx value senderSecret debitR creditR senderKey recipientKey
      oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 nextOwner1 nextOwner2
      nextRecipient1 nextRecipient2) :
    model.base.decrypt senderSecret nextOwner1 nextOwner2 =
      model.base.group.add (model.base.decrypt senderSecret oldOwner1 oldOwner2)
        (model.base.group.neg (model.base.encode value)) := by
  let g := model.base.group
  have amountSmall := Nat.lt_of_le_of_lt calls.valueBound uint128_below_jubjub_order
  have amountEq : model.base.point calls.amount = model.base.encode value := by
    rw [model.base.generatorMul amountSmall]
    · rfl
    · simpa [Nat.mod_eq_of_lt amountSmall] using calls.amountMul
  have keyEq : model.base.point senderKey = model.base.encode senderSecret :=
    model.base.generatorMul calls.secretBound calls.senderKeyFromSecret
  have maskEq : model.base.point calls.debitMask = model.base.encode debitR :=
    model.base.generatorMul calls.debitBound calls.debitMaskMul
  have sharedEq : model.base.point calls.debitShared =
      g.scale senderSecret (model.base.encode debitR) := by
    rw [model.base.pointMul calls.debitBound calls.debitSharedMul, keyEq]
    exact g.scale_comm debitR senderSecret model.base.generator
  have first : model.base.point nextOwner1 =
      g.add (model.base.point oldOwner1) (g.neg (model.base.encode debitR)) := by
    rw [model.base.pointAdd calls.ownerNext1,
      model.pointNeg calls.debitMaskNegRun, maskEq]
  have second : model.base.point nextOwner2 =
      g.add (model.base.point oldOwner2)
        (g.neg (g.add (model.base.encode value)
          (g.scale senderSecret (model.base.encode debitR)))) := by
    rw [model.base.pointAdd calls.ownerNext2,
      model.pointNeg calls.debitAmountNegRun,
      model.base.pointAdd calls.debitAmountAdd, amountEq, sharedEq]
  have old := (g.decrypt_eq _ _ _).mp
    (show g.add (model.base.point oldOwner2)
        (g.neg (g.scale senderSecret (model.base.point oldOwner1))) =
        model.base.decrypt senderSecret oldOwner1 oldOwner2 from rfl)
  apply (g.decrypt_eq _ _ _).mpr
  rw [first, second, g.scale_add, scale_neg]
  rw [old, neg_pair]
  exact rearrange g _ _ _ _

/-- The recipient gains exactly the amount the sender loses. The bounded
    plaintext and the sender's decryption assertion identify the witness. -/
theorem oracle_transfer_conserves {ctx : EvalContext} (model : TransferJubjubModel ctx G)
    {value senderSecret recipientSecret debitR creditR senderAmount recipientAmount plaintext : Nat}
    {senderKey recipientKey oldOwner1 oldOwner2 oldRecipient1 oldRecipient2
      nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat}
    (calls : TransferOracleCalls ctx value senderSecret debitR creditR senderKey recipientKey
      oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 nextOwner1 nextOwner2
      nextRecipient1 nextRecipient2)
    (recipientKeyEq : model.base.point recipientKey = model.base.encode recipientSecret)
    (senderPrior : model.base.decrypt senderSecret oldOwner1 oldOwner2 =
      model.base.encode senderAmount)
    (recipientPrior : model.base.decrypt recipientSecret oldRecipient1 oldRecipient2 =
      model.base.encode recipientAmount)
    (senderBound : senderAmount ≤ uint128Max)
    (recipientFits : recipientAmount + value ≤ uint128Max)
    (witnessBound : plaintext < 2 ^ 248)
    (assertedDecrypt : model.base.decrypt senderSecret oldOwner1 oldOwner2 =
      model.base.encode plaintext)
    (spendable : value ≤ plaintext) :
    plaintext = senderAmount ∧ value ≤ senderAmount ∧
    model.base.decrypt senderSecret nextOwner1 nextOwner2 =
      model.base.encode (senderAmount - value) ∧
    model.base.decrypt recipientSecret nextRecipient1 nextRecipient2 =
      model.base.encode (recipientAmount + value) ∧
    (senderAmount - value) + (recipientAmount + value) = senderAmount + recipientAmount := by
  have witnessEq : plaintext = senderAmount := by
    apply model.base.encode_injective
      (Nat.lt_trans witnessBound (by decide : 2 ^ 248 < Jubjub.scalarOrder))
      (Nat.lt_of_le_of_lt senderBound uint128_below_jubjub_order)
    exact assertedDecrypt.symm.trans senderPrior
  have noOverspend : value ≤ senderAmount := witnessEq ▸ spendable
  have senderNext : model.base.decrypt senderSecret nextOwner1 nextOwner2 =
      model.base.encode (senderAmount - value) := by
    rw [debit_delta model calls, senderPrior]
    have split : model.base.encode senderAmount =
        model.base.group.add (model.base.encode (senderAmount - value))
          (model.base.encode value) := by
      change model.base.group.scale senderAmount model.base.generator =
        model.base.group.add
          (model.base.group.scale (senderAmount - value) model.base.generator)
          (model.base.group.scale value model.base.generator)
      rw [← model.base.group.add_scale, Nat.sub_add_cancel noOverspend]
    rw [split, model.base.group.assoc, model.base.group.add_neg,
      model.base.group.add_zero]
  have credit : MintCredit ctx value recipientKey oldRecipient1 oldRecipient2
      nextRecipient1 nextRecipient2 creditR := by
    exact ⟨calls.valueBound, calls.creditBound, oldRecipient1, oldRecipient2,
      calls.creditMask, calls.amount, calls.recipientWithAmount, calls.creditShared,
      calls.recipientRead1, calls.recipientRead2, calls.creditMaskMul,
      calls.recipientNext1, calls.amountMul, calls.recipientAmountAdd,
      calls.creditSharedMul, calls.recipientNext2⟩
  have recipientNext := (mint_credit_decrypts model.base credit recipientKeyEq
    recipientPrior recipientFits).1
  exact ⟨witnessEq, noOverspend, senderNext, recipientNext, by omega⟩

/-- Split the successful production call into its actual circuit, ledger
    effects and return expression. Transfer returns the caller address. -/
theorem transfer_run_steps (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : transferEntry.run ctx env state = .ok (outputs, next)) :
    ∃ circuitOutputs finalEnv returned,
      transferEntry.circuit.run ctx env = .ok circuitOutputs ∧
      runEffectsWithGuardsAndEnv (mintEffectContext ctx)
        transferEntry.effects transferEntry.effectGuards
        (circuitOutputs ++ env) (transferInitial state) = .ok (finalEnv, next) ∧
      Entrypoint.evalReturns (mintEffectContext ctx) transferEntry finalEnv = .ok returned ∧
      outputs = circuitOutputs ++ returned := by
  unfold Entrypoint.run at run
  have legacy : transferEntry.pagedBindings = [] := by with_unfolding_all rfl
  have v2 : transferEntry.pagedBindingsV2 = [] := by with_unfolding_all rfl
  rw [legacy, v2] at run
  cases disclosure : Disclosure.entrypoint transferEntry with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok value =>
    rw [disclosure] at run
    cases value
    simp only [Bind.bind, Except.bind] at run
    cases circuit : transferEntry.circuit.run ctx env with
    | error message => rw [circuit] at run; contradiction
    | ok circuitOutputs =>
      rw [circuit] at run
      dsimp only at run
      cases effects : runEffectsWithGuardsAndEnv (mintEffectContext ctx) transferEntry.effects
          transferEntry.effectGuards (circuitOutputs ++ env) (transferInitial state) with
      | error message =>
        simp only [transferInitial, mintInitial, mintEffectContext] at effects
        rw [effects] at run
        contradiction
      | ok frame =>
        obtain ⟨finalEnv, finalState⟩ := frame
        simp only [transferInitial, mintInitial, mintEffectContext] at effects
        rw [effects] at run
        dsimp only at run
        cases returns : Entrypoint.evalReturns (mintEffectContext ctx) transferEntry finalEnv with
        | error message =>
          unfold mintEffectContext at returns
          rw [returns] at run
          contradiction
        | ok returned =>
          unfold mintEffectContext at returns
          rw [returns] at run
          cases run
          exact ⟨circuitOutputs, finalEnv, returned, rfl, by
            simpa only [transferInitial, mintInitial, mintEffectContext] using effects, returns, rfl⟩

namespace TransferTrace

open MintTrace

def stepsFuel : Nat → {ty : Ty} → Expr ty → List Step
  | 0, _, _ => []
  | n + 1, _, .letE name value body => ⟨name, _, value⟩ :: stepsFuel n body
  | _ + 1, _, _ => []

def tailFuel : (n : Nat) → {ty : Ty} → Expr ty → Expr ty
  | 0, _, expression => expression
  | n + 1, _, .letE _ _ body => tailFuel n body
  | _ + 1, _, expression => expression

def wrapTrace {ty : Ty} : List Step → Expr ty → Expr ty
  | [], expression => expression
  | binding :: rest, expression =>
      .letE binding.name binding.term (wrapTrace rest expression)

private theorem rebuild (n : Nat) {ty : Ty} (expression : Expr ty) :
    expression = wrapTrace (stepsFuel n expression) (tailFuel n expression) := by
  induction n generalizing ty expression with
  | zero => rfl
  | succ n ih =>
    cases expression <;> try rfl
    case letE name value body =>
      simpa only [stepsFuel, tailFuel, wrapTrace] using
        congrArg (Expr.letE name value) (ih body)

private theorem eval_wrap (ctx : EvalContext) (env : EvalEnv)
    (bindings : List Step) (expression : Expr ty) :
    (wrapTrace bindings expression).eval ctx env =
      (extend ctx bindings env >>= fun next => expression.eval ctx next) := by
  induction bindings generalizing env with
  | nil => rfl
  | cons binding rest ih =>
    rw [wrapTrace, Expr.eval.eq_73, extend, bind_assoc]
    simp only [ih]

private theorem entry_circuit : transferEntry.circuit = OpenZeppelinPort.transferValue := by
  unfold transferEntry
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem first_exists : 0 < transferEntry.circuit.outputs.length := by
  rw [entry_circuit]
  unfold OpenZeppelinPort.transferValue
  decide +kernel

private theorem source_first_exists : 0 < OpenZeppelinPort.transferValue.outputs.length := by
  simpa only [entry_circuit] using first_exists

def firstOutput : Output := OpenZeppelinPort.transferValue.outputs[0]'source_first_exists

def firstSteps : List Step := stepsFuel 128 firstOutput.value
def firstTail : Expr firstOutput.ty := tailFuel 128 firstOutput.value

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem output_head : transferEntry.circuit.outputs =
    firstOutput :: transferEntry.circuit.outputs.drop 1 := by
  rw [entry_circuit]
  cases list : OpenZeppelinPort.transferValue.outputs with
  | nil =>
    have positive := source_first_exists
    simp [list] at positive
  | cons head rest => simp [firstOutput, list]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem output_expr : firstOutput.value = wrapTrace firstSteps firstTail := by
  exact rebuild 128 firstOutput.value

private theorem head_ok {ctx : EvalContext} {env out : EvalEnv}
    {o : Output} {rest : List Output}
    (h : evalOutputs ctx env (o :: rest) = .ok out) :
    ∃ value restOut, o.value.eval ctx env = .ok value ∧
      evalOutputs ctx env rest = .ok restOut ∧
      out = (o.name, Value.pack o.ty value) :: restOut := by
  unfold evalOutputs at h
  rw [List.mapM_cons] at h
  obtain ⟨binding, hb, hr⟩ := bind_ok h
  obtain ⟨value, hv, heq⟩ := bind_ok hb
  obtain ⟨restOut, ht, hd⟩ := bind_ok hr
  cases heq
  cases hd
  exact ⟨value, restOut, hv, ht, rfl⟩

/-- A successful actual transfer circuit evaluates the complete shared
    let-chain used by its first public output. -/
theorem first_trace (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ extended, extend ctx firstSteps env = .ok extended := by
  have h := outputs_ok run
  rw [output_head] at h
  obtain ⟨value, rest, evaluated, _, _⟩ := head_ok h
  rw [output_expr, eval_wrap] at evaluated
  obtain ⟨extended, success, _⟩ := bind_ok evaluated
  exact ⟨extended, success⟩

private theorem first_step_name : firstSteps.head?.map Step.name = some "$helper1" := by
  unfold firstSteps firstOutput
  unfold OpenZeppelinPort.transferValue
  with_unfolding_all rfl

private def inputPrefix : List Step := [
  ⟨"$helper1", .bytes 32, .ref "recipient"⟩,
  ⟨"$helper2", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper3", .jubjubPoint, .ref "recipientPk"⟩,
  ⟨"$helper4", .native, .ref "balanceC1X"⟩,
  ⟨"$helper5", .native, .ref "balanceC1Y"⟩,
  ⟨"$helper6", .native, .ref "balanceC2X"⟩,
  ⟨"$helper7", .native, .ref "balanceC2Y"⟩,
  ⟨"$helper8", .native, .ref "pendingC1X"⟩,
  ⟨"$helper9", .native, .ref "pendingC1Y"⟩,
  ⟨"$helper10", .native, .ref "pendingC2X"⟩,
  ⟨"$helper11", .native, .ref "pendingC2Y"⟩,
  ⟨"$helper12", .uint (2 ^ 64 - 1), .ref "epoch"⟩,
  ⟨"$helper14", .bytes 32, .ref "$helper13"⟩,
  ⟨"$helper16", .bytes 32, .ref "$helper15"⟩,
  ⟨"$helper18", .bytes 32, .ref "$helper17"⟩,
  ⟨"$helper22", .uint (2 ^ 248 - 1),
    .letE "$helper19" (.jubjubFromCoordinates (.ref "$helper4") (.ref "$helper5"))
      (.letE "$helper20" (.jubjubFromCoordinates (.ref "$helper6") (.ref "$helper7"))
        (.ref "$helper21"))⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem input_prefix_shape : firstSteps.take 16 = inputPrefix := by
  unfold firstSteps firstOutput OpenZeppelinPort.transferValue inputPrefix
  with_unfolding_all rfl

private def keyPrefix : List Step := [
  ⟨"$helper23", .jubjubPoint, .jubjubFromCoordinates (.native 0) (.native 1)⟩,
  ⟨"$helper24", .bytes 32, .persistentHash32 (.ref "$helper14")⟩,
  ⟨"$helper25", .jubjubScalar,
    .jubjubScalarFromNative (.bytesField (.persistentHashVector32
      [.bytes32Literal ([69,108,71,97,109,97,108,58,115,101,99,114,101,116,84,111,83,99,
        97,108,97,114] ++ List.replicate 10 0), .ref "$helper16"]) 1)⟩,
  ⟨"$helper26", .jubjubPoint, .jubjubMulGenerator (.ref "$helper25")⟩,
  ⟨"$helper27", .jubjubPoint,
    .jubjubFromCoordinates (.ref "$helper4") (.ref "$helper5")⟩,
  ⟨"$helper28", .jubjubPoint,
    .jubjubFromCoordinates (.ref "$helper6") (.ref "$helper7")⟩,
  ⟨"$helper29", .jubjubPoint,
    .jubjubFromCoordinates (.ref "$helper8") (.ref "$helper9")⟩,
  ⟨"$helper30", .jubjubPoint,
    .jubjubFromCoordinates (.ref "$helper10") (.ref "$helper11")⟩,
  ⟨"$helper31", .native,
    .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩,
  ⟨"$helper32", .uint (2 ^ 248 - 1),
    .usub (.ref "$helper22")
      (.cast (.uint (2 ^ 248 - 1)) (.ref "$helper2" : Expr (.uint uint128Max)))⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem key_prefix_shape : firstSteps.take 26 = inputPrefix ++ keyPrefix := by
  unfold firstSteps firstOutput OpenZeppelinPort.transferValue inputPrefix keyPrefix
  with_unfolding_all rfl

private def balanceDomain : List Nat :=
  [100,101,98,105,116,95,98,97,108,97,110,99,101] ++ List.replicate 19 0

private def creditDomain : List Nat :=
  [99,114,101,100,105,116,95,98,97,108,97,110,99,101] ++ List.replicate 18 0

private def balancePrefix : List Step := [
  ⟨"$helper33", .jubjubPoint,
    .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper31"))⟩,
  ⟨"$helper34", .bytes 32,
    .persistentHashVector32 [.ref "$helper18", .bytes32Literal balanceDomain]⟩,
  ⟨"$helper35", .jubjubScalar,
    .jubjubScalarFromNative (.bytesField (.ref "$helper34" : Expr (.bytes 32)) 1)⟩,
  ⟨"$helper36", .jubjubPoint,
    .jubjubAdd (.ref "$helper27")
      (.jubjubNeg (.jubjubMulGenerator (.ref "$helper35")))⟩,
  ⟨"$helper37", .jubjubPoint,
    .jubjubAdd (.ref "$helper28")
      (.jubjubNeg (.jubjubAdd (.ref "$helper33")
        (.jubjubMul (.ref "$helper26") (.ref "$helper35"))))⟩,
  ⟨"$helper38", .jubjubPoint,
    .jubjubAdd (.ref "$helper37")
      (.jubjubNeg (.jubjubMul (.ref "$helper36") (.ref "$helper25")))⟩,
  ⟨"$helper39", .jubjubPoint,
    .jubjubMulGenerator (.jubjubScalarFromNative
      (.cast .native (.ref "$helper32" : Expr (.uint (2 ^ 248 - 1)))))⟩,
  ⟨"$helper40", .bytes 32,
    .persistentHashNative (.cast .native (.ref "$helper12" : Expr (.uint (2 ^ 64 - 1))))⟩,
  ⟨"$helper41", .jubjubScalar,
    .jubjubScalarFromNative (.bytesField (.persistentHashVector32
      [.ref "$helper18", .bytes32Literal creditDomain,
        .ref "$helper1", .ref "$helper40"]) 1)⟩,
  ⟨"$helper42", .jubjubPoint,
    .jubjubAdd (.ref "$helper29") (.jubjubMulGenerator (.ref "$helper41"))⟩,
  ⟨"$helper43", .jubjubPoint,
    .jubjubAdd (.jubjubAdd (.ref "$helper30") (.ref "$helper33"))
      (.jubjubMul (.ref "$helper3") (.ref "$helper41"))⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem balance_prefix_shape : firstSteps.take 37 =
    inputPrefix ++ keyPrefix ++ balancePrefix := by
  unfold firstSteps firstOutput OpenZeppelinPort.transferValue
    inputPrefix keyPrefix balancePrefix balanceDomain creditDomain
  with_unfolding_all rfl

private def projectionSteps : List Step := [
  ⟨"$helper50", .native, reveal 178 32 (.jubjubCoordinate (.ref "$helper26") 0)⟩,
  ⟨"$helper51", .native, reveal 179 32 (.jubjubCoordinate (.ref "$helper26") 1)⟩,
  ⟨"$helper52", .native, reveal 180 35 (.jubjubCoordinate (.ref "$helper36") 0)⟩,
  ⟨"$helper53", .native, reveal 181 35 (.jubjubCoordinate (.ref "$helper36") 1)⟩,
  ⟨"$helper54", .native, reveal 182 35 (.jubjubCoordinate (.ref "$helper37") 0)⟩,
  ⟨"$helper55", .native, reveal 183 35 (.jubjubCoordinate (.ref "$helper37") 1)⟩,
  ⟨"$helper56", .native, reveal 184 39 (.jubjubCoordinate (.ref "$helper42") 0)⟩,
  ⟨"$helper57", .native, reveal 185 39 (.jubjubCoordinate (.ref "$helper42") 1)⟩,
  ⟨"$helper58", .native, reveal 186 39 (.jubjubCoordinate (.ref "$helper43") 0)⟩,
  ⟨"$helper59", .native, reveal 187 39 (.jubjubCoordinate (.ref "$helper43") 1)⟩,
  ⟨"$helper60", .native, reveal 188 28 (.jubjubCoordinate (.ref "$helper45") 0)⟩,
  ⟨"$helper61", .native, reveal 189 28 (.jubjubCoordinate (.ref "$helper45") 1)⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem projection_shape : firstSteps.drop 42 = projectionSteps := by
  unfold firstSteps firstOutput OpenZeppelinPort.transferValue projectionSteps reveal
  with_unfolding_all rfl

private def transferSingle (name : String) (e : Expr .native) : Output :=
  ⟨name, .native, e, ⟨"examples/openzeppelin/ConfidentialToken.lean", 110, 1⟩⟩

private def coordinateOutputShape : List Output := [
  transferSingle "result.ownerKeyX" (wrapTrace firstSteps (.ref "$helper50")),
  transferSingle "result.ownerKeyY" (wrapTrace firstSteps (.ref "$helper51")),
  transferSingle "result.nextOwnerC1X" (wrapTrace firstSteps (.ref "$helper52")),
  transferSingle "result.nextOwnerC1Y" (wrapTrace firstSteps (.ref "$helper53")),
  transferSingle "result.nextOwnerC2X" (wrapTrace firstSteps (.ref "$helper54")),
  transferSingle "result.nextOwnerC2Y" (wrapTrace firstSteps (.ref "$helper55")),
  transferSingle "result.nextRecipientC1X" (wrapTrace firstSteps (.ref "$helper56")),
  transferSingle "result.nextRecipientC1Y" (wrapTrace firstSteps (.ref "$helper57")),
  transferSingle "result.nextRecipientC2X" (wrapTrace firstSteps (.ref "$helper58")),
  transferSingle "result.nextRecipientC2Y" (wrapTrace firstSteps (.ref "$helper59"))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem coordinate_output_shape : transferEntry.circuit.outputs =
    coordinateOutputShape ++ transferEntry.circuit.outputs.drop 10 := by
  rw [entry_circuit]
  unfold coordinateOutputShape transferSingle firstSteps firstOutput
    OpenZeppelinPort.transferValue
  with_unfolding_all rfl

private def memoSteps : List Step := (firstSteps.drop 37).take 5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem memo_no_shadow :
    ∀ step ∈ memoSteps,
      step.name ≠ "$helper36" ∧ step.name ≠ "$helper37" ∧
      step.name ≠ "$helper42" ∧ step.name ≠ "$helper43" := by
  unfold memoSteps firstSteps firstOutput OpenZeppelinPort.transferValue
  decide +kernel

private theorem first_split :
    firstSteps = (inputPrefix ++ keyPrefix ++ balancePrefix) ++
      (memoSteps ++ projectionSteps) := by
  calc
    firstSteps = firstSteps.take 37 ++ firstSteps.drop 37 :=
      (List.take_append_drop 37 firstSteps).symm
    _ = (inputPrefix ++ keyPrefix ++ balancePrefix) ++
        (memoSteps ++ projectionSteps) := by
      rw [balance_prefix_shape]
      congr 1

theorem source_output_projection_run (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv balanceEnv memoEnv projectionEnv,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv ∧
      extend ctx balancePrefix keyEnv = .ok balanceEnv ∧
      extend ctx memoSteps balanceEnv = .ok memoEnv ∧
      extend ctx projectionSteps memoEnv = .ok projectionEnv := by
  obtain ⟨projectionEnv, trace⟩ := first_trace ctx env outputs run
  rw [first_split] at trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix ++ balancePrefix) (memoSteps ++ projectionSteps) env] at trace
  obtain ⟨balanceEnv, prefixRun, suffixRun⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    memoSteps projectionSteps balanceEnv] at suffixRun
  obtain ⟨memoEnv, memoRun, projectionRun⟩ := bind_ok suffixRun
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix) balancePrefix env] at prefixRun
  obtain ⟨keyEnv, prefixRun, balanceRun⟩ := bind_ok prefixRun
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    inputPrefix keyPrefix env] at prefixRun
  obtain ⟨inputEnv, inputRun, keyRun⟩ := bind_ok prefixRun
  exact ⟨inputEnv, keyEnv, balanceEnv, memoEnv, projectionEnv,
    inputRun, keyRun, balanceRun, memoRun, projectionRun⟩

theorem projection_values (ctx : EvalContext) (memoEnv projectionEnv : EvalEnv)
    (nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat)
    (owner1Stored : memoEnv.lookup "$helper36" =
      some (.jubjubPoint nextOwner1.1 nextOwner1.2))
    (owner2Stored : memoEnv.lookup "$helper37" =
      some (.jubjubPoint nextOwner2.1 nextOwner2.2))
    (recipient1Stored : memoEnv.lookup "$helper42" =
      some (.jubjubPoint nextRecipient1.1 nextRecipient1.2))
    (recipient2Stored : memoEnv.lookup "$helper43" =
      some (.jubjubPoint nextRecipient2.1 nextRecipient2.2))
    (run : extend ctx projectionSteps memoEnv = .ok projectionEnv) :
    projectionEnv.lookup "$helper52" = some (.native nextOwner1.1) ∧
    projectionEnv.lookup "$helper53" = some (.native nextOwner1.2) ∧
    projectionEnv.lookup "$helper54" = some (.native nextOwner2.1) ∧
    projectionEnv.lookup "$helper55" = some (.native nextOwner2.2) ∧
    projectionEnv.lookup "$helper56" = some (.native nextRecipient1.1) ∧
    projectionEnv.lookup "$helper57" = some (.native nextRecipient1.2) ∧
    projectionEnv.lookup "$helper58" = some (.native nextRecipient2.1) ∧
    projectionEnv.lookup "$helper59" = some (.native nextRecipient2.2) := by
  simp only [projectionSteps] at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨x52, x52Run, run⟩ := extendCons run
  obtain ⟨x53, x53Run, run⟩ := extendCons run
  obtain ⟨x54, x54Run, run⟩ := extendCons run
  obtain ⟨x55, x55Run, run⟩ := extendCons run
  obtain ⟨x56, x56Run, run⟩ := extendCons run
  obtain ⟨x57, x57Run, run⟩ := extendCons run
  obtain ⟨x58, x58Run, run⟩ := extendCons run
  obtain ⟨x59, x59Run, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  have x52Eq := coord_ok x52Run
    (by simpa [List.lookup_cons] using owner1Stored)
  have x53Eq := coord_ok x53Run
    (by simpa [List.lookup_cons] using owner1Stored)
  have x54Eq := coord_ok x54Run
    (by simpa [List.lookup_cons] using owner2Stored)
  have x55Eq := coord_ok x55Run
    (by simpa [List.lookup_cons] using owner2Stored)
  have x56Eq := coord_ok x56Run
    (by simpa [List.lookup_cons] using recipient1Stored)
  have x57Eq := coord_ok x57Run
    (by simpa [List.lookup_cons] using recipient1Stored)
  have x58Eq := coord_ok x58Run
    (by simpa [List.lookup_cons] using recipient2Stored)
  have x59Eq := coord_ok x59Run
    (by simpa [List.lookup_cons] using recipient2Stored)
  simp at x52Eq x53Eq x54Eq x55Eq x56Eq x57Eq x58Eq x59Eq
  subst x52
  subst x53
  subst x54
  subst x55
  subst x56
  subst x57
  subst x58
  subst x59
  rw [extend] at run
  cases run
  simp [List.lookup_cons, Value.pack]

private theorem observed_output_ref {ctx : EvalContext} {env projectionEnv : EvalEnv}
    {name : String} {x y : Nat}
    (full : extend ctx firstSteps env = .ok projectionEnv)
    (evaluated : (wrapTrace firstSteps (.ref name : Expr .native)).eval ctx env = .ok x)
    (stored : projectionEnv.lookup name = some (.native y)) : x = y := by
  rw [eval_wrap, full] at evaluated
  exact refNative evaluated stored

theorem projection_run_full (ctx : EvalContext) (env inputEnv keyEnv balanceEnv
    memoEnv projectionEnv : EvalEnv)
    (inputRun : extend ctx inputPrefix env = .ok inputEnv)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv)
    (balanceRun : extend ctx balancePrefix keyEnv = .ok balanceEnv)
    (memoRun : extend ctx memoSteps balanceEnv = .ok memoEnv)
    (projectionRun : extend ctx projectionSteps memoEnv = .ok projectionEnv) :
    extend ctx firstSteps env = .ok projectionEnv := by
  rw [first_split]
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix ++ balancePrefix) (memoSteps ++ projectionSteps) env]
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix) balancePrefix env]
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    inputPrefix keyPrefix env]
  rw [inputRun]
  simp only [Bind.bind, Except.bind]
  rw [keyRun]
  dsimp only
  rw [balanceRun]
  dsimp only
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    memoSteps projectionSteps balanceEnv]
  simp only [memoRun, projectionRun, Bind.bind, Except.bind]

private theorem extend_preserves_lookup (ctx : EvalContext) (steps : List Step)
    (env final : EvalEnv) (name : String)
    (fresh : ∀ step ∈ steps, step.name ≠ name)
    (run : extend ctx steps env = .ok final) :
    final.lookup name = env.lookup name := by
  induction steps generalizing env with
  | nil =>
    simp only [extend] at run
    cases run
    rfl
  | cons step rest ih =>
    obtain ⟨value, _, tail⟩ := extendCons run
    have headFresh : step.name ≠ name := fresh step (by simp)
    have tailFresh : ∀ s ∈ rest, s.name ≠ name := by
      intro s inRest
      exact fresh s (by simp [inRest])
    have preserved := ih ((step.name, Value.pack step.ty value) :: env)
      tailFresh tail
    have notPresent : (name == step.name) = Bool.false := by
      simp [Ne.symm headFresh]
    simpa [List.lookup_cons, notPresent] using preserved

theorem balance_result_lookups (ctx : EvalContext) (keyEnv balanceEnv : EvalEnv)
    (run : extend ctx balancePrefix keyEnv = .ok balanceEnv) :
    ∃ (nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat),
      balanceEnv.lookup "$helper36" =
        some (.jubjubPoint nextOwner1.1 nextOwner1.2) ∧
      balanceEnv.lookup "$helper37" =
        some (.jubjubPoint nextOwner2.1 nextOwner2.2) ∧
      balanceEnv.lookup "$helper42" =
        some (.jubjubPoint nextRecipient1.1 nextRecipient1.2) ∧
      balanceEnv.lookup "$helper43" =
        some (.jubjubPoint nextRecipient2.1 nextRecipient2.2) := by
  simp only [balancePrefix] at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨nextOwner1, _, run⟩ := extendCons run
  obtain ⟨nextOwner2, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨nextRecipient1, _, run⟩ := extendCons run
  obtain ⟨nextRecipient2, _, run⟩ := extendCons run
  rw [extend] at run
  cases run
  exact ⟨nextOwner1, nextOwner2, nextRecipient1, nextRecipient2,
    by simp [List.lookup_cons, Value.pack],
    by simp [List.lookup_cons, Value.pack],
    by simp [List.lookup_cons, Value.pack],
    by simp [Value.pack]⟩

structure CoordinateOutputs (outputs : EvalEnv)
    (nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat) : Prop where
  owner1X : outputs.lookup "result.nextOwnerC1X" = some (.native nextOwner1.1)
  owner1Y : outputs.lookup "result.nextOwnerC1Y" = some (.native nextOwner1.2)
  owner2X : outputs.lookup "result.nextOwnerC2X" = some (.native nextOwner2.1)
  owner2Y : outputs.lookup "result.nextOwnerC2Y" = some (.native nextOwner2.2)
  recipient1X : outputs.lookup "result.nextRecipientC1X" = some (.native nextRecipient1.1)
  recipient1Y : outputs.lookup "result.nextRecipientC1Y" = some (.native nextRecipient1.2)
  recipient2X : outputs.lookup "result.nextRecipientC2X" = some (.native nextRecipient2.1)
  recipient2Y : outputs.lookup "result.nextRecipientC2Y" = some (.native nextRecipient2.2)

theorem circuit_coordinate_outputs (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv balanceEnv nextOwner1 nextOwner2 nextRecipient1 nextRecipient2,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv ∧
      extend ctx balancePrefix keyEnv = .ok balanceEnv ∧
      balanceEnv.lookup "$helper36" =
        some (.jubjubPoint nextOwner1.1 nextOwner1.2) ∧
      balanceEnv.lookup "$helper37" =
        some (.jubjubPoint nextOwner2.1 nextOwner2.2) ∧
      balanceEnv.lookup "$helper42" =
        some (.jubjubPoint nextRecipient1.1 nextRecipient1.2) ∧
      balanceEnv.lookup "$helper43" =
        some (.jubjubPoint nextRecipient2.1 nextRecipient2.2) ∧
      CoordinateOutputs outputs nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 := by
  obtain ⟨inputEnv, keyEnv, balanceEnv, memoEnv, projectionEnv, inputRun,
      keyRun, balanceRun, memoRun, projectionRun⟩ :=
    source_output_projection_run ctx env outputs run
  obtain ⟨nextOwner1, nextOwner2, nextRecipient1, nextRecipient2,
      owner1Stored, owner2Stored, recipient1Stored, recipient2Stored⟩ :=
    balance_result_lookups ctx keyEnv balanceEnv balanceRun
  have memoOwner1 := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper36" (fun step inSteps => (memo_no_shadow step inSteps).1) memoRun
  have memoOwner2 := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper37" (fun step inSteps => (memo_no_shadow step inSteps).2.1) memoRun
  have memoRecipient1 := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper42" (fun step inSteps => (memo_no_shadow step inSteps).2.2.1) memoRun
  have memoRecipient2 := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper43" (fun step inSteps => (memo_no_shadow step inSteps).2.2.2) memoRun
  have coords := projection_values ctx memoEnv projectionEnv
    nextOwner1 nextOwner2 nextRecipient1 nextRecipient2
    (memoOwner1.trans owner1Stored) (memoOwner2.trans owner2Stored)
    (memoRecipient1.trans recipient1Stored) (memoRecipient2.trans recipient2Stored)
    projectionRun
  have full := projection_run_full ctx env inputEnv keyEnv balanceEnv memoEnv
    projectionEnv inputRun keyRun balanceRun memoRun projectionRun
  have evaluated := outputs_ok run
  rw [coordinate_output_shape, coordinateOutputShape] at evaluated
  obtain ⟨_, _, _, tail0, rfl⟩ := head_ok evaluated
  obtain ⟨_, _, _, tail1, rfl⟩ := head_ok tail0
  obtain ⟨x52, _, x52Run, tail2, rfl⟩ := head_ok tail1
  obtain ⟨x53, _, x53Run, tail3, rfl⟩ := head_ok tail2
  obtain ⟨x54, _, x54Run, tail4, rfl⟩ := head_ok tail3
  obtain ⟨x55, _, x55Run, tail5, rfl⟩ := head_ok tail4
  obtain ⟨x56, _, x56Run, tail6, rfl⟩ := head_ok tail5
  obtain ⟨x57, _, x57Run, tail7, rfl⟩ := head_ok tail6
  obtain ⟨x58, _, x58Run, tail8, rfl⟩ := head_ok tail7
  obtain ⟨x59, _, x59Run, _, rfl⟩ := head_ok tail8
  have x52Eq := observed_output_ref full x52Run coords.1
  have x53Eq := observed_output_ref full x53Run coords.2.1
  have x54Eq := observed_output_ref full x54Run coords.2.2.1
  have x55Eq := observed_output_ref full x55Run coords.2.2.2.1
  have x56Eq := observed_output_ref full x56Run coords.2.2.2.2.1
  have x57Eq := observed_output_ref full x57Run coords.2.2.2.2.2.1
  have x58Eq := observed_output_ref full x58Run coords.2.2.2.2.2.2.1
  have x59Eq := observed_output_ref full x59Run coords.2.2.2.2.2.2.2
  subst x52
  subst x53
  subst x54
  subst x55
  subst x56
  subst x57
  subst x58
  subst x59
  refine ⟨inputEnv, keyEnv, balanceEnv, nextOwner1, nextOwner2,
    nextRecipient1, nextRecipient2, inputRun, keyRun, balanceRun,
    owner1Stored, owner2Stored, recipient1Stored, recipient2Stored, ?_⟩
  exact ⟨by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack]⟩

private theorem eval_outputs_names (ctx : EvalContext) (env : EvalEnv)
    (items : List Output) (values : EvalEnv)
    (run : evalOutputs ctx env items = .ok values) :
    values.map Prod.fst = items.map Output.name := by
  induction items generalizing values with
  | nil =>
    change (.ok [] : Except String EvalEnv) = .ok values at run
    cases run
    rfl
  | cons item rest ih =>
    obtain ⟨_, tail, _, tailRun, rfl⟩ := head_ok run
    simp [ih tail tailRun]

theorem circuit_output_names (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    outputs.map Prod.fst =
      ["result.ownerKeyX", "result.ownerKeyY",
       "result.nextOwnerC1X", "result.nextOwnerC1Y",
       "result.nextOwnerC2X", "result.nextOwnerC2Y",
       "result.nextRecipientC1X", "result.nextRecipientC1Y",
       "result.nextRecipientC2X", "result.nextRecipientC2Y",
       "result.memoX", "result.memoY", "result.memoAmount"] := by
  have names := eval_outputs_names ctx env transferEntry.circuit.outputs outputs
    (outputs_ok run)
  have sourceNames : transferEntry.circuit.outputs.map Output.name =
      ["result.ownerKeyX", "result.ownerKeyY",
       "result.nextOwnerC1X", "result.nextOwnerC1Y",
       "result.nextOwnerC2X", "result.nextOwnerC2Y",
       "result.nextRecipientC1X", "result.nextRecipientC1Y",
       "result.nextRecipientC2X", "result.nextRecipientC2Y",
       "result.memoX", "result.memoY", "result.memoAmount"] := by
    rw [entry_circuit]
    unfold OpenZeppelinPort.transferValue
    with_unfolding_all rfl
  exact names.trans sourceNames

theorem circuit_output_fresh (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) (name : String)
    (fresh : name ∉
      ["result.ownerKeyX", "result.ownerKeyY",
       "result.nextOwnerC1X", "result.nextOwnerC1Y",
       "result.nextOwnerC2X", "result.nextOwnerC2Y",
       "result.nextRecipientC1X", "result.nextRecipientC1Y",
       "result.nextRecipientC2X", "result.nextRecipientC2Y",
       "result.memoX", "result.memoY", "result.memoAmount"]) :
    (outputs ++ env).lookup name = env.lookup name := by
  rw [← circuit_output_names ctx env outputs run] at fresh
  have missing : outputs.lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair present
    exact bne_iff_ne.mpr (fun equal =>
      fresh (List.mem_map.mpr ⟨pair, present, equal.symm⟩))
  rw [List.lookup_append, missing]
  rfl

private theorem same_point_lookup {env : EvalEnv} {name : String}
    {p q : Nat × Nat}
    (left : env.lookup name = some (.jubjubPoint p.1 p.2))
    (right : env.lookup name = some (.jubjubPoint q.1 q.2)) : p = q := by
  cases p with
  | mk px py =>
    cases q with
    | mk qx qy =>
      have equal := Option.some.inj (left.symm.trans right)
      cases equal
      rfl


/-- The first sixteen evaluated source lets copy the public call data and
    private witness input into the source environment. -/
theorem input_prefix_run (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ extended, extend ctx inputPrefix env = .ok extended := by
  obtain ⟨extended, trace⟩ := first_trace ctx env outputs run
  rw [← List.take_append_drop 16 firstSteps, input_prefix_shape,
    ConfidentialTokenMintBalanceConstruction.extend_append] at trace
  obtain ⟨prefixEnv, prefixRun, _⟩ := bind_ok trace
  exact ⟨prefixEnv, prefixRun⟩

/-- Success runs the typed UInt248 subtraction after loading the private
    plaintext witness, the sender key and both old ciphertexts. -/
theorem key_prefix_run (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv := by
  obtain ⟨extended, trace⟩ := first_trace ctx env outputs run
  rw [← List.take_append_drop 26 firstSteps, key_prefix_shape] at trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix) (firstSteps.drop 26) env] at trace
  obtain ⟨keyEnv, headRun, _⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    inputPrefix keyPrefix env] at headRun
  obtain ⟨inputEnv, inputRun, keyRun⟩ := bind_ok headRun
  exact ⟨inputEnv, keyEnv, inputRun, keyRun⟩

theorem balance_prefix_run (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv balanceEnv,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv ∧
      extend ctx balancePrefix keyEnv = .ok balanceEnv := by
  obtain ⟨extended, trace⟩ := first_trace ctx env outputs run
  rw [← List.take_append_drop 37 firstSteps, balance_prefix_shape] at trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix ++ balancePrefix) (firstSteps.drop 37) env] at trace
  obtain ⟨balanceEnv, headRun, _⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix) balancePrefix env] at headRun
  obtain ⟨keyEnv, headRun, balanceRun⟩ := bind_ok headRun
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    inputPrefix keyPrefix env] at headRun
  obtain ⟨inputEnv, inputRun, keyRun⟩ := bind_ok headRun
  exact ⟨inputEnv, keyEnv, balanceEnv, inputRun, keyRun, balanceRun⟩

private theorem ref_wide_ok {ctx : EvalContext} {env : EvalEnv} {n : String} {x : Nat}
    (run : (Expr.ref n : Expr (.uint (2 ^ 248 - 1))).eval ctx env = .ok x) :
    env.lookup n = some (.uint (2 ^ 248 - 1) x) := by
  rw [Expr.eval.eq_65] at run
  split at run <;> try contradiction
  next raw lookup =>
    split at run <;> try contradiction
    next value obtained =>
      dsimp only at run
      split at run <;> try contradiction
      cases run
      rw [lookup]
      cases raw <;> simp [Value.as] at obtained ⊢ <;> simp_all

private theorem wide_bound {ctx : EvalContext} {env : EvalEnv} {n : String} {x : Nat}
    (run : (Expr.ref n : Expr (.uint (2 ^ 248 - 1))).eval ctx env = .ok x) :
    x < 2 ^ 248 := by
  have found := ref_wide_ok run
  rw [Expr.eval.eq_65, found] at run
  simp only [Value.as, beq_self_eq_true, ↓reduceIte, canonical_eq] at run
  by_cases bound : x ≤ 2 ^ 248 - 1
  · omega
  · simp [bound, Bind.bind, Except.bind] at run

private theorem uint128_bound {ctx : EvalContext} {env : EvalEnv} {n : String}
    {x : Nat} (run : (Expr.ref n : Expr (.uint uint128Max)).eval ctx env = .ok x) :
    x ≤ uint128Max := by
  have found := ref_ok run
  simp only [Value.pack] at found
  rw [Expr.eval.eq_65, found] at run
  simp only [Value.as, beq_self_eq_true, ↓reduceIte, canonical_eq] at run
  by_cases bound : x ≤ uint128Max
  · exact bound
  · simp [bound, Bind.bind, Except.bind] at run

theorem input_value_bound (ctx : EvalContext) (env inputEnv : EvalEnv)
    (run : extend ctx inputPrefix env = .ok inputEnv) :
    ∃ value, env.lookup "value" = some (.uint uint128Max value) ∧
      value ≤ uint128Max := by
  simp only [inputPrefix] at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨value, valueRun, _⟩ := extendCons run
  exact ⟨value, ref_ok valueRun, uint128_bound valueRun⟩



/-- The generated input prefix copies the typed amount and the UInt248
    witness into its let environment. Successful evaluation bounds the witness. -/
theorem input_values (ctx : EvalContext) (env inputEnv : EvalEnv)
    (run : extend ctx inputPrefix env = .ok inputEnv) :
    ∃ value plaintext,
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper21" = some (.uint (2 ^ 248 - 1) plaintext) ∧
      inputEnv.lookup "$helper2" = some (.uint uint128Max value) ∧
      inputEnv.lookup "$helper22" = some (.uint (2 ^ 248 - 1) plaintext) ∧
      plaintext < 2 ^ 248 ∧ value ≤ uint128Max := by
  simp only [inputPrefix] at run
  obtain ⟨recipient, _, run⟩ := extendCons run
  obtain ⟨value, valueRun, run⟩ := extendCons run
  obtain ⟨recipientPk, _, run⟩ := extendCons run
  obtain ⟨balanceC1X, _, run⟩ := extendCons run
  obtain ⟨balanceC1Y, _, run⟩ := extendCons run
  obtain ⟨balanceC2X, _, run⟩ := extendCons run
  obtain ⟨balanceC2Y, _, run⟩ := extendCons run
  obtain ⟨pendingC1X, _, run⟩ := extendCons run
  obtain ⟨pendingC1Y, _, run⟩ := extendCons run
  obtain ⟨pendingC2X, _, run⟩ := extendCons run
  obtain ⟨pendingC2Y, _, run⟩ := extendCons run
  obtain ⟨epoch, _, run⟩ := extendCons run
  obtain ⟨accountSecret, _, run⟩ := extendCons run
  obtain ⟨encryptionSecret, _, run⟩ := extendCons run
  obtain ⟨seed, _, run⟩ := extendCons run
  obtain ⟨plaintext, plaintextRun, run⟩ := extendCons run
  rw [extend] at run
  cases run
  have amountInput := ref_ok valueRun
  rw [Expr.eval.eq_73] at plaintextRun
  obtain ⟨owner1, _, plaintextRun⟩ := bind_ok plaintextRun
  rw [Expr.eval.eq_73] at plaintextRun
  obtain ⟨owner2, _, plaintextRun⟩ := bind_ok plaintextRun
  have plaintextInput := ref_wide_ok plaintextRun
  have plaintextBound := wide_bound plaintextRun
  refine ⟨value, plaintext, amountInput, ?_, ?_, ?_, plaintextBound,
    uint128_bound valueRun⟩
  · simpa [List.lookup_cons] using plaintextInput
  · rfl
  · rfl

structure InputPoints (env inputEnv : EvalEnv)
    (pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat) : Prop where
  recipientKey : env.lookup "recipientPk" = some (.jubjubPoint pk.1 pk.2)
  owner1X : env.lookup "balanceC1X" = some (.native oldOwner1.1)
  owner1Y : env.lookup "balanceC1Y" = some (.native oldOwner1.2)
  owner2X : env.lookup "balanceC2X" = some (.native oldOwner2.1)
  owner2Y : env.lookup "balanceC2Y" = some (.native oldOwner2.2)
  recipient1X : env.lookup "pendingC1X" = some (.native oldRecipient1.1)
  recipient1Y : env.lookup "pendingC1Y" = some (.native oldRecipient1.2)
  recipient2X : env.lookup "pendingC2X" = some (.native oldRecipient2.1)
  recipient2Y : env.lookup "pendingC2Y" = some (.native oldRecipient2.2)
  copiedKey : inputEnv.lookup "$helper3" = some (.jubjubPoint pk.1 pk.2)
  copiedOwner1X : inputEnv.lookup "$helper4" = some (.native oldOwner1.1)
  copiedOwner1Y : inputEnv.lookup "$helper5" = some (.native oldOwner1.2)
  copiedOwner2X : inputEnv.lookup "$helper6" = some (.native oldOwner2.1)
  copiedOwner2Y : inputEnv.lookup "$helper7" = some (.native oldOwner2.2)
  copiedRecipient1X : inputEnv.lookup "$helper8" = some (.native oldRecipient1.1)
  copiedRecipient1Y : inputEnv.lookup "$helper9" = some (.native oldRecipient1.2)
  copiedRecipient2X : inputEnv.lookup "$helper10" = some (.native oldRecipient2.1)
  copiedRecipient2Y : inputEnv.lookup "$helper11" = some (.native oldRecipient2.2)

theorem input_points (ctx : EvalContext) (env inputEnv : EvalEnv)
    (run : extend ctx inputPrefix env = .ok inputEnv) :
    ∃ pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2,
      InputPoints env inputEnv pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 := by
  simp only [inputPrefix] at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨pk, pkRun, run⟩ := extendCons run
  obtain ⟨ax, axRun, run⟩ := extendCons run
  obtain ⟨ay, ayRun, run⟩ := extendCons run
  obtain ⟨bx, bxRun, run⟩ := extendCons run
  obtain ⟨byCoord, byRun, run⟩ := extendCons run
  obtain ⟨cx, cxRun, run⟩ := extendCons run
  obtain ⟨cy, cyRun, run⟩ := extendCons run
  obtain ⟨dx, dxRun, run⟩ := extendCons run
  obtain ⟨dy, dyRun, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  rw [extend] at run
  cases run
  refine ⟨pk, (ax, ay), (bx, byCoord), (cx, cy), (dx, dy), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.lookup_cons, Value.pack] using (ref_ok pkRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok axRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok ayRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok bxRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok byRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok cxRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok cyRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok dxRun)
  · simpa [List.lookup_cons, Value.pack] using (ref_ok dyRun)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

structure KeyFacts (ctx : EvalContext) (keyEnv : EvalEnv)
    (value senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat) : Prop where
  secretBound : senderSecret < Jubjub.scalarOrder
  keyRun : ctx.jubjub.mulGenerator senderSecret = .ok senderKey
  ownerRead1 : ctx.jubjub.fromCoordinates oldOwner1.1 oldOwner1.2 = .ok owner1
  ownerRead2 : ctx.jubjub.fromCoordinates oldOwner2.1 oldOwner2.2 = .ok owner2
  recipientRead1 : ctx.jubjub.fromCoordinates oldRecipient1.1 oldRecipient1.2 = .ok recipient1
  recipientRead2 : ctx.jubjub.fromCoordinates oldRecipient2.1 oldRecipient2.2 = .ok recipient2
  secretStored : keyEnv.lookup "$helper25" = some (.jubjubScalar senderSecret)
  keyStored : keyEnv.lookup "$helper26" = some (.jubjubPoint senderKey.1 senderKey.2)
  recipientKeyStored : keyEnv.lookup "$helper3" = some (.jubjubPoint pk.1 pk.2)
  owner1Stored : keyEnv.lookup "$helper27" = some (.jubjubPoint owner1.1 owner1.2)
  owner2Stored : keyEnv.lookup "$helper28" = some (.jubjubPoint owner2.1 owner2.2)
  recipient1Stored : keyEnv.lookup "$helper29" = some (.jubjubPoint recipient1.1 recipient1.2)
  recipient2Stored : keyEnv.lookup "$helper30" = some (.jubjubPoint recipient2.1 recipient2.2)
  valueStored : keyEnv.lookup "$helper31" = some (.native value)

theorem key_facts (ctx : EvalContext) (inputEnv keyEnv : EvalEnv)
    (value : Nat) (pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    {env : EvalEnv}
    (points : InputPoints env inputEnv pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (valueInput : inputEnv.lookup "$helper2" = some (.uint uint128Max value))
    (run : extend ctx keyPrefix inputEnv = .ok keyEnv) :
    ∃ senderSecret senderKey owner1 owner2 recipient1 recipient2,
      KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2 recipient1 recipient2
        oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 := by
  simp only [keyPrefix] at run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨senderSecret, secretRun, run⟩ := extendCons run
  obtain ⟨senderKey, keyRun, run⟩ := extendCons run
  obtain ⟨owner1, owner1Run, run⟩ := extendCons run
  obtain ⟨owner2, owner2Run, run⟩ := extendCons run
  obtain ⟨recipient1, recipient1Run, run⟩ := extendCons run
  obtain ⟨recipient2, recipient2Run, run⟩ := extendCons run
  obtain ⟨valueField, valueRun, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  rw [extend] at run
  cases run
  obtain ⟨rawSecret, _, secretEq⟩ := scalar_ok secretRun
  have secretBound : senderSecret < Jubjub.scalarOrder :=
    secretEq.symm ▸ Nat.mod_lt rawSecret (by decide)
  obtain ⟨secret, secretRef, keyOracle⟩ := mulGen_ok keyRun
  have secretRefEq := refScalar (y := senderSecret) secretRef rfl
  subst secret
  have valueEq := valueCast (y := value) valueRun (by
    simpa [List.lookup_cons] using valueInput)
  subst valueField
  have ownerRead1 := from_ok owner1Run
    (by simpa [List.lookup_cons] using points.copiedOwner1X)
    (by simpa [List.lookup_cons] using points.copiedOwner1Y)
  have ownerRead2 := from_ok owner2Run
    (by simpa [List.lookup_cons] using points.copiedOwner2X)
    (by simpa [List.lookup_cons] using points.copiedOwner2Y)
  have recipientRead1 := from_ok recipient1Run
    (by simpa [List.lookup_cons] using points.copiedRecipient1X)
    (by simpa [List.lookup_cons] using points.copiedRecipient1Y)
  have recipientRead2 := from_ok recipient2Run
    (by simpa [List.lookup_cons] using points.copiedRecipient2X)
    (by simpa [List.lookup_cons] using points.copiedRecipient2Y)
  refine ⟨senderSecret, senderKey, owner1, owner2, recipient1, recipient2, ?_⟩
  refine ⟨secretBound, keyOracle, ownerRead1, ownerRead2, recipientRead1,
    recipientRead2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rfl | simpa [List.lookup_cons] using points.copiedKey

private theorem projection_owner_key_values (ctx : EvalContext)
    (memoEnv projectionEnv : EvalEnv) (senderKey : Nat × Nat)
    (stored : memoEnv.lookup "$helper26" =
      some (.jubjubPoint senderKey.1 senderKey.2))
    (run : extend ctx projectionSteps memoEnv = .ok projectionEnv) :
    projectionEnv.lookup "$helper50" = some (.native senderKey.1) ∧
    projectionEnv.lookup "$helper51" = some (.native senderKey.2) := by
  simp only [projectionSteps] at run
  obtain ⟨x, xRun, run⟩ := extendCons run
  obtain ⟨y, yRun, run⟩ := extendCons run
  have xEq := coord_ok xRun stored
  have yEq := coord_ok yRun (by simpa [List.lookup_cons] using stored)
  simp at xEq yEq
  subst x y
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  rw [extend] at run
  cases run
  simp [List.lookup_cons, Value.pack]

private theorem balance_key_fresh :
    balancePrefix.all (fun step => step.name != "$helper26") = _root_.Bool.true := by
  unfold balancePrefix
  decide

private theorem memo_key_fresh :
    memoSteps.all (fun step => step.name != "$helper26") = _root_.Bool.true := by
  unfold memoSteps
  decide

theorem circuit_owner_key_from_key_env (ctx : EvalContext)
    (env outputs inputEnv keyEnv : EvalEnv) (senderKey : Nat × Nat)
    (inputRun : extend ctx inputPrefix env = .ok inputEnv)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv)
    (stored : keyEnv.lookup "$helper26" =
      some (.jubjubPoint senderKey.1 senderKey.2))
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    outputs.lookup "result.ownerKeyX" = some (.native senderKey.1) ∧
    outputs.lookup "result.ownerKeyY" = some (.native senderKey.2) := by
  obtain ⟨inputFound, keyFound, balanceEnv, memoEnv, projectionEnv,
      inputFoundRun, keyFoundRun, balanceRun, memoRun, projectionRun⟩ :=
    source_output_projection_run ctx env outputs run
  have inputEq : inputFound = inputEnv :=
    Except.ok.inj (inputFoundRun.symm.trans inputRun)
  subst inputFound
  have keyEq : keyFound = keyEnv :=
    Except.ok.inj (keyFoundRun.symm.trans keyRun)
  subst keyFound
  have balanceKey := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper26" (by
      intro step belongs
      exact bne_iff_ne.mp (List.all_eq_true.mp balance_key_fresh step belongs))
    balanceRun
  have memoKey := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper26" (by
      intro step belongs
      exact bne_iff_ne.mp (List.all_eq_true.mp memo_key_fresh step belongs))
    memoRun
  have memoStored : memoEnv.lookup "$helper26" =
      some (.jubjubPoint senderKey.1 senderKey.2) := by
    rw [memoKey, balanceKey]
    exact stored
  obtain ⟨xStored, yStored⟩ :=
    projection_owner_key_values ctx memoEnv projectionEnv senderKey memoStored projectionRun
  have full := projection_run_full ctx env inputEnv keyEnv balanceEnv memoEnv
    projectionEnv inputRun keyRun balanceRun memoRun projectionRun
  have evaluated := outputs_ok run
  rw [coordinate_output_shape, coordinateOutputShape] at evaluated
  obtain ⟨x, _, xRun, tail, rfl⟩ := head_ok evaluated
  obtain ⟨y, _, yRun, _, rfl⟩ := head_ok tail
  have xEq := observed_output_ref full xRun xStored
  have yEq := observed_output_ref full yRun yStored
  subst x y
  exact ⟨by simp [transferSingle, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack]⟩

/-- The two published owner-key coordinates come from the sender's private
    secret through the actual circuit's generator multiplication. -/
theorem circuit_owner_key_outputs (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ senderSecret senderKey,
      ctx.jubjub.mulGenerator senderSecret = .ok senderKey ∧
      outputs.lookup "result.ownerKeyX" = some (.native senderKey.1) ∧
      outputs.lookup "result.ownerKeyY" = some (.native senderKey.2) := by
  obtain ⟨inputEnv, keyEnv, balanceEnv, memoEnv, projectionEnv,
      inputRun, keyRun, balanceRun, memoRun, projectionRun⟩ :=
    source_output_projection_run ctx env outputs run
  obtain ⟨value, _, _, _, valueIn, _, _, _⟩ :=
    input_values ctx env inputEnv inputRun
  obtain ⟨pk, oldOwner1, oldOwner2, oldRecipient1, oldRecipient2, points⟩ :=
    input_points ctx env inputEnv inputRun
  obtain ⟨senderSecret, senderKey, _, _, _, _, facts⟩ :=
    key_facts ctx inputEnv keyEnv value pk oldOwner1 oldOwner2
      oldRecipient1 oldRecipient2 points valueIn keyRun
  have balanceKey := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper26" (by
      intro step belongs
      exact bne_iff_ne.mp (List.all_eq_true.mp balance_key_fresh step belongs))
    balanceRun
  have memoKey := extend_preserves_lookup ctx memoSteps balanceEnv memoEnv
    "$helper26" (by
      intro step belongs
      exact bne_iff_ne.mp (List.all_eq_true.mp memo_key_fresh step belongs))
    memoRun
  have stored : memoEnv.lookup "$helper26" =
      some (.jubjubPoint senderKey.1 senderKey.2) := by
    rw [memoKey, balanceKey]
    exact facts.keyStored
  obtain ⟨xStored, yStored⟩ :=
    projection_owner_key_values ctx memoEnv projectionEnv senderKey stored projectionRun
  have full := projection_run_full ctx env inputEnv keyEnv balanceEnv memoEnv
    projectionEnv inputRun keyRun balanceRun memoRun projectionRun
  have evaluated := outputs_ok run
  rw [coordinate_output_shape, coordinateOutputShape] at evaluated
  obtain ⟨x, _, xRun, tail, rfl⟩ := head_ok evaluated
  obtain ⟨y, _, yRun, _, rfl⟩ := head_ok tail
  have xEq := observed_output_ref full xRun xStored
  have yEq := observed_output_ref full yRun yStored
  subst x y
  exact ⟨senderSecret, senderKey, facts.keyRun,
    by simp [transferSingle, Value.pack],
    by simp [transferSingle, List.lookup_cons, Value.pack]⟩

private theorem cast_uint128_wide {ctx : EvalContext} {env : EvalEnv} {n : String}
    {value result : Nat}
    (evaluated : (Expr.cast (.uint (2 ^ 248 - 1))
      (.ref n : Expr (.uint uint128Max))).eval ctx env = .ok result)
    (lookup : env.lookup n = some (.uint uint128Max value)) : result = value := by
  rw [Expr.eval.eq_72] at evaluated
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at evaluated
  obtain ⟨a, ha, evaluated⟩ := bind_ok evaluated
  have eq := (Value.uint.inj (Option.some.inj ((ref_ok ha).symm.trans lookup))).2
  change (if (2 ^ 248 - 1 ≤ ScalarPolicy.maxUint && a ≤ 2 ^ 248 - 1 &&
      a < ctx.modulus) then Except.ok a
    else Except.error "scalar conversion exceeds unsigned bound") =
      (.ok result : Except String Nat) at evaluated
  split at evaluated <;> try contradiction
  exact (Except.ok.inj evaluated).symm.trans eq

private theorem usub_inputs {ctx : EvalContext} {env : EvalEnv} {maximum : Nat}
    {left right : Expr (.uint maximum)} {result : Nat}
    (evaluated : (Expr.usub left right).eval ctx env = .ok result) :
    ∃ a b, left.eval ctx env = .ok a ∧ right.eval ctx env = .ok b ∧ b ≤ a := by
  rw [Expr.eval.eq_71] at evaluated
  obtain ⟨a, ha, evaluated⟩ := bind_ok evaluated
  obtain ⟨b, hb, evaluated⟩ := bind_ok evaluated
  by_cases underflow : a < b
  · simp [underflow, Bind.bind, Except.bind] at evaluated
  · exact ⟨a, b, ha, hb, Nat.le_of_not_gt underflow⟩

private theorem neg_ok {ctx : EvalContext} {env : EvalEnv}
    {point : Expr .jubjubPoint} {result : Nat × Nat}
    (evaluated : (Expr.jubjubNeg point).eval ctx env = .ok result) :
    ∃ input, point.eval ctx env = .ok input ∧
      ctx.jubjub.neg input = .ok result := by
  rw [Expr.eval.eq_29] at evaluated
  obtain ⟨input, inputRun, evaluated⟩ := bind_ok evaluated
  obtain ⟨canonical, oracle, evaluated⟩ := bind_ok evaluated
  have eq := checked_ok (ctx := ctx) (p := canonical) (q := result) evaluated
  exact ⟨input, inputRun, eq ▸ oracle⟩

/-- The first transfer balance operations come from evaluating the source
    circuit. In particular, the debit scalar is the checked oracle result,
    rather than a parameter chosen to fit a desired transition. -/
structure SenderDebitCalls (ctx : EvalContext) (balanceEnv : EvalEnv)
    (value : Nat) (oldOwner1 oldOwner2 senderKey nextOwner1 nextOwner2 : Nat × Nat)
    where
  amount : Nat × Nat
  debitR : Nat
  debitBound : debitR < Jubjub.scalarOrder
  amountMul : ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount
  debitMask : Nat × Nat
  debitMaskMul : ctx.jubjub.mulGenerator debitR = .ok debitMask
  debitMaskNeg : Nat × Nat
  debitMaskNegRun : ctx.jubjub.neg debitMask = .ok debitMaskNeg
  ownerNext1 : ctx.jubjub.add oldOwner1 debitMaskNeg = .ok nextOwner1
  debitShared : Nat × Nat
  debitSharedMul : ctx.jubjub.mul senderKey debitR = .ok debitShared
  debitAmount : Nat × Nat
  debitAmountAdd : ctx.jubjub.add amount debitShared = .ok debitAmount
  debitAmountNeg : Nat × Nat
  debitAmountNegRun : ctx.jubjub.neg debitAmount = .ok debitAmountNeg
  ownerNext2 : ctx.jubjub.add oldOwner2 debitAmountNeg = .ok nextOwner2
  next1Stored : balanceEnv.lookup "$helper36" =
    some (.jubjubPoint nextOwner1.1 nextOwner1.2)
  next2Stored : balanceEnv.lookup "$helper37" =
    some (.jubjubPoint nextOwner2.1 nextOwner2.2)

private theorem debit_first_ok {ctx : EvalContext} {env : EvalEnv}
    {oldOwner1 : Nat × Nat} {debitR : Nat} {nextOwner1 : Nat × Nat}
    (oldStored : env.lookup "$helper27" =
      some (.jubjubPoint oldOwner1.1 oldOwner1.2))
    (rStored : env.lookup "$helper35" = some (.jubjubScalar debitR))
    (run : (Expr.jubjubAdd (.ref "$helper27")
      (.jubjubNeg (.jubjubMulGenerator (.ref "$helper35")))).eval ctx env =
      .ok nextOwner1) :
    ∃ mask maskNeg,
      ctx.jubjub.mulGenerator debitR = .ok mask ∧
      ctx.jubjub.neg mask = .ok maskNeg ∧
      ctx.jubjub.add oldOwner1 maskNeg = .ok nextOwner1 := by
  obtain ⟨owner, neg, ownerRun, negRun, addRun⟩ := add_ok run
  have ownerEq := refPoint ownerRun oldStored
  subst owner
  obtain ⟨mask, maskRun, negOracle⟩ := neg_ok negRun
  obtain ⟨scalar, scalarRun, mulOracle⟩ := mulGen_ok maskRun
  have scalarEq := refScalar scalarRun rStored
  subst scalar
  exact ⟨mask, neg, mulOracle, negOracle, addRun⟩

private theorem debit_second_ok {ctx : EvalContext} {env : EvalEnv}
    {oldOwner2 senderKey amount : Nat × Nat} {debitR : Nat}
    {nextOwner2 : Nat × Nat}
    (oldStored : env.lookup "$helper28" =
      some (.jubjubPoint oldOwner2.1 oldOwner2.2))
    (keyStored : env.lookup "$helper26" =
      some (.jubjubPoint senderKey.1 senderKey.2))
    (amountStored : env.lookup "$helper33" =
      some (.jubjubPoint amount.1 amount.2))
    (rStored : env.lookup "$helper35" = some (.jubjubScalar debitR))
    (run : (Expr.jubjubAdd (.ref "$helper28")
      (.jubjubNeg (.jubjubAdd (.ref "$helper33")
        (.jubjubMul (.ref "$helper26") (.ref "$helper35"))))).eval ctx env =
      .ok nextOwner2) :
    ∃ shared delta deltaNeg,
      ctx.jubjub.mul senderKey debitR = .ok shared ∧
      ctx.jubjub.add amount shared = .ok delta ∧
      ctx.jubjub.neg delta = .ok deltaNeg ∧
      ctx.jubjub.add oldOwner2 deltaNeg = .ok nextOwner2 := by
  obtain ⟨owner, neg, ownerRun, negRun, addRun⟩ := add_ok run
  have ownerEq := refPoint ownerRun oldStored
  subst owner
  obtain ⟨delta, deltaRun, negOracle⟩ := neg_ok negRun
  obtain ⟨amt, shared, amtRun, sharedRun, deltaOracle⟩ := add_ok deltaRun
  have amountEq := refPoint amtRun amountStored
  subst amt
  obtain ⟨key, scalar, keyRun, scalarRun, mulOracle⟩ := mul_ok sharedRun
  have keyEq := refPoint keyRun keyStored
  have scalarEq := refScalar scalarRun rStored
  subst key
  subst scalar
  exact ⟨shared, delta, neg, mulOracle, deltaOracle, negOracle, addRun⟩

private theorem credit_first_ok {ctx : EvalContext} {env : EvalEnv}
    {oldRecipient1 : Nat × Nat} {creditR : Nat} {nextRecipient1 : Nat × Nat}
    (oldStored : env.lookup "$helper29" =
      some (.jubjubPoint oldRecipient1.1 oldRecipient1.2))
    (rStored : env.lookup "$helper41" = some (.jubjubScalar creditR))
    (run : (Expr.jubjubAdd (.ref "$helper29")
      (.jubjubMulGenerator (.ref "$helper41"))).eval ctx env =
      .ok nextRecipient1) :
    ∃ mask,
      ctx.jubjub.mulGenerator creditR = .ok mask ∧
      ctx.jubjub.add oldRecipient1 mask = .ok nextRecipient1 := by
  obtain ⟨recipient, mask, recipientRun, maskRun, addRun⟩ := add_ok run
  have recipientEq := refPoint recipientRun oldStored
  subst recipient
  obtain ⟨scalar, scalarRun, maskOracle⟩ := mulGen_ok maskRun
  have scalarEq := refScalar scalarRun rStored
  subst scalar
  exact ⟨mask, maskOracle, addRun⟩

private theorem credit_second_ok {ctx : EvalContext} {env : EvalEnv}
    {oldRecipient2 recipientKey amount : Nat × Nat} {creditR : Nat}
    {nextRecipient2 : Nat × Nat}
    (oldStored : env.lookup "$helper30" =
      some (.jubjubPoint oldRecipient2.1 oldRecipient2.2))
    (keyStored : env.lookup "$helper3" =
      some (.jubjubPoint recipientKey.1 recipientKey.2))
    (amountStored : env.lookup "$helper33" =
      some (.jubjubPoint amount.1 amount.2))
    (rStored : env.lookup "$helper41" = some (.jubjubScalar creditR))
    (run : (Expr.jubjubAdd
      (.jubjubAdd (.ref "$helper30") (.ref "$helper33"))
      (.jubjubMul (.ref "$helper3") (.ref "$helper41"))).eval ctx env =
      .ok nextRecipient2) :
    ∃ withAmount shared,
      ctx.jubjub.add oldRecipient2 amount = .ok withAmount ∧
      ctx.jubjub.mul recipientKey creditR = .ok shared ∧
      ctx.jubjub.add withAmount shared = .ok nextRecipient2 := by
  obtain ⟨withAmount, shared, withAmountRun, sharedRun, addRun⟩ := add_ok run
  obtain ⟨old, amt, oldRun, amtRun, withAmountOracle⟩ := add_ok withAmountRun
  have oldEq := refPoint oldRun oldStored
  have amountEq := refPoint amtRun amountStored
  subst old
  subst amt
  obtain ⟨key, scalar, keyRun, scalarRun, mulOracle⟩ := mul_ok sharedRun
  have keyEq := refPoint keyRun keyStored
  have scalarEq := refScalar scalarRun rStored
  subst key
  subst scalar
  exact ⟨withAmount, shared, withAmountOracle, mulOracle, addRun⟩

/-- The two sender ciphertext updates are the point operations evaluated by
    the transfer source, including its generated debit randomness. -/
theorem sender_debit_calls (ctx : EvalContext) (keyEnv balanceEnv : EvalEnv)
    (value senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    (facts : KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2
      recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (run : extend ctx balancePrefix keyEnv = .ok balanceEnv) :
    ∃ nextOwner1 nextOwner2,
      Nonempty (SenderDebitCalls ctx balanceEnv value owner1 owner2 senderKey
        nextOwner1 nextOwner2) := by
  simp only [balancePrefix] at run
  obtain ⟨amount, amountRun, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨debitR, debitRRun, run⟩ := extendCons run
  obtain ⟨nextOwner1, next1Run, run⟩ := extendCons run
  obtain ⟨nextOwner2, next2Run, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨amountScalar, scalarRun, amountOracle⟩ := mulGen_ok amountRun
  obtain ⟨amountNative, nativeRun, scalarEq⟩ := scalar_ok scalarRun
  have nativeEq := refNative nativeRun facts.valueStored
  subst amountNative
  subst amountScalar
  obtain ⟨debitNative, _, debitEq⟩ := scalar_ok debitRRun
  have debitBound : debitR < Jubjub.scalarOrder :=
    debitEq.symm ▸ Nat.mod_lt debitNative (by decide)
  obtain ⟨mask, maskNeg, maskOracle, negOracle, next1Oracle⟩ :=
    debit_first_ok (debitR := debitR)
      (by simpa [List.lookup_cons] using facts.owner1Stored)
      (by simp [Value.pack]) next1Run
  obtain ⟨shared, delta, deltaNeg, sharedOracle, deltaOracle, deltaNegOracle,
      next2Oracle⟩ :=
    debit_second_ok (debitR := debitR) (amount := amount)
      (by simpa [List.lookup_cons] using facts.owner2Stored)
      (by simpa [List.lookup_cons] using facts.keyStored)
      (by simp [Value.pack, List.lookup_cons])
      (by simp [Value.pack, List.lookup_cons]) next2Run
  have next1Stored : balanceEnv.lookup "$helper36" =
      some (.jubjubPoint nextOwner1.1 nextOwner1.2) := by
    rw [extend] at run
    cases run
    simp [List.lookup_cons, Value.pack]
  have next2Stored : balanceEnv.lookup "$helper37" =
      some (.jubjubPoint nextOwner2.1 nextOwner2.2) := by
    rw [extend] at run
    cases run
    simp [List.lookup_cons, Value.pack]
  exact ⟨nextOwner1, nextOwner2, ⟨
    { amount := amount
      debitR := debitR
      debitBound := debitBound
      amountMul := amountOracle
      debitMask := mask
      debitMaskMul := maskOracle
      debitMaskNeg := maskNeg
      debitMaskNegRun := negOracle
      ownerNext1 := next1Oracle
      debitShared := shared
      debitSharedMul := sharedOracle
      debitAmount := delta
      debitAmountAdd := deltaOracle
      debitAmountNeg := deltaNeg
      debitAmountNegRun := deltaNegOracle
      ownerNext2 := next2Oracle
      next1Stored := next1Stored
      next2Stored := next2Stored }⟩⟩

structure RecipientCreditCalls (ctx : EvalContext) (balanceEnv : EvalEnv)
    (value : Nat) (oldRecipient1 oldRecipient2 recipientKey nextRecipient1 nextRecipient2 : Nat × Nat)
    where
  amount : Nat × Nat
  amountMul : ctx.jubjub.mulGenerator (value % Jubjub.scalarOrder) = .ok amount
  creditR : Nat
  creditBound : creditR < Jubjub.scalarOrder
  creditMask : Nat × Nat
  creditMaskMul : ctx.jubjub.mulGenerator creditR = .ok creditMask
  recipientNext1 : ctx.jubjub.add oldRecipient1 creditMask = .ok nextRecipient1
  recipientWithAmount : Nat × Nat
  recipientAmountAdd : ctx.jubjub.add oldRecipient2 amount = .ok recipientWithAmount
  creditShared : Nat × Nat
  creditSharedMul : ctx.jubjub.mul recipientKey creditR = .ok creditShared
  recipientNext2 : ctx.jubjub.add recipientWithAmount creditShared = .ok nextRecipient2
  next1Stored : balanceEnv.lookup "$helper42" =
    some (.jubjubPoint nextRecipient1.1 nextRecipient1.2)
  next2Stored : balanceEnv.lookup "$helper43" =
    some (.jubjubPoint nextRecipient2.1 nextRecipient2.2)

theorem recipient_credit_calls (ctx : EvalContext) (keyEnv balanceEnv : EvalEnv)
    (value senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    (facts : KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2
      recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (run : extend ctx balancePrefix keyEnv = .ok balanceEnv) :
    ∃ nextRecipient1 nextRecipient2,
      Nonempty (RecipientCreditCalls ctx balanceEnv value recipient1 recipient2 pk
        nextRecipient1 nextRecipient2) := by
  simp only [balancePrefix] at run
  obtain ⟨amount, amountRun, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨_, _, run⟩ := extendCons run
  obtain ⟨creditR, creditRRun, run⟩ := extendCons run
  obtain ⟨nextRecipient1, next1Run, run⟩ := extendCons run
  obtain ⟨nextRecipient2, next2Run, run⟩ := extendCons run
  obtain ⟨amountScalar, scalarRun, amountOracle⟩ := mulGen_ok amountRun
  obtain ⟨amountNative, nativeRun, scalarEq⟩ := scalar_ok scalarRun
  have nativeEq := refNative nativeRun facts.valueStored
  subst amountNative
  subst amountScalar
  obtain ⟨creditNative, _, creditEq⟩ := scalar_ok creditRRun
  have creditBound : creditR < Jubjub.scalarOrder :=
    creditEq.symm ▸ Nat.mod_lt creditNative (by decide)
  obtain ⟨mask, maskOracle, next1Oracle⟩ :=
    credit_first_ok (creditR := creditR)
      (by simpa [List.lookup_cons] using facts.recipient1Stored)
      (by simp [Value.pack]) next1Run
  obtain ⟨withAmount, shared, amountAdd, sharedOracle, next2Oracle⟩ :=
    credit_second_ok (creditR := creditR) (amount := amount)
      (by simpa [List.lookup_cons] using facts.recipient2Stored)
      (by simpa [List.lookup_cons] using facts.recipientKeyStored)
      (by simp [Value.pack, List.lookup_cons])
      (by simp [Value.pack, List.lookup_cons]) next2Run
  have next1Stored : balanceEnv.lookup "$helper42" =
      some (.jubjubPoint nextRecipient1.1 nextRecipient1.2) := by
    rw [extend] at run
    cases run
    simp [List.lookup_cons, Value.pack]
  have next2Stored : balanceEnv.lookup "$helper43" =
      some (.jubjubPoint nextRecipient2.1 nextRecipient2.2) := by
    rw [extend] at run
    cases run
    simp [Value.pack]
  exact ⟨nextRecipient1, nextRecipient2, ⟨
    { amount := amount
      amountMul := amountOracle
      creditR := creditR
      creditBound := creditBound
      creditMask := mask
      creditMaskMul := maskOracle
      recipientNext1 := next1Oracle
      recipientWithAmount := withAmount
      recipientAmountAdd := amountAdd
      creditShared := shared
      creditSharedMul := sharedOracle
      recipientNext2 := next2Oracle
      next1Stored := next1Stored
      next2Stored := next2Stored }⟩⟩

/-- The successful source balance trace supplies both sides of the transfer
    oracle relation. Coordinate round-trips are stated explicitly because
    the oracle interface permits normalized point representations. -/
theorem balance_oracle_calls (ctx : EvalContext) (keyEnv balanceEnv : EvalEnv)
    (value senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    (facts : KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2
      recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (run : extend ctx balancePrefix keyEnv = .ok balanceEnv)
    (valueBound : value ≤ uint128Max)
    (owner1Roundtrip : owner1 = oldOwner1)
    (owner2Roundtrip : owner2 = oldOwner2)
    (recipient1Roundtrip : recipient1 = oldRecipient1)
    (recipient2Roundtrip : recipient2 = oldRecipient2) :
    ∃ debitR creditR nextOwner1 nextOwner2 nextRecipient1 nextRecipient2,
      Nonempty (TransferOracleCalls ctx value senderSecret debitR creditR senderKey pk
        oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 nextOwner1 nextOwner2
        nextRecipient1 nextRecipient2) ∧
      balanceEnv.lookup "$helper36" =
        some (.jubjubPoint nextOwner1.1 nextOwner1.2) ∧
      balanceEnv.lookup "$helper37" =
        some (.jubjubPoint nextOwner2.1 nextOwner2.2) ∧
      balanceEnv.lookup "$helper42" =
        some (.jubjubPoint nextRecipient1.1 nextRecipient1.2) ∧
      balanceEnv.lookup "$helper43" =
        some (.jubjubPoint nextRecipient2.1 nextRecipient2.2) := by
  obtain ⟨nextOwner1, nextOwner2, ⟨debit⟩⟩ :=
    sender_debit_calls ctx keyEnv balanceEnv value senderSecret senderKey pk
      owner1 owner2 recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 facts run
  obtain ⟨nextRecipient1, nextRecipient2, ⟨credit⟩⟩ :=
    recipient_credit_calls ctx keyEnv balanceEnv value senderSecret senderKey pk
      owner1 owner2 recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1
      oldRecipient2 facts run
  have sameAmount : debit.amount = credit.amount :=
    Except.ok.inj (debit.amountMul.symm.trans credit.amountMul)
  have recipientAmountAdd :
      ctx.jubjub.add recipient2 debit.amount = .ok credit.recipientWithAmount := by
    rw [sameAmount]
    exact credit.recipientAmountAdd
  subst owner1
  subst owner2
  subst recipient1
  subst recipient2
  exact ⟨debit.debitR, credit.creditR, nextOwner1, nextOwner2,
    nextRecipient1, nextRecipient2, ⟨
    { valueBound := valueBound
      secretBound := facts.secretBound
      debitBound := debit.debitBound
      creditBound := credit.creditBound
      senderKeyFromSecret := facts.keyRun
      ownerRead1 := facts.ownerRead1
      ownerRead2 := facts.ownerRead2
      recipientRead1 := facts.recipientRead1
      recipientRead2 := facts.recipientRead2
      amount := debit.amount
      amountMul := debit.amountMul
      debitMask := debit.debitMask
      debitMaskMul := debit.debitMaskMul
      debitMaskNeg := debit.debitMaskNeg
      debitMaskNegRun := debit.debitMaskNegRun
      ownerNext1 := debit.ownerNext1
      debitShared := debit.debitShared
      debitSharedMul := debit.debitSharedMul
      debitAmount := debit.debitAmount
      debitAmountAdd := debit.debitAmountAdd
      debitAmountNeg := debit.debitAmountNeg
      debitAmountNegRun := debit.debitAmountNegRun
      ownerNext2 := debit.ownerNext2
      creditMask := credit.creditMask
      creditMaskMul := credit.creditMaskMul
      recipientNext1 := credit.recipientNext1
      recipientWithAmount := credit.recipientWithAmount
      recipientAmountAdd := recipientAmountAdd
      creditShared := credit.creditShared
      creditSharedMul := credit.creditSharedMul
      recipientNext2 := credit.recipientNext2 }⟩,
    debit.next1Stored, debit.next2Stored,
    credit.next1Stored, credit.next2Stored⟩

private theorem constraints_run {ctx : EvalContext} {env outputs : EvalEnv}
    {c : Circuit} (success : c.run ctx env = .ok outputs) :
    runConstraints ctx env c.constraints = .ok () := by
  unfold Circuit.run at success
  dsimp only at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, checked, _⟩ := bind_ok success
  exact checked

private theorem constraint_cons {ctx : EvalContext} {env : EvalEnv}
    {test : Expr .bool} {rest : List (Expr .bool)}
    (success : runConstraints ctx env (test :: rest) = .ok ()) :
    test.eval ctx env = .ok Bool.true ∧
      runConstraints ctx env rest = .ok () := by
  rw [runConstraints] at success
  split at success <;> try contradiction
  exact ⟨by assumption, success⟩

private theorem constraints_drop {ctx : EvalContext} {env : EvalEnv}
    (conditions : List (Expr .bool)) (n : Nat)
    (success : runConstraints ctx env conditions = .ok ()) :
    runConstraints ctx env (conditions.drop n) = .ok () := by
  induction n generalizing conditions with
  | zero => simpa using success
  | succ n ih =>
    cases conditions with
    | nil => simp [runConstraints]
    | cons test rest =>
      exact ih rest (constraint_cons success).2

private theorem constraint6_exists :
    0 < (transferEntry.circuit.constraints.drop 6).length := by
  rw [entry_circuit]
  unfold OpenZeppelinPort.transferValue
  decide +kernel

def decryptConstraint : Expr .bool :=
  (transferEntry.circuit.constraints.drop 6)[0]'constraint6_exists

private theorem list_head_cons {α : Type} (xs : List α) (h : 0 < xs.length) :
    xs = xs[0]'h :: xs.drop 1 := by
  cases xs with
  | nil => cases h
  | cons item rest => rfl

private theorem constraint6_head :
    transferEntry.circuit.constraints.drop 6 =
      decryptConstraint :: transferEntry.circuit.constraints.drop 7 := by
  have head := list_head_cons (transferEntry.circuit.constraints.drop 6)
    constraint6_exists
  simpa only [decryptConstraint, List.drop_drop, Nat.reduceAdd] using head

theorem source_decrypt_constraint (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    decryptConstraint.eval ctx env = .ok Bool.true := by
  have checked := constraints_run run
  have suffix := constraints_drop transferEntry.circuit.constraints 6 checked
  rw [constraint6_head] at suffix
  exact (constraint_cons suffix).1

def decryptSteps : List Step := stepsFuel 128 decryptConstraint
def decryptTail : Expr .bool := tailFuel 128 decryptConstraint

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem decrypt_prefix_shape : decryptSteps.take 37 =
    inputPrefix ++ keyPrefix ++ balancePrefix := by
  unfold decryptSteps decryptConstraint
  simp only [entry_circuit]
  unfold OpenZeppelinPort.transferValue inputPrefix keyPrefix balancePrefix
    balanceDomain creditDomain
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem decrypt_expr :
    decryptConstraint = wrapTrace decryptSteps decryptTail := by
  exact rebuild 128 decryptConstraint

theorem source_decrypt_trace (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ extended,
      extend ctx decryptSteps env = .ok extended ∧
      decryptTail.eval ctx extended = .ok Bool.true := by
  have checked := source_decrypt_constraint ctx env outputs run
  rw [decrypt_expr, eval_wrap] at checked
  exact bind_ok checked

theorem source_decrypt_balance_prefix (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv balanceEnv suffixEnv,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv ∧
      extend ctx balancePrefix keyEnv = .ok balanceEnv ∧
      extend ctx (decryptSteps.drop 37) balanceEnv = .ok suffixEnv ∧
      decryptTail.eval ctx suffixEnv = .ok Bool.true := by
  obtain ⟨suffixEnv, trace, asserted⟩ := source_decrypt_trace ctx env outputs run
  rw [← List.take_append_drop 37 decryptSteps, decrypt_prefix_shape] at trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix ++ balancePrefix) (decryptSteps.drop 37) env] at trace
  obtain ⟨balanceEnv, prefixRun, suffixRun⟩ := bind_ok trace
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    (inputPrefix ++ keyPrefix) balancePrefix env] at prefixRun
  obtain ⟨keyEnv, prefixRun, balanceRun⟩ := bind_ok prefixRun
  rw [ConfidentialTokenMintBalanceConstruction.extend_append ctx
    inputPrefix keyPrefix env] at prefixRun
  obtain ⟨inputEnv, inputRun, keyRun⟩ := bind_ok prefixRun
  exact ⟨inputEnv, keyEnv, balanceEnv, suffixEnv,
    inputRun, keyRun, balanceRun, suffixRun, asserted⟩

def decryptPoint : Expr .jubjubPoint :=
  .jubjubAdd (.ref "$helper28")
    (.jubjubNeg (.jubjubMul (.ref "$helper27") (.ref "$helper25")))

def decryptExpected : Expr .jubjubPoint :=
  .jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref "$helper22" : Expr (.uint (2 ^ 248 - 1)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem decrypt_tail_shape : decryptTail =
    .eq (.eq decryptPoint decryptExpected) (.bool Bool.true) := by
  unfold decryptTail decryptConstraint decryptPoint decryptExpected
  simp only [entry_circuit]
  unfold OpenZeppelinPort.transferValue
  with_unfolding_all rfl

private theorem bool_eq_true {ctx : EvalContext} {env : EvalEnv}
    {left : Expr .bool}
    (run : (Expr.eq left (.bool Bool.true)).eval ctx env = .ok Bool.true) :
    left.eval ctx env = .ok Bool.true := by
  rw [Expr.eval] at run
  obtain ⟨value, leftRun, run⟩ := bind_ok run
  obtain ⟨constant, constantRun, run⟩ := bind_ok run
  have constantEq : constant = Bool.true := by
    have checked : (.ok Bool.true : Except String _root_.Bool) = .ok constant := by
      simpa only [Expr.eval] using constantRun
    exact (Except.ok.inj checked).symm
  subst constant
  have valueEq : value = Bool.true := by
    have same : (value == Bool.true) = Bool.true := by
      change (.ok (value == Bool.true) : Except String _root_.Bool) = .ok Bool.true at run
      exact Except.ok.inj run
    exact beq_iff_eq.mp same
  exact valueEq ▸ leftRun

private theorem point_eq_true {ctx : EvalContext} {env : EvalEnv}
    {left right : Expr .jubjubPoint}
    (run : (Expr.eq left right).eval ctx env = .ok Bool.true) :
    ∃ p q, left.eval ctx env = .ok p ∧ right.eval ctx env = .ok q ∧ p = q := by
  rw [Expr.eval] at run
  obtain ⟨p, leftRun, run⟩ := bind_ok run
  obtain ⟨q, rightRun, run⟩ := bind_ok run
  have same : (p == q) = Bool.true := by
    change (.ok (p == q) : Except String _root_.Bool) = .ok Bool.true at run
    exact Except.ok.inj run
  exact ⟨p, q, leftRun, rightRun, beq_iff_eq.mp same⟩

theorem source_decrypt_equality (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ inputEnv keyEnv balanceEnv suffixEnv p q,
      extend ctx inputPrefix env = .ok inputEnv ∧
      extend ctx keyPrefix inputEnv = .ok keyEnv ∧
      extend ctx balancePrefix keyEnv = .ok balanceEnv ∧
      extend ctx (decryptSteps.drop 37) balanceEnv = .ok suffixEnv ∧
      decryptPoint.eval ctx suffixEnv = .ok p ∧
      decryptExpected.eval ctx suffixEnv = .ok q ∧ p = q := by
  obtain ⟨inputEnv, keyEnv, balanceEnv, suffixEnv, inputRun, keyRun,
      balanceRun, suffixRun, asserted⟩ :=
    source_decrypt_balance_prefix ctx env outputs run
  rw [decrypt_tail_shape] at asserted
  have checked := bool_eq_true asserted
  obtain ⟨p, q, pointRun, expectedRun, same⟩ := point_eq_true checked
  exact ⟨inputEnv, keyEnv, balanceEnv, suffixEnv, p, q,
    inputRun, keyRun, balanceRun, suffixRun, pointRun, expectedRun, same⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem decrypt_suffix_no_shadow :
    ∀ step ∈ decryptSteps.drop 37,
      step.name ≠ "$helper22" ∧ step.name ≠ "$helper25" ∧
      step.name ≠ "$helper27" ∧ step.name ≠ "$helper28" := by
  unfold decryptSteps decryptConstraint
  simp only [entry_circuit]
  unfold OpenZeppelinPort.transferValue
  decide +kernel

private theorem balance_no_shadow :
    ∀ step ∈ balancePrefix,
      step.name ≠ "$helper22" ∧ step.name ≠ "$helper25" ∧
      step.name ≠ "$helper27" ∧ step.name ≠ "$helper28" := by
  unfold balancePrefix
  decide

private theorem key_no_shadow22 :
    ∀ step ∈ keyPrefix, step.name ≠ "$helper22" := by
  unfold keyPrefix
  decide

private theorem value_cast_wide_native {ctx : EvalContext} {env : EvalEnv}
    {name : String} {value result : Nat}
    (run : (Expr.cast .native (.ref name : Expr (.uint (2 ^ 248 - 1)))).eval ctx env =
      .ok result)
    (stored : env.lookup name = some (.uint (2 ^ 248 - 1) value)) : result = value := by
  rw [Expr.eval.eq_72] at run
  simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨input, inputRun, run⟩ := bind_ok run
  have same : input = value := by
    have found := ref_wide_ok inputRun
    rw [stored] at found
    cases found
    rfl
  change (if input < ctx.modulus then Except.ok input
    else Except.error "noncanonical scalar conversion") = .ok result at run
  split at run <;> try contradiction
  exact (Except.ok.inj run).symm.trans same

private theorem source_decrypt_point_ok {ctx : EvalContext} {env : EvalEnv}
    {owner1 owner2 : Nat × Nat} {secret : Nat} {result : Nat × Nat}
    (owner1Stored : env.lookup "$helper27" =
      some (.jubjubPoint owner1.1 owner1.2))
    (owner2Stored : env.lookup "$helper28" =
      some (.jubjubPoint owner2.1 owner2.2))
    (secretStored : env.lookup "$helper25" = some (.jubjubScalar secret))
    (run : decryptPoint.eval ctx env = .ok result) :
    ∃ shared opposite,
      ctx.jubjub.mul owner1 secret = .ok shared ∧
      ctx.jubjub.neg shared = .ok opposite ∧
      ctx.jubjub.add owner2 opposite = .ok result := by
  change (Expr.jubjubAdd (.ref "$helper28")
    (.jubjubNeg (.jubjubMul (.ref "$helper27") (.ref "$helper25")))).eval ctx env =
    .ok result at run
  obtain ⟨old2, opposite, old2Run, oppositeRun, addRun⟩ := add_ok run
  have old2Eq := refPoint old2Run owner2Stored
  subst old2
  obtain ⟨shared, sharedRun, negRun⟩ := neg_ok oppositeRun
  obtain ⟨old1, scalar, old1Run, scalarRun, mulRun⟩ := mul_ok sharedRun
  have old1Eq := refPoint old1Run owner1Stored
  have scalarEq := refScalar scalarRun secretStored
  subst old1
  subst scalar
  exact ⟨shared, opposite, mulRun, negRun, addRun⟩

private theorem source_decrypt_expected_ok {ctx : EvalContext} {env : EvalEnv}
    {plaintext : Nat} {result : Nat × Nat}
    (plainStored : env.lookup "$helper22" =
      some (.uint (2 ^ 248 - 1) plaintext))
    (run : decryptExpected.eval ctx env = .ok result) :
    ctx.jubjub.mulGenerator (plaintext % Jubjub.scalarOrder) = .ok result := by
  change (Expr.jubjubMulGenerator (.jubjubScalarFromNative
    (.cast .native (.ref "$helper22" : Expr (.uint (2 ^ 248 - 1)))))).eval ctx env =
    .ok result at run
  obtain ⟨scalar, scalarRun, oracle⟩ := mulGen_ok run
  obtain ⟨native, nativeRun, scalarEq⟩ := scalar_ok scalarRun
  have nativeEq := value_cast_wide_native nativeRun plainStored
  subst native
  subst scalar
  exact oracle

/-- Constraint 6 identifies the bounded plaintext witness with decryption
    of the source ciphertext fields. The equality comes from the evaluated
    constraint, with its helper references carried through the source lets. -/
theorem asserted_decrypt_from_trace {ctx : EvalContext}
    (model : TransferJubjubModel ctx G)
    (inputEnv keyEnv balanceEnv suffixEnv : EvalEnv)
    (value plaintext senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    (p q : Nat × Nat)
    (plainIn : inputEnv.lookup "$helper22" =
      some (.uint (2 ^ 248 - 1) plaintext))
    (plainBound : plaintext < 2 ^ 248)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv)
    (balanceRun : extend ctx balancePrefix keyEnv = .ok balanceEnv)
    (suffixRun : extend ctx (decryptSteps.drop 37) balanceEnv = .ok suffixEnv)
    (facts : KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2
      recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (pointRun : decryptPoint.eval ctx suffixEnv = .ok p)
    (expectedRun : decryptExpected.eval ctx suffixEnv = .ok q)
    (same : p = q) :
    model.base.decrypt senderSecret oldOwner1 oldOwner2 =
      model.base.encode plaintext := by
  have keyPlain := extend_preserves_lookup ctx keyPrefix inputEnv keyEnv
    "$helper22" key_no_shadow22 keyRun
  have balancePlain := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper22" (fun step inSteps => (balance_no_shadow step inSteps).1) balanceRun
  have suffixPlain := extend_preserves_lookup ctx (decryptSteps.drop 37)
    balanceEnv suffixEnv "$helper22"
    (fun step inSteps => (decrypt_suffix_no_shadow step inSteps).1) suffixRun
  have plainStored : suffixEnv.lookup "$helper22" =
      some (.uint (2 ^ 248 - 1) plaintext) :=
    suffixPlain.trans (balancePlain.trans (keyPlain.trans plainIn))
  have balanceSecret := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper25" (fun step inSteps => (balance_no_shadow step inSteps).2.1) balanceRun
  have suffixSecret := extend_preserves_lookup ctx (decryptSteps.drop 37)
    balanceEnv suffixEnv "$helper25"
    (fun step inSteps => (decrypt_suffix_no_shadow step inSteps).2.1) suffixRun
  have secretStored := suffixSecret.trans (balanceSecret.trans facts.secretStored)
  have balanceOwner1 := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper27" (fun step inSteps => (balance_no_shadow step inSteps).2.2.1) balanceRun
  have suffixOwner1 := extend_preserves_lookup ctx (decryptSteps.drop 37)
    balanceEnv suffixEnv "$helper27"
    (fun step inSteps => (decrypt_suffix_no_shadow step inSteps).2.2.1) suffixRun
  have owner1Stored := suffixOwner1.trans (balanceOwner1.trans facts.owner1Stored)
  have balanceOwner2 := extend_preserves_lookup ctx balancePrefix keyEnv balanceEnv
    "$helper28" (fun step inSteps => (balance_no_shadow step inSteps).2.2.2) balanceRun
  have suffixOwner2 := extend_preserves_lookup ctx (decryptSteps.drop 37)
    balanceEnv suffixEnv "$helper28"
    (fun step inSteps => (decrypt_suffix_no_shadow step inSteps).2.2.2) suffixRun
  have owner2Stored := suffixOwner2.trans (balanceOwner2.trans facts.owner2Stored)
  obtain ⟨shared, opposite, sharedRun, negRun, addRun⟩ :=
    source_decrypt_point_ok owner1Stored owner2Stored secretStored pointRun
  have expectedMod := source_decrypt_expected_ok plainStored expectedRun
  have plaintextSmall : plaintext < Jubjub.scalarOrder :=
    Nat.lt_trans plainBound (by decide : 2 ^ 248 < Jubjub.scalarOrder)
  have expectedOracle : ctx.jubjub.mulGenerator plaintext = .ok q := by
    simpa [Nat.mod_eq_of_lt plaintextSmall] using expectedMod
  have pointEq : model.base.point p =
      model.base.decrypt senderSecret oldOwner1 oldOwner2 := by
    rw [model.base.pointAdd addRun, model.pointNeg negRun,
      model.base.pointMul facts.secretBound sharedRun,
      model.base.coordinates facts.ownerRead1,
      model.base.coordinates facts.ownerRead2]
    rfl
  have expectedEq : model.base.point q = model.base.encode plaintext :=
    model.base.generatorMul plaintextSmall expectedOracle
  exact pointEq.symm.trans ((congrArg model.base.point same).trans expectedEq)

theorem source_asserted_decrypt {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv)
    (inputEnv keyEnv balanceEnv : EvalEnv)
    (value plaintext senderSecret : Nat)
    (senderKey pk owner1 owner2 recipient1 recipient2 : Nat × Nat)
    (oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 : Nat × Nat)
    (inputRun : extend ctx inputPrefix env = .ok inputEnv)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv)
    (balanceRun : extend ctx balancePrefix keyEnv = .ok balanceEnv)
    (plainIn : inputEnv.lookup "$helper22" =
      some (.uint (2 ^ 248 - 1) plaintext))
    (plainBound : plaintext < 2 ^ 248)
    (facts : KeyFacts ctx keyEnv value senderSecret senderKey pk owner1 owner2
      recipient1 recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    model.base.decrypt senderSecret oldOwner1 oldOwner2 =
      model.base.encode plaintext := by
  obtain ⟨inputEnv', keyEnv', balanceEnv', suffixEnv, p, q,
      inputRun', keyRun', balanceRun', suffixRun, pointRun, expectedRun,
      same⟩ := source_decrypt_equality ctx env outputs run
  have inputEq : inputEnv' = inputEnv :=
    Except.ok.inj (inputRun'.symm.trans inputRun)
  subst inputEnv'
  have keyEq : keyEnv' = keyEnv :=
    Except.ok.inj (keyRun'.symm.trans keyRun)
  subst keyEnv'
  have balanceEq : balanceEnv' = balanceEnv :=
    Except.ok.inj (balanceRun'.symm.trans balanceRun)
  subst balanceEnv'
  exact asserted_decrypt_from_trace model inputEnv keyEnv balanceEnv suffixEnv
    value plaintext senderSecret senderKey pk owner1 owner2 recipient1 recipient2
    oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 p q plainIn plainBound
    keyRun balanceRun suffixRun facts pointRun expectedRun same

/-- A successful generated subtraction rejects any value above the private
    UInt248 plaintext witness. This is obtained from the source expression. -/
theorem checked_no_overspend (ctx : EvalContext) (env inputEnv keyEnv : EvalEnv)
    (inputRun : extend ctx inputPrefix env = .ok inputEnv)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv) :
    ∃ value plaintext,
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper21" = some (.uint (2 ^ 248 - 1) plaintext) ∧
      plaintext < 2 ^ 248 ∧ value ≤ plaintext := by
  obtain ⟨value, plaintext, amountInput, plainInput, amountIn, plainIn,
      plainBound, _⟩ :=
    input_values ctx env inputEnv inputRun
  simp only [keyPrefix] at keyRun
  obtain ⟨identity, _, keyRun⟩ := extendCons keyRun
  obtain ⟨accountId, _, keyRun⟩ := extendCons keyRun
  obtain ⟨ownerSecret, _, keyRun⟩ := extendCons keyRun
  obtain ⟨ownerKey, _, keyRun⟩ := extendCons keyRun
  obtain ⟨owner1, _, keyRun⟩ := extendCons keyRun
  obtain ⟨owner2, _, keyRun⟩ := extendCons keyRun
  obtain ⟨recipient1, _, keyRun⟩ := extendCons keyRun
  obtain ⟨recipient2, _, keyRun⟩ := extendCons keyRun
  obtain ⟨amountField, _, keyRun⟩ := extendCons keyRun
  obtain ⟨remaining, subtraction, keyRun⟩ := extendCons keyRun
  obtain ⟨a, b, left, right, safe⟩ := usub_inputs subtraction
  have leftValue := ref_wide_ok left
  have aEq : a = plaintext := by
    simp only [List.lookup_cons] at leftValue
    simp at leftValue
    rw [plainIn] at leftValue
    cases leftValue
    rfl
  have bEq : b = value := by
    apply cast_uint128_wide right
    simpa [List.lookup_cons] using amountIn
  exact ⟨value, plaintext, amountInput, plainInput, plainBound,
    aEq ▸ bEq ▸ safe⟩

theorem circuit_no_overspend (ctx : EvalContext) (env outputs : EvalEnv)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ value plaintext,
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper21" = some (.uint (2 ^ 248 - 1) plaintext) ∧
      plaintext < 2 ^ 248 ∧ value ≤ plaintext := by
  obtain ⟨inputEnv, keyEnv, inputRun, keyRun⟩ := key_prefix_run ctx env outputs run
  exact checked_no_overspend ctx env inputEnv keyEnv inputRun keyRun

theorem checked_no_overspend_fixed (ctx : EvalContext) (env inputEnv keyEnv : EvalEnv)
    (value plaintext : Nat)
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (plainInput : env.lookup "$helper21" =
      some (.uint (2 ^ 248 - 1) plaintext))
    (inputRun : extend ctx inputPrefix env = .ok inputEnv)
    (keyRun : extend ctx keyPrefix inputEnv = .ok keyEnv) :
    value ≤ plaintext := by
  obtain ⟨actualValue, actualPlain, foundValue, foundPlain, _, safe⟩ :=
    checked_no_overspend ctx env inputEnv keyEnv inputRun keyRun
  have sameValue := Option.some.inj (valueInput.symm.trans foundValue)
  have valueEq : value = actualValue := (Value.uint.inj sameValue).2
  have samePlain := Option.some.inj (plainInput.symm.trans foundPlain)
  have plainEq : plaintext = actualPlain := (Value.uint.inj samePlain).2
  simpa [valueEq, plainEq] using safe

def CoordinateRoundtrip (ctx : EvalContext) : Prop :=
  ∀ x y p, ctx.jubjub.fromCoordinates x y = .ok p → p = (x, y)

/-- Successful production circuit evaluation supplies one coherent source
    witness, both point updates, the public coordinates and the asserted
    entering balance decryption. -/
theorem circuit_source_package {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv)
    (roundtrip : CoordinateRoundtrip ctx)
    (run : transferEntry.circuit.run ctx env = .ok outputs) :
    ∃ (inputEnv : EvalEnv) (value plaintext senderSecret debitR creditR : Nat)
      (senderKey pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2
        nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 : Nat × Nat),
      InputPoints env inputEnv pk oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper21" = some (.uint (2 ^ 248 - 1) plaintext) ∧
      value ≤ uint128Max ∧ plaintext < 2 ^ 248 ∧ value ≤ plaintext ∧
      Nonempty (TransferOracleCalls ctx value senderSecret debitR creditR senderKey pk
        oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 nextOwner1 nextOwner2
        nextRecipient1 nextRecipient2) ∧
      CoordinateOutputs outputs nextOwner1 nextOwner2 nextRecipient1 nextRecipient2 ∧
      model.base.decrypt senderSecret oldOwner1 oldOwner2 =
        model.base.encode plaintext ∧
      outputs.lookup "result.ownerKeyX" = some (.native senderKey.1) ∧
      outputs.lookup "result.ownerKeyY" = some (.native senderKey.2) := by
  obtain ⟨inputEnv, keyEnv, balanceEnv, outOwner1, outOwner2,
      outRecipient1, outRecipient2, inputRun, keyRun, balanceRun,
      outOwner1Stored, outOwner2Stored, outRecipient1Stored,
      outRecipient2Stored, coords⟩ :=
    circuit_coordinate_outputs ctx env outputs run
  obtain ⟨value, plaintext, valueInput, plainInput, valueIn, plainIn,
      plainBound, valueBound⟩ := input_values ctx env inputEnv inputRun
  obtain ⟨pk, oldOwner1, oldOwner2, oldRecipient1, oldRecipient2, points⟩ :=
    input_points ctx env inputEnv inputRun
  obtain ⟨senderSecret, senderKey, owner1, owner2, recipient1, recipient2,
      facts⟩ := key_facts ctx inputEnv keyEnv value pk oldOwner1 oldOwner2
        oldRecipient1 oldRecipient2 points valueIn keyRun
  have owner1Roundtrip : owner1 = oldOwner1 := by
    simpa using roundtrip _ _ _ facts.ownerRead1
  have owner2Roundtrip : owner2 = oldOwner2 := by
    simpa using roundtrip _ _ _ facts.ownerRead2
  have recipient1Roundtrip : recipient1 = oldRecipient1 := by
    simpa using roundtrip _ _ _ facts.recipientRead1
  have recipient2Roundtrip : recipient2 = oldRecipient2 := by
    simpa using roundtrip _ _ _ facts.recipientRead2
  obtain ⟨debitR, creditR, nextOwner1, nextOwner2, nextRecipient1,
      nextRecipient2, calls, owner1Stored, owner2Stored, recipient1Stored,
      recipient2Stored⟩ := balance_oracle_calls ctx keyEnv balanceEnv
        value senderSecret senderKey pk owner1 owner2 recipient1 recipient2
        oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 facts balanceRun valueBound
        owner1Roundtrip owner2Roundtrip recipient1Roundtrip recipient2Roundtrip
  have sameOwner1 := same_point_lookup outOwner1Stored owner1Stored
  have sameOwner2 := same_point_lookup outOwner2Stored owner2Stored
  have sameRecipient1 := same_point_lookup outRecipient1Stored recipient1Stored
  have sameRecipient2 := same_point_lookup outRecipient2Stored recipient2Stored
  subst outOwner1
  subst outOwner2
  subst outRecipient1
  subst outRecipient2
  have safe := checked_no_overspend_fixed ctx env inputEnv keyEnv value plaintext
    valueInput plainInput inputRun keyRun
  have asserted := source_asserted_decrypt model env outputs inputEnv keyEnv
    balanceEnv value plaintext senderSecret senderKey pk owner1 owner2 recipient1
    recipient2 oldOwner1 oldOwner2 oldRecipient1 oldRecipient2 inputRun keyRun
    balanceRun plainIn plainBound facts run
  obtain ⟨ownerKeyX, ownerKeyY⟩ := circuit_owner_key_from_key_env ctx
    env outputs inputEnv keyEnv senderKey inputRun keyRun facts.keyStored run
  exact ⟨inputEnv, value, plaintext, senderSecret, debitR, creditR, senderKey, pk,
    oldOwner1, oldOwner2, oldRecipient1, oldRecipient2, nextOwner1, nextOwner2,
    nextRecipient1, nextRecipient2, points, valueInput, plainInput, valueBound,
    plainBound, safe, calls, coords, asserted, ownerKeyX, ownerKeyY⟩

end TransferTrace

end OpenZeppelinPort.ConfidentialTokenTransferConservation
