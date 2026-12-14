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
  clear membership run
  cases effect <;> simp only [transferAllowed, _root_.Bool.false_eq_true] at admitted
  all_goals
    dsimp only [Prod.fst, Prod.snd] at stepped
    generalize transferEntry.effectGuards[index]?.getD none = guard at stepped
    cases guard <;> simp only [Option.isSome, _root_.Bool.false_eq_true, ite_false, ite_true,
      bind_pure_comp, pure_bind] at stepped
    repeat' first | rfl | mint_peel_success stepped | split at stepped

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
      dsimp only at run
      cases effects : runEffectsWithGuardsAndEnv ctx transferEntry.effects
          transferEntry.effectGuards (values ++ env) (transferInitial state) with
      | error message =>
        simp only [transferInitial, mintInitial] at effects
        rw [effects] at run
        contradiction
      | ok frame =>
        obtain ⟨finalEnv, finalState⟩ := frame
        simp only [transferInitial, mintInitial] at effects
        rw [effects] at run
        dsimp only at run
        cases returns : Entrypoint.evalReturns ctx transferEntry finalEnv with
        | error message => rw [returns] at run; contradiction
        | ok returned =>
          rw [returns] at run
          have same := effects_preserve_cells ctx (values ++ env) finalEnv
            (transferInitial state) finalState (by
              simpa only [transferInitial, mintInitial] using effects)
          cases run
          exact congrArg (fun cells => cells.lookup "totalSupply") same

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
      runEffectsWithGuardsAndEnv ctx transferEntry.effects transferEntry.effectGuards
        (circuitOutputs ++ env) (transferInitial state) = .ok (finalEnv, next) ∧
      Entrypoint.evalReturns ctx transferEntry finalEnv = .ok returned ∧
      outputs = circuitOutputs ++ returned := by
  unfold Entrypoint.run at run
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
      cases effects : runEffectsWithGuardsAndEnv ctx transferEntry.effects
          transferEntry.effectGuards (circuitOutputs ++ env) (transferInitial state) with
      | error message =>
        simp only [transferInitial, mintInitial] at effects
        rw [effects] at run
        contradiction
      | ok frame =>
        obtain ⟨finalEnv, finalState⟩ := frame
        simp only [transferInitial, mintInitial] at effects
        rw [effects] at run
        dsimp only at run
        cases returns : Entrypoint.evalReturns ctx transferEntry finalEnv with
        | error message => rw [returns] at run; contradiction
        | ok returned =>
          rw [returns] at run
          cases run
          exact ⟨circuitOutputs, finalEnv, returned, rfl, by
            simpa only [transferInitial, mintInitial] using effects, returns, rfl⟩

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

end TransferTrace

end OpenZeppelinPort.ConfidentialTokenTransferConservation
