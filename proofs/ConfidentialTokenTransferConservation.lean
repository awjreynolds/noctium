import proofs.ConfidentialTokenMintDecryption
import proofs.ConfidentialTokenMintFrame
import proofs.ConfidentialTokenMintRun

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

end OpenZeppelinPort.ConfidentialTokenTransferConservation
