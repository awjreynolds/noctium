import proofs.ConfidentialTokenMintNativeObservers
import proofs.ConfidentialTokenMintProcessorLedger

/-! Link the committed token state to the callee's complete reconstructed
input record. Agreement on the disclosed claim alone leaves the private
seed and other callee fields unconstrained. The comparison is local. No
seed, private tape or key is added to the public projection.

The trace supplies checked artifacts, satisfaction, entering state and
matched reads. The reviewed commit and authenticated encoding remain explicit
premises. No ledger inclusion, proof verification or finality is derived. -/

namespace OpenZeppelinPort.ConfidentialTokenMintSuccessor

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintNativeObservers (Trace frame decoded_link_exact)
open ConfidentialTokenMintPairRelease (Attempt result)
open ConfidentialTokenMintInputCompleteness (Inputs Bounds)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintNativeCredit (next1 next2)
open ConfidentialTokenMintNativeMemo (memoPoint readOutputs)
open ConfidentialTokenMintSourceInputs (reconstruct)
open ConfidentialTokenMintSupply
open ConfidentialTokenMintCaller (countCell successor)
open ConfidentialTokenMintImpactMachine (Ledger encode execute)

def binds (i : Inputs) (args : List Scalar) (streams : InputStreams) : _root_.Bool :=
  decide (reconstruct args streams = some i.source)

theorem source_of_streams {ctx : EvalContext} {i : Inputs} (bounds : Bounds ctx i) (w : Witness) :
    binds i i.arguments (i.streams w) = Bool.true :=
  decide_eq_true (ConfidentialTokenMintInputCompleteness.reconstruct bounds w)

/-- The canonical source record determines every component, including the
private seed and epoch, even for two offers with the same caller arguments. -/
theorem inputs_unique {i j : Inputs} {args : List Scalar} {streams : InputStreams}
    (left : binds i args streams = Bool.true) (right : binds j args streams = Bool.true) :
    i = j := by
  have eq := Option.some.inj ((of_decide_eq_true left).symm.trans (of_decide_eq_true right))
  cases i
  cases j
  simp [Inputs.source] at eq
  simp [Prod.ext_iff, eq]

variable {a : Attempt} {next : Snapshot LedgerState LedgerState}

private theorem same_result (t : Trace a)
    (bound : binds a.inputs t.callee.args t.callee.streams = Bool.true)
    (ok : result a = some next) {env outputs : EvalEnv} {after : LedgerState}
    (decoded : reconstruct t.callee.args t.callee.streams = some env)
    (ran : mintEntry.run t.callee.ctx env t.callee.state = .ok (outputs, after)) :
    after = next.callee := by
  have source := Option.some.inj (decoded.symm.trans (of_decide_eq_true bound))
  obtain ⟨_, _, _, _, _, minted⟩ := ConfidentialTokenMintPair.calls ok
  rw [t.context, t.state, source] at ran
  exact (Prod.mk.inj (Except.ok.inj (ran.symm.trans minted))).2

/-- The committed caller advances once. The exact callee outputs determine
the supply, pending ciphertext, new memo and epoch at the linked recipient. -/
structure Successor (t : Trace a) (next : Snapshot LedgerState LedgerState) : Prop where
  caller : ∃ count, a.start.caller.trees.lookup "issuanceCount" = some (countCell count) ∧
    count < 2 ^ 64 - 1 ∧ next.caller = successor a.start.caller count ∧
    next.caller.trees.lookup "issuanceCount" = some (countCell (count + 1))
  outputs : ∃ values, readOutputs t.callee.groups = some values ∧
    mintEntry.run a.ctx a.inputs.source a.start.callee = .ok (values, next.callee)
  amount : (t.callee.w.native "%v137").val =
    (t.callee.w.native "%input_oldSupply").val + a.req.value
  supply : next.callee.cells.lookup "totalSupply" =
    some (.uint uint128Max (t.callee.w.native "%v137").val)
  pending : mintPendingAt next.callee a.req.recipient = some (mintPendingCiphertext
    (next1 t.callee.w).1 (next1 t.callee.w).2 (next2 t.callee.w).1 (next2 t.callee.w).2)
  history : MintHistory next.callee a.req.recipient
    (some ([.native (memoPoint t.callee.w).1, .native (memoPoint t.callee.w).2,
      .native (t.callee.w.native "%v116").val] :: t.callee.memoHistory.getD []))
    (some (t.callee.w.native "%input_epoch").val)
  unchanged : MintAccountFrame a.req.recipient
    (supplyUpdatedState (mintInitial a.start.callee) (t.callee.w.native "%v137").val) next.callee

theorem committed_successor (t : Trace a) (linked : (frame t).linked = Bool.true)
    (bound : binds a.inputs t.callee.args t.callee.streams = Bool.true)
    (ok : result a = some next) : Successor t next := by
  obtain ⟨_, _, _, recipient, value, _⟩ := decoded_link_exact t linked
  obtain ⟨_, _, _, caller, _, _⟩ := ConfidentialTokenMintPair.calls ok
  obtain ⟨env, values, after, input, reported, ran, amount, supply, pending, history, unchanged⟩ :=
    ConfidentialTokenMintSoundness.native_to_source t.callee.verified
      (ConfidentialTokenMintProcessorLedger.parsed_program t.callee.verified t.callee.decoded)
      t.callee.sat t.callee.matched.account t.callee.matched.supplyCell
  have source := Option.some.inj (input.symm.trans (of_decide_eq_true bound))
  have same := same_result t bound ok input ran
  have address := t.callee.recipient.symm.trans recipient
  rw [same, t.context, source, t.state] at ran
  rw [same] at supply
  rw [address, same] at pending history unchanged
  rw [t.state] at unchanged
  rw [value] at amount
  exact ⟨(ConfidentialTokenMintCaller.run_success caller).2, ⟨values, reported, ran⟩, amount,
    supply, pending, history, unchanged⟩

theorem committed_of_streams (t : Trace a) (linked : (frame t).linked = Bool.true)
    (bounds : Bounds a.ctx a.inputs)
    (args : t.callee.args = a.inputs.arguments)
    (streams : t.callee.streams = a.inputs.streams t.callee.w)
    (ok : result a = some next) : Successor t next := by
  apply committed_successor t linked _ ok
  rw [args, streams]
  exact source_of_streams bounds t.callee.w

/-- A checked Impact execution, with its exact read log, ends at the encoding
of this committed token successor. The initial ledger encoding is supplied. -/
theorem committed_ledger (t : Trace a) (linked : (frame t).linked = Bool.true)
    (bound : binds a.inputs t.callee.args t.callee.streams = Bool.true)
    (ok : result a = some next) {before : Ledger} (encoded : encode a.start.callee = some before) :
    Successor t next ∧ ∃ plan after ops,
      ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree t.callee.impact) = .ok plan ∧
      encode next.callee = some after ∧
      ConfidentialTokenMintTranscript.instantiateTranscript a.ctx plan
        t.callee.args t.callee.streams t.callee.groups = some ops ∧
      execute before ops = some ⟨after, (ConfidentialTokenMintPlanEvaluation.trace t.callee.w.native).reads⟩ := by
  obtain ⟨plan, after, ops, _, _, _, decoded, input, _, ran, post, transcript, executed⟩ :=
    ConfidentialTokenMintProcessorLedger.checked_ledger_execution t.callee.verified
      t.callee.decoded t.callee.sat t.callee.matched (t.state.symm ▸ encoded)
  rw [same_result t bound ok input ran] at post
  rw [t.context] at transcript
  exact ⟨committed_successor t linked bound ok, plan, after, ops, decoded, post, transcript, executed⟩

end OpenZeppelinPort.ConfidentialTokenMintSuccessor
