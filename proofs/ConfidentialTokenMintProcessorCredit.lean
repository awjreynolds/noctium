import proofs.ConfidentialTokenMintProcessorPair
import proofs.ConfidentialTokenMintProcessorLedger

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorCredit

open Noctium Noctium.Verification NativeRelation AtomicPair
open ConfidentialTokenMintSupply
open ConfidentialTokenMintRelation (MintProgram decode)
open ConfidentialTokenMintProcessorTyped (TypedState observe)
open ConfidentialTokenMintProcessorWhole (runFinished checkedArtifact)
open ConfidentialTokenMintProcessorSound (Admission checked_run_satisfies)
open ConfidentialTokenMintProcessorOperation (checked_processor_credits_recipient)
open ConfidentialTokenMintProcessorLedger (parsed_program checked_ledger_execution)
open ConfidentialTokenMintProcessorPair (recovered agreed_inputs commit_once)
open ConfidentialTokenMintCompleteness (Matched)
open ConfidentialTokenMintNativeMemo (readOutputs)
open ConfidentialTokenMintSourceInputs (reconstruct)
open ConfidentialTokenMintTranscript (instantiateTranscript)
open ConfidentialTokenMintPlanEvaluation (trace)
open ConfidentialTokenMintImpactMachine (Ledger encode execute)
open ConfidentialTokenMintCaller (Request Valid countCell successor)
open ConfidentialTokenMintPair (Intent pair agrees)

/-- The checked bytes and the successful typed run share one decoded
program. No output assignment, satisfying witness or ledger run is assumed. -/
structure Accepted (ctx : EvalContext) (zkir impact : ArtifactBytes.Bytes)
    (p : MintProgram) (initial final : TypedState)
    (args : List Scalar) (streams : InputStreams) (active : List Scalar) : Prop where
  verified : ConfidentialTokenMintSoundness.check zkir impact = Bool.true
  checked : checkedArtifact zkir = Bool.true
  decoded : decode (ArtifactBytes.tree zkir) = .ok p
  admitted : Admission p initial args streams active
  ran : runFinished ctx initial p.rows = some final

variable {G : Type} {ctx : EvalContext} {zkir impact : ArtifactBytes.Bytes}
  {p : MintProgram} {initial final : TypedState} {args active : List Scalar}
  {streams : InputStreams} {intent : Intent} {req : Request} {digest : Nat}
  {s : Snapshot LedgerState LedgerState} {id : IntentId} {count : Nat}
  {ms : Option (List (List Value))} {old : Option Nat} {before : Ledger}

/-- The account key, old balance and matching secret are independent of the
new ciphertext. Membership flags must agree with the opening snapshot. -/
structure Account (model : MintJubjubModel ctx G) (state : LedgerState)
    (final : TypedState) (ms : Option (List (List Value))) (old : Option Nat)
    (oldAmount secret : Nat) (before : Ledger) : Prop where
  matched : Matched state (observe final) ms old
  encoded : encode state = some before
  bound : ((observe final).native "%input_oldSupply").val ≤ uint128Max
  key : model.point
    (((observe final).native "%input_recipientKey_x").val,
     ((observe final).native "%input_recipientKey_y").val) = model.encode secret
  prior : model.decrypt secret
    (((observe final).native "%input_previousPending_c1x").val,
     ((observe final).native "%input_previousPending_c1y").val)
    (((observe final).native "%input_previousPending_c2x").val,
     ((observe final).native "%input_previousPending_c2y").val) = model.encode oldAmount
  covered : oldAmount ≤ ((observe final).native "%input_oldSupply").val

/-- Host assumptions include the route, order, private input agreement,
fresh intent identifier and initial count. -/
structure Linked (ctx : EvalContext) (intent : Intent) (req : Request) (digest : Nat)
    (final : TypedState) (streams : InputStreams) (s : Snapshot LedgerState LedgerState)
    (id : IntentId) (count : Nat) : Prop where
  fresh : id ∉ s.spent
  valid : Valid ctx req intent.token.address digest
  same : agrees intent req (recovered final streams) = Bool.true
  nonzero : intent.opening ≠ 0
  route : s.caller.cells.lookup "route" = some (.bytes 32 intent.token.address)
  stored : s.caller.trees.lookup "issuanceCount" = some (countCell count)
  room : count < 2 ^ 64 - 1

/-- One source successor serves as the callee of the atomic pair and
encodes the post-state of the operations instantiated from the Impact plan. -/
def Transition (model : MintJubjubModel ctx G) (impact : ArtifactBytes.Bytes)
    (final : TypedState) (args : List Scalar) (streams : InputStreams)
    (intent : Intent) (req : Request) (s : Snapshot LedgerState LedgerState)
    (id : IntentId) (count oldAmount secret : Nat) (before : Ledger) : Prop :=
  let i := recovered final streams
  let supply := ((observe final).native "%input_oldSupply").val
  let calls := pair ctx intent req i
  ∃ plan after ops outputs next next1 next2,
    ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan ∧
    reconstruct args streams = some i.source ∧
    readOutputs final.scalar.groups = some outputs ∧
    mintEntry.run ctx i.source s.callee = .ok (outputs, next) ∧
    encode next = some after ∧
    instantiateTranscript ctx plan args streams final.scalar.groups = some ops ∧
    execute before ops = some ⟨after, (trace (observe final).native).reads⟩ ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply + req.value)) ∧
    mintPendingAt next req.recipient =
      some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
    model.decrypt secret next1 next2 = model.encode (oldAmount + req.value) ∧
    oldAmount + req.value ≤ supply + req.value ∧ supply + req.value ≤ uint128Max ∧
    (∀ candidate, candidate ≤ uint128Max →
      model.decrypt secret next1 next2 = model.encode candidate →
      candidate = oldAmount + req.value) ∧
    let result : Snapshot LedgerState LedgerState := ⟨successor s.caller count, next, id :: s.spent⟩
    commit calls id Bool.true s = some result ∧
    result.caller.trees.lookup "issuanceCount" = some (countCell (count + 1)) ∧
    (∀ decision, settle calls id decision result = result) ∧
    settle calls id Bool.false s = s

theorem accepted_transition (model : MintJubjubModel ctx G) (hash : Hash)
    {oldAmount secret : Nat}
    (run : Accepted ctx zkir impact p initial final args streams active)
    (account : Account model s.callee final ms old oldAmount secret before)
    (link : Linked ctx intent req digest final streams s id count) :
    Transition model impact final args streams intent req s id count oldAmount secret before := by
  have parsed := parsed_program run.verified run.decoded
  have modulus := link.valid.modulus
  obtain ⟨_, _, _, sat, _, _⟩ := checked_run_satisfies p ctx hash initial final args streams active
    run.checked run.decoded modulus run.admitted run.ran
  obtain ⟨plan, after, ops, env, outputs, next, planOk, src, out, minted, post, transcript, executed⟩ :=
    checked_ledger_execution run.verified run.decoded sat account.matched account.encoded
  obtain ⟨_, _, _, a, b, envEq, outEq, mintedEq, supply, pending, opened, covered, bound, _, unique⟩ :=
    checked_processor_credits_recipient (hash := hash) model run.verified run.checked parsed
      run.decoded modulus run.admitted run.ran account.matched.account account.matched.supplyCell
      account.bound oldAmount secret account.key account.prior account.covered
  cases Option.some.inj (src.symm.trans envEq)
  cases Option.some.inj (out.symm.trans outEq)
  cases Except.ok.inj (minted.symm.trans mintedEq)
  have gates := run.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  have inputs := (ConfidentialTokenMintSourceInputs.checked_inputs gates.1.1.1 run.decoded sat).1
  have recoveredEnv : env = (recovered final streams).source := Option.some.inj (src.symm.trans inputs)
  subst env
  obtain ⟨_, address, amount⟩ := agreed_inputs link.same
  refine ⟨plan, after, ops, outputs, next, a, b, planOk, src, out, minted, post, transcript, executed,
    ?_, ?_, ?_, ?_, ?_, ?_, commit_once link.fresh link.valid link.same link.route link.stored
      link.room minted⟩
  · rw [amount]; exact supply
  · rw [address]; exact pending
  · rw [amount]; exact opened
  · rw [amount]; exact covered
  · rw [amount]; exact bound
  · rw [amount]; exact unique

end OpenZeppelinPort.ConfidentialTokenMintProcessorCredit
