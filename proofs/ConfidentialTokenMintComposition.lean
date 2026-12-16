import proofs.ConfidentialTokenMintCallerNative
import proofs.ConfidentialTokenMintNativeRelease

/-! A two-call projection of `runtime/src/assembly.rs::composition_parents`.
The checker accepts ordered public calls, checks unique commitments, resolves
the caller's only claim against the later call's address, entry hash and
communication commitment, rejects every unmatched or extra claim, and
rejects a child at the caller's address. The offer's decoded address and
serde/header authenticity remain trusted runtime boundary inputs. The mint
trace supplies the call's actual public commitment field, checked below. The
caller entrypoint identity is pinned to the source entry in this projection;
Rust offer decoding and its binding to these typed values remain outside Lean.
-/

namespace OpenZeppelinPort.ConfidentialTokenMintComposition

open Noctium Noctium.Verification NativeRelation
open Noctium.Backend.Impact
open OpenZeppelinPort.ConfidentialTokenMintCaller
open OpenZeppelinPort.ConfidentialTokenMintSupply (mintEntry)

structure PublicClaim where
  target : List Nat
  entryPointHash : List Nat
  communicationCommitment : Nat
  deriving DecidableEq, Repr

structure PublicCall where
  address : List Nat
  entryPointHash : List Nat
  communicationCommitment : Nat
  claims : List PublicClaim
  deriving DecidableEq, Repr

def publicClaim (claim : Claim) : PublicClaim :=
  ⟨claim.target, claim.selector, claim.commitment⟩

/-- The runtime projection for exactly two ordered calls. Independent calls
have no parent edges. A single claim from the first call may select only the
second call. The fixed two-call input makes `some 0` the later child's parent.
-/
def compositionParentsTwo (first second : PublicCall) :
    Option (List (Option Nat)) :=
  if first.communicationCommitment = second.communicationCommitment then none
  else if first.claims = [] ∧ second.claims = [] then
    some [none, none]
  else if first.claims =
      [⟨second.address, second.entryPointHash, second.communicationCommitment⟩] ∧
      second.claims = [] ∧ first.address ≠ second.address then
    some [none, some 0]
  else none

theorem compositionParentsTwo_rejects_duplicate_commitment
    (first second : PublicCall)
    (duplicate : first.communicationCommitment = second.communicationCommitment) :
    compositionParentsTwo first second = none := by
  simp [compositionParentsTwo, duplicate]

theorem compositionParentsTwo_success_matches
    (first second : PublicCall)
    (accepted : compositionParentsTwo first second = some [none, some 0]) :
    first.communicationCommitment ≠ second.communicationCommitment ∧
    first.claims =
      [⟨second.address, second.entryPointHash, second.communicationCommitment⟩] ∧
    second.claims = [] ∧ first.address ≠ second.address := by
  unfold compositionParentsTwo at accepted
  by_cases duplicate : first.communicationCommitment = second.communicationCommitment
  · simp [duplicate] at accepted
  · simp [duplicate] at accepted
    by_cases independent : first.claims = [] ∧ second.claims = []
    · simp [independent] at accepted
    · simp [independent] at accepted
      by_cases linked :
          first.claims =
            [⟨second.address, second.entryPointHash, second.communicationCommitment⟩] ∧
          second.claims = [] ∧ first.address ≠ second.address
      · simp [linked] at accepted
        exact ⟨duplicate, linked.1, linked.2.1, linked.2.2⟩
      · simp [linked] at accepted

theorem compositionParentsTwo_linked_iff
    (first second : PublicCall) :
    compositionParentsTwo first second = some [none, some 0] ↔
      first.communicationCommitment ≠ second.communicationCommitment ∧
      first.claims =
        [⟨second.address, second.entryPointHash, second.communicationCommitment⟩] ∧
      second.claims = [] ∧ first.address ≠ second.address := by
  constructor
  · exact compositionParentsTwo_success_matches first second
  · rintro ⟨unique, callerClaims, calleeClaims, distinctAddresses⟩
    simp [compositionParentsTwo, unique, callerClaims, calleeClaims,
      distinctAddresses]

theorem compositionParentsTwo_rejects_later_claim
    (first second : PublicCall)
    (unique : first.communicationCommitment ≠ second.communicationCommitment)
    (laterHasClaim : second.claims ≠ []) :
    compositionParentsTwo first second = none := by
  simp [compositionParentsTwo, unique, laterHasClaim]

theorem compositionParentsTwo_rejects_extra_claim
    (first second : PublicCall)
    (unique : first.communicationCommitment ≠ second.communicationCommitment)
    (firstHasClaims : first.claims ≠ [])
    (notOneExpectedClaim : first.claims ≠
      [⟨second.address, second.entryPointHash, second.communicationCommitment⟩])
    (secondNoClaims : second.claims = []) :
    compositionParentsTwo first second = none := by
  simp [compositionParentsTwo, unique, firstHasClaims, notOneExpectedClaim,
    secondNoClaims]

theorem compositionParentsTwo_rejects_reentry
    (first second : PublicCall)
    (unique : first.communicationCommitment ≠ second.communicationCommitment)
    (callerClaims : first.claims =
      [⟨second.address, second.entryPointHash, second.communicationCommitment⟩])
    (calleeNoClaims : second.claims = [])
    (sameAddress : first.address = second.address) :
    compositionParentsTwo first second = none := by
  simp [compositionParentsTwo, unique, callerClaims, calleeNoClaims, sameAddress]

theorem compositionParentsTwo_rejects_reversed_child
    (caller callee : PublicCall)
    (unique : caller.communicationCommitment ≠ callee.communicationCommitment)
    (callerClaims : caller.claims =
      [⟨callee.address, callee.entryPointHash, callee.communicationCommitment⟩])
    (calleeNoClaims : callee.claims = []) :
    compositionParentsTwo callee caller = none := by
  have callerHasClaim : caller.claims ≠ [] := by
    rw [callerClaims]
    simp
  simp [compositionParentsTwo, Ne.symm unique, callerHasClaim, calleeNoClaims]

private def controlClaim : PublicClaim := ⟨[2], [22], 7⟩
private def controlCaller : PublicCall := ⟨[1], [11], 5, [controlClaim]⟩
private def controlCallee : PublicCall := ⟨[2], [22], 7, []⟩

example : compositionParentsTwo controlCaller controlCallee = some [none, some 0] := by
  decide

example : compositionParentsTwo
    {controlCaller with claims := [{controlClaim with target := [3]}]}
    controlCallee = none := by decide

example : compositionParentsTwo
    {controlCaller with claims := [{controlClaim with entryPointHash := [23]}]}
    controlCallee = none := by decide

example : compositionParentsTwo
    {controlCaller with claims := [{controlClaim with communicationCommitment := 8}]}
    controlCallee = none := by decide

example : compositionParentsTwo
    {controlCaller with claims := [controlClaim, controlClaim]}
    controlCallee = none := by decide

example : compositionParentsTwo controlCallee controlCaller = none := by decide

example : compositionParentsTwo
    {controlCaller with communicationCommitment := 7} controlCallee = none := by decide

example : compositionParentsTwo {controlCaller with claims := []}
    {controlCallee with claims := []} = some [none, none] := by decide

structure Attempt where
  ctx : EvalContext
  req : Request
  target : List Nat
  digest : Nat
  valid : Valid ctx req target digest
  callerAddress : List Nat
  callerCommunicationCommitment : Nat
  /-- This is the address from the decoded native offer header. `NativeTrace`
  does not carry a contract address, so the offer/address binding is a trusted
  runtime input to this Lean projection. -/
  calleeAddress : List Nat
  /-- The entry hash from the decoded native offer header. Its binding to the
  checked Rust execution is a trusted boundary input. The composition checker
  must still match the source selector to this value. -/
  calleeEntryPointHash : List Nat
  callee : OpenZeppelinPort.ConfidentialTokenMintNativeRelease.NativeTrace

def sourceClaim (attempt : Attempt) : Claim :=
  ⟨attempt.target, mintSelector, attempt.digest⟩

theorem source_claim_is_evaluated (attempt : Attempt) :
    evaluateClaim attempt.ctx
      (bindings attempt.req attempt.target) claimEffect =
        .ok (sourceClaim attempt) := by
  simpa [sourceClaim] using
    OpenZeppelinPort.ConfidentialTokenMintCallerNative.source_claim_prepared_visible_tuple
      attempt.valid

/-- The caller entry's source claim survives lowering at operation row 3 and
appears in the production native operation JSON. -/
theorem production_wrapper_emits_source_claim_row {plan relation}
    (accepted : Backend.Zkir.lowerPrunedEntrypoint OpenZeppelinPort.TokenMinter.state
      (Passes.pruneEntrypoint callerEntry) = .ok (plan, relation)) :
    plan.operations[3]? =
      some (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment) ∧
    (((Compiler.nativeOperationsJson plan).getArr?.toOption.getD #[])[3]!) =
      Compiler.nativeOperationJson none
        (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment) := by
  have planEq :=
    OpenZeppelinPort.ConfidentialTokenMintCallerNative.accepted_production_wrapper_plan_is_compiler_plan
      accepted
  constructor
  · rw [planEq]
    simpa [commitment] using
      OpenZeppelinPort.ConfidentialTokenMintCallerNative.caller_plan_claim_operation
  · rw [planEq]
    simpa [commitment] using
      OpenZeppelinPort.ConfidentialTokenMintCallerNative.compiler_native_operations_claim_row

theorem caller_selector_is_mint_entry_hash :
    mintSelector = EntryPointHash.hash mintEntry.name :=
  selector_exact

def sourcePublicCall (attempt : Attempt) : PublicCall :=
  ⟨attempt.callerAddress,
    EntryPointHash.hash callerEntry.name,
    attempt.callerCommunicationCommitment,
    [publicClaim (sourceClaim attempt)]⟩

/-- Select the communication commitment from the trace's actual public-input
tape. The NativeTrace theorem proves this field is the checked preimage value.
-/
def publicCommunicationCommitment
    (trace : OpenZeppelinPort.ConfidentialTokenMintNativeRelease.NativeTrace) :
    NativeRelation.Scalar :=
  trace.rustFinal.pis[1]?.getD zero

theorem checked_public_communication_commitment
    (trace : OpenZeppelinPort.ConfidentialTokenMintNativeRelease.NativeTrace) :
    trace.rustFinal.pis[1]? = some trace.preimage.communicationCommitment := by
  have fields :=
    OpenZeppelinPort.ConfidentialTokenMintNativeRelease.checked_fields_exact trace
  calc
    trace.rustFinal.pis[1]? = trace.checkedOutput.1[1]? := by rw [fields.1]
    _ = ([trace.preimage.binding, trace.preimage.communicationCommitment] ++
          trace.groups.flatten)[1]? := by rw [fields.2.2.1]
    _ = some trace.preimage.communicationCommitment := by rfl

theorem public_communication_commitment_is_checked
    (trace : OpenZeppelinPort.ConfidentialTokenMintNativeRelease.NativeTrace) :
    publicCommunicationCommitment trace = trace.preimage.communicationCommitment := by
  simp [publicCommunicationCommitment, checked_public_communication_commitment trace]

def calleePublicCall (attempt : Attempt) : PublicCall :=
  ⟨attempt.calleeAddress,
    attempt.calleeEntryPointHash,
    (publicCommunicationCommitment attempt.callee).val,
    []⟩

theorem successful_composition_binds_source_claim
    (attempt : Attempt)
    (accepted : compositionParentsTwo (sourcePublicCall attempt)
      (calleePublicCall attempt) = some [none, some 0]) :
    evaluateClaim attempt.ctx (bindings attempt.req attempt.target) claimEffect =
      .ok (sourceClaim attempt) ∧
    attempt.target = attempt.calleeAddress ∧
    mintSelector = attempt.calleeEntryPointHash ∧
    attempt.calleeEntryPointHash = EntryPointHash.hash mintEntry.name ∧
    attempt.digest = attempt.callee.preimage.communicationCommitment.val ∧
    (∀ plan relation, Backend.Zkir.lowerPrunedEntrypoint OpenZeppelinPort.TokenMinter.state
        (Passes.pruneEntrypoint callerEntry) = .ok (plan, relation) →
      plan.operations[3]? =
        some (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment) ∧
      (((Compiler.nativeOperationsJson plan).getArr?.toOption.getD #[])[3]!) =
        Compiler.nativeOperationJson none
          (.claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment)) := by
  have matched :=
    (compositionParentsTwo_success_matches _ _ accepted).2.1
  simp only [sourcePublicCall, calleePublicCall, sourceClaim, publicClaim,
    List.cons.injEq, PublicClaim.mk.injEq, and_true] at matched
  rcases matched with ⟨targetEq, selectorEq, commitmentEq⟩
  refine ⟨source_claim_is_evaluated attempt, targetEq,
    selectorEq, ?_, ?_, ?_⟩
  · exact selectorEq.symm.trans caller_selector_is_mint_entry_hash
  · rw [public_communication_commitment_is_checked attempt.callee] at commitmentEq
    exact commitmentEq
  · intro plan relation acceptedWrapper
    exact production_wrapper_emits_source_claim_row acceptedWrapper

structure SelectedObservation where
  parents : List (Option Nat)
  callerClaim : Claim
  /-- The serialized communication commitment at public-input position 1. -/
  publicCommitment : Option NativeRelation.Scalar
  calleeRelease : _root_.Bool × Option
    OpenZeppelinPort.ConfidentialTokenMintRelease.Release
  deriving DecidableEq

def selectedObservation (attempt : Attempt) : Option SelectedObservation := do
  let parents ← compositionParentsTwo (sourcePublicCall attempt)
    (calleePublicCall attempt)
  pure ⟨parents, sourceClaim attempt, attempt.callee.rustFinal.pis[1]?,
    OpenZeppelinPort.ConfidentialTokenMintNativeRelease.observeAccepted attempt.callee⟩

theorem accepted_selected_observation
    (attempt : Attempt)
    (accepted : compositionParentsTwo (sourcePublicCall attempt)
      (calleePublicCall attempt) = some [none, some 0]) :
    selectedObservation attempt = some ⟨[none, some 0], sourceClaim attempt,
      some attempt.callee.preimage.communicationCommitment,
      (_root_.Bool.true, some (OpenZeppelinPort.ConfidentialTokenMintRelease.release
        attempt.callee.state attempt.callee.address))⟩ := by
  simp [selectedObservation, accepted, checked_public_communication_commitment,
    OpenZeppelinPort.ConfidentialTokenMintNativeRelease.accepted_observe_exact]

/-- This two-run result compares exactly the selected public claim, the
checked public commitment field and the authorized mint release. It assumes
equality only for values selected by that observation. It does not identify
private inputs, witnesses, proof bytes or hidden ledger fields from a digest.
-/
theorem two_run_selected_observation
    (left right : Attempt)
    (leftAccepted : compositionParentsTwo (sourcePublicCall left)
      (calleePublicCall left) = some [none, some 0])
    (rightAccepted : compositionParentsTwo (sourcePublicCall right)
      (calleePublicCall right) = some [none, some 0])
    (sameTarget : left.target = right.target)
    (sameDigest : left.digest = right.digest)
    (sameRelease :
      OpenZeppelinPort.ConfidentialTokenMintRelease.release
        left.callee.state left.callee.address =
      OpenZeppelinPort.ConfidentialTokenMintRelease.release
        right.callee.state right.callee.address) :
    selectedObservation left = selectedObservation right := by
  rw [accepted_selected_observation left leftAccepted,
    accepted_selected_observation right rightAccepted]
  have leftBound := successful_composition_binds_source_claim left leftAccepted
  have rightBound := successful_composition_binds_source_claim right rightAccepted
  have sameCommitmentValues :
      left.callee.preimage.communicationCommitment.val =
        right.callee.preimage.communicationCommitment.val := by
    rw [← leftBound.2.2.2.2.1, ← rightBound.2.2.2.2.1, sameDigest]
  have sameCommitment :
      left.callee.preimage.communicationCommitment =
        right.callee.preimage.communicationCommitment :=
    Fin.ext sameCommitmentValues
  rw [sameCommitment]
  simp [sourceClaim, sameTarget, sameDigest, sameRelease]

end OpenZeppelinPort.ConfidentialTokenMintComposition
