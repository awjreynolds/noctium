import proofs.EligibilityEscrowPayoutBridge
import proofs.EligibilityEscrowObserver

namespace Noctium.EligibilityEscrowCommittedComparison

open Verification NativeRelation EligibilityEscrowPair EligibilityEscrowPayoutBridge
open EligibilityEscrowObserver
open EligibilityEscrowAuthenticated
open EligibilityEscrowCompositionProof (attempt)

structure CommittedTrace (ctx : EvalContext) (hash : Hash) (artifacts : Artifacts)
    (state : State) (items : List Submission) (publish : Submission → Fields)
    (winner : Submission) where
  positive : 0 < state.locked.val
  bound : state.locked.val < 2 ^ 64
  agree : ∀ item ∈ items, Agreement ctx hash item.1
  first : items.find? (qualifies hash state) = some winner
  report : Report ctx hash artifacts state winner.1 (publish winner)

variable {ctx : EvalContext} {hash : Hash} {artifacts : Artifacts}
  {s t : State} {items other : List Submission} {publish publish' : Submission → Fields}
  {winner winner' : Submission}

theorem CommittedTrace.run (trace : CommittedTrace ctx hash artifacts s items publish winner) :
    executeAll ctx items s.before = ([winner], s.after winner.1) := by
  rw [first_qualified artifacts s trace.positive trace.bound items trace.agree, trace.first]

theorem CommittedTrace.commit (trace : CommittedTrace ctx hash artifacts s items publish winner) :
    attempt (submit ctx winner.1 winner.2) s.before = (Bool.true, s.after winner.1) := by
  have eligible := (qualifies_iff artifacts hash s winner).mp (List.find?_some trace.first)
  rw [funded_iff artifacts trace.report.agreement s trace.positive trace.bound winner.2, ite_eq_left eligible]

theorem CommittedTrace.standalone
    (trace : CommittedTrace ctx hash artifacts s items publish winner) :
    standaloneCall ctx s winner.1 = .ok ([], standaloneAfter s winner.1) ∧
    s.registered = winner.1.beneficiary ∧ s.used = Bool.false ∧
    winner.2 = linkedChild s winner.1 hash :=
  (pair_commits_iff_standalone_and_linked artifacts s winner.1 trace.report.agreement
    trace.positive trace.bound winner.2).mp trace.commit

private theorem payout_eq_iff (left : State) (right : State) (q r : Request) :
    payoutCells (left.after q).2 = payoutCells (right.after r).2 ↔
      left.locked = right.locked ∧ q.beneficiary = r.beneficiary := by
  change (some 0, some left.locked.val, some q.beneficiary.val) =
    (some 0, some right.locked.val, some r.beneficiary.val) ↔ _
  simp [Fin.ext_iff]

/-- The shared payout projection sees amount and recipient. The successful
standalone source result additionally retains its registration tag. -/
theorem standalone_eq_iff
    (left : CommittedTrace ctx hash artifacts s items publish winner)
    (right : CommittedTrace ctx hash artifacts t other publish' winner') :
    standaloneCall ctx s winner.1 = standaloneCall ctx t winner'.1 ↔
      payoutCells (s.after winner.1).2 = payoutCells (t.after winner'.1).2 ∧
      s.registeredTag = t.registeredTag := by
  rw [left.standalone.1, right.standalone.1]
  constructor
  · intro equal
    have stateEq := congrArg Prod.snd (Except.ok.inj equal)
    have paid := congrArg payoutCells stateEq
    rw [← payout_projection s winner.1, ← payout_projection t winner'.1] at paid
    have tag := congrArg (fun state : LedgerState => state.cells.lookup "eligibilityTag") stateEq
    change some (Value.native s.registeredTag.val) = some (Value.native t.registeredTag.val) at tag
    exact ⟨paid, Fin.ext (Value.native.inj (Option.some.inj tag))⟩
  · rintro ⟨paid, tag⟩
    obtain ⟨amount, beneficiary⟩ := (payout_eq_iff s t winner.1 winner'.1).mp paid
    simp [standaloneAfter, amount, beneficiary, tag]

/-- Both pair ledgers additionally retain the authenticated registry address.
On committed traces both used flags become true and registered beneficiaries
agree with the paid recipients. -/
theorem owner_ledgers_eq_iff
    (left : CommittedTrace ctx hash artifacts s items publish winner)
    (right : CommittedTrace ctx hash artifacts t other publish' winner') :
    s.after winner.1 = t.after winner'.1 ↔
      standaloneCall ctx s winner.1 = standaloneCall ctx t winner'.1 ∧
      s.address.bytes = t.address.bytes := by
  rw [standalone_eq_iff left right]
  constructor
  · intro equal
    have paid := congrArg (payoutCells ∘ Prod.snd) equal
    have tag := congrArg (fun state : Owners => state.1.cells.lookup "eligibilityTag") equal
    have address := congrArg (fun state : Owners => state.2.cells.lookup "registry") equal
    change some (Value.native s.registeredTag.val) = some (Value.native t.registeredTag.val) at tag
    change some (Value.bytes 32 s.address.bytes) = some (Value.bytes 32 t.address.bytes) at address
    exact ⟨⟨paid, Fin.ext (Value.native.inj (Option.some.inj tag))⟩,
      (Value.bytes.inj (Option.some.inj address)).2⟩
  · rintro ⟨⟨paid, tag⟩, address⟩
    obtain ⟨amount, beneficiary⟩ := (payout_eq_iff s t winner.1 winner'.1).mp paid
    have registered := left.standalone.2.1.trans (beneficiary.trans right.standalone.2.1.symm)
    simp [State.after, registered, tag, beneficiary, address, amount]

private theorem address_eq {a b : EscrowVaultAddress.Address}
    (bytes : a.bytes = b.bytes) : a = b := by
  cases a
  cases b
  simp_all

private theorem reconstruct_eq
    (left : CommittedTrace ctx hash artifacts s items publish winner)
    (right : CommittedTrace ctx hash artifacts t other publish' winner')
    (standaloneEq : standaloneCall ctx s winner.1 = standaloneCall ctx t winner'.1)
    (registryAddressEq : s.address.bytes = t.address.bytes)
    (headerEq : extract (publish winner) = extract (publish' winner')) :
    publish winner = publish' winner' := by
  obtain ⟨paid, tag⟩ := (standalone_eq_iff left right).mp standaloneEq
  obtain ⟨amount, beneficiary⟩ := (payout_eq_iff s t winner.1 winner'.1).mp paid
  have registered := left.standalone.2.1.trans (beneficiary.trans right.standalone.2.1.symm)
  have fresh := left.standalone.2.2.1.trans right.standalone.2.2.1.symm
  have expansion : expand s = expand t := by
    funext heads
    unfold expand
    rw [address_eq registryAddressEq, registered, tag, fresh, amount]
  have seen := reconstruct left.report
  rw [headerEq, expansion, reconstruct right.report] at seen
  exact (Option.some.inj seen).symm

/-- Each finite trace has a qualifying first commit and a linked statement
report for it. For the complete committed observations, the standalone
outcomes must agree, the vault must retain the same registry address,
and both binding fields and both communication digests must match.
No comparison of proof bytes, receipts, or private witness values follows. -/
theorem committed_observations_eq_iff
    (left : CommittedTrace ctx hash artifacts s items publish winner)
    (right : CommittedTrace ctx hash artifacts t other publish' winner') :
    observe ctx s items publish = observe ctx t other publish' ↔
      standaloneCall ctx s winner.1 = standaloneCall ctx t winner'.1 ∧
      s.address.bytes = t.address.bytes ∧ extract (publish winner) = extract (publish' winner') := by
  unfold observe
  rw [left.run, right.run]
  change ([publish winner], s.after winner.1) = ([publish' winner'], t.after winner'.1) ↔ _
  constructor
  · intro equal
    obtain ⟨standaloneEq, address⟩ := (owner_ledgers_eq_iff left right).mp (congrArg Prod.snd equal)
    have fields := List.cons.inj (congrArg Prod.fst equal) |>.1
    exact ⟨standaloneEq, address, congrArg extract fields⟩
  · rintro ⟨standaloneEq, address, headerEq⟩
    have ledgers := (owner_ledgers_eq_iff left right).mpr ⟨standaloneEq, address⟩
    have fields := reconstruct_eq left right standaloneEq address headerEq
    rw [ledgers, fields]

private def fixtureHash : Hash := fun words => scalar ((words.map Fin.val).sum)

private def fixtureContext : EvalContext :=
  { modulus := Field.modulus
    poseidon2 := fun d c b => .ok (scalar (d + c + b)).val
    transientHash := fun words => .ok (scalar words.sum).val }

private theorem fixtureAgreement (q : Request) : Agreement fixtureContext fixtureHash q := by
  exact ⟨⟨rfl, fun d c b => by simp [fixtureContext, fixtureHash, Nat.add_comm, Nat.add_left_comm]⟩,
    rfl, rfl, rfl⟩

private def fixtureState : State :=
  ⟨⟨List.replicate 32 0, by simp, by simp⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def fixtureSubmission (opening : Nat) : Submission :=
  let request : Request := ⟨scalar opening, scalar 7, scalar 33, scalar 9⟩
  (request, linkedChild fixtureState request fixtureHash)

private theorem fixture_qualified (opening : Nat) :
    qualifies fixtureHash fixtureState (fixtureSubmission opening) = Bool.true := by
  unfold qualifies fixtureSubmission
  simp only [decide_eq_true_eq]
  exact ⟨by decide, rfl, rfl, rfl, by decide, by decide, trivial⟩

private theorem fixture_run (artifacts : Artifacts) (opening : Nat) :
    executeAll fixtureContext [fixtureSubmission opening] fixtureState.before =
      ([fixtureSubmission opening], fixtureState.after (fixtureSubmission opening).1) := by
  rw [first_qualified artifacts fixtureState (by decide) (by decide) _
    (fun item _ => fixtureAgreement item.1)]
  simp [fixture_qualified]

/-- Both singleton traces execute a real source commit under the bounded sum
oracle. Changing the opening preserves the standalone payout and both owner
ledgers yet changes the linked child commitment from 51 to 52. This control
does not assume hash injectivity or produce verified statement previews. -/
theorem changed_opening_separates_child_commitments (artifacts : Artifacts) :
    let left := fixtureSubmission 11
    let right := fixtureSubmission 12
    let entered := fixtureState.before
    let ledgers := fixtureState.after left.1
    executeAll fixtureContext [left] entered = ([left], ledgers) ∧
    executeAll fixtureContext [right] entered = ([right], ledgers) ∧
    standaloneCall fixtureContext fixtureState left.1 =
      standaloneCall fixtureContext fixtureState right.1 ∧
    left.2.commitment = 51 ∧ right.2.commitment = 52 := by
  dsimp
  exact ⟨fixture_run artifacts 11, fixture_run artifacts 12, rfl, rfl, rfl⟩

section ReportControls

open EligibilityEscrowHeaders ImpactCallPreview ImpactNoopPreview

private def fixtureVaultAddress : EscrowVaultAddress.Address :=
  ⟨List.replicate 32 1, by simp, by simp⟩

private def fixtureCall (address : UInt8) (entryName : String) (groups : List (List Scalar)) : Call :=
  ⟨⟨0, 0⟩, ⟨ByteArray.mk (Array.replicate 32 address), entryName.toUTF8,
    some ⟨0, 0, 0, ByteArray.empty⟩, none, ByteArray.mk (Array.replicate 32 0)⟩,
    ⟨some ⟨groups, 0⟩, none⟩⟩

private def fixtureAfter (groups : List (List Scalar)) : CallTranscripts (PreviewEntry (List Scalar)) :=
  ⟨some ⟨groups.map PreviewEntry.active, 0⟩, none⟩

private def fixtureSerialized (call : Call) (groups : List (List Scalar)) :
    ImpactBindingInput.SerializedInputs :=
  (ImpactPreviewBinding.serialize call.metadata (fixtureAfter groups)).getD
    ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty, none, none, ByteArray.empty, ByteArray.empty⟩

private def fixtureVaultGroups (opening : Nat) : List (List Scalar) :=
  EscrowVaultExecution.transcript (EscrowVaultAddress.high fixtureState.address)
    (EscrowVaultAddress.low fixtureState.address) EscrowVaultSelector.low
    (fixtureHash [scalar opening, scalar 7, scalar 33]) (scalar 42) zero (scalar 7)

private def fixtureRegistryGroups : List (List Scalar) :=
  NativeState.groups (EligibilityRegistryImpact.operations (scalar 7) (scalar 33) Bool.false)

private def fixtureVaultCall (opening : Nat) : Call :=
  fixtureCall 1 "release" (fixtureVaultGroups opening)

private def fixtureRegistryCall : Call :=
  fixtureCall 0 "authorize" fixtureRegistryGroups

private def fixtureVaultPreview (opening : Nat) :
    Preview (fixtureVaultCall opening) (fixtureVaultGroups opening) :=
  ⟨fixtureAfter (fixtureVaultGroups opening),
    fixtureSerialized (fixtureVaultCall opening) (fixtureVaultGroups opening), rfl, rfl, rfl⟩

private def fixtureRegistryPreview : Preview fixtureRegistryCall fixtureRegistryGroups :=
  ⟨fixtureAfter fixtureRegistryGroups, fixtureSerialized fixtureRegistryCall fixtureRegistryGroups, rfl, rfl, rfl⟩

private def fixtureFields (opening : Nat) : Fields :=
  ((linked fixtureContext (fixtureSubmission opening).1 fixtureState fixtureVaultAddress one
    (fixtureVaultCall opening) fixtureRegistryCall).getD ([], []))

private theorem fixture_report (artifacts : Artifacts) (opening : Nat)
    (nonzero : scalar opening ≠ zero) :
    Nonempty (Report fixtureContext fixtureHash artifacts fixtureState (fixtureSubmission opening).1
      (fixtureFields opening)) ∧
    (extract (fixtureFields opening)).map Headers.registryDigest =
      some (fixtureHash [scalar opening, scalar 7, scalar 33]) := by
  let request := (fixtureSubmission opening).1
  have agreement := fixtureAgreement request
  obtain ⟨evidence, verified⟩ := (verified_iff artifacts fixtureHash request fixtureState).mpr
    ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
  have registryGroups := (native_successors agreement verified).2.2.2.2.2.2.transcript
  have registryEq : evidence.groups = fixtureRegistryGroups := registryGroups
  obtain ⟨_, selector, digest, funded, previous, recipient, _⟩ :=
    (EscrowVaultOperation.preservation artifacts.vaultChecked fixtureHash _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      verified.release
  have vaultEq : payout fixtureState evidence = fixtureVaultGroups opening := by
    unfold payout
    rw [selector, digest, funded, previous, recipient]
    rfl
  have v := fixtureVaultPreview opening
  have r := fixtureRegistryPreview
  rw [← vaultEq] at v
  rw [← registryEq] at r
  have identities : Identities (fixtureVaultCall opening) fixtureRegistryCall fixtureState fixtureVaultAddress :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have reconstructed :=
    linked_statements agreement verified identities v r one one (by decide) nonzero rfl
  have observed : linked fixtureContext request fixtureState fixtureVaultAddress one
      (fixtureVaultCall opening) fixtureRegistryCall = some (fixtureFields opening) := by
    change linked fixtureContext request fixtureState fixtureVaultAddress one
      (fixtureVaultCall opening) fixtureRegistryCall =
        some ((linked fixtureContext request fixtureState fixtureVaultAddress one
          (fixtureVaultCall opening) fixtureRegistryCall).getD ([], []))
    rw [reconstructed]
    rfl
  refine ⟨⟨⟨evidence, agreement, verified, fixtureVaultAddress, fixtureVaultCall opening,
    fixtureRegistryCall, identities, v, r, one, one, by decide, nonzero, rfl, observed⟩⟩, ?_⟩
  have fieldsEq := Option.some.inj (observed.symm.trans reconstructed)
  rw [fieldsEq]
  change some evidence.digest = _
  rw [digest]
  rfl

/-- Checked linked reports distinguish the two committed histories at the
registry communication digest, even with the same standalone payout and
both owner ledgers. Preview metadata and the sum oracle are synthetic. -/
theorem changed_opening_separates_committed_reports (artifacts : Artifacts) :
    let left := fixtureSubmission 11
    let right := fixtureSubmission 12
    let publishLeft := fun _ : Submission => fixtureFields 11
    let publishRight := fun _ : Submission => fixtureFields 12
    Nonempty (CommittedTrace fixtureContext fixtureHash artifacts fixtureState [left] publishLeft left) ∧
    Nonempty (CommittedTrace fixtureContext fixtureHash artifacts fixtureState [right] publishRight right) ∧
    standaloneCall fixtureContext fixtureState left.1 = standaloneCall fixtureContext fixtureState right.1 ∧
    (observe fixtureContext fixtureState [left] publishLeft).2 =
      (observe fixtureContext fixtureState [right] publishRight).2 ∧
    observe fixtureContext fixtureState [left] publishLeft ≠
      observe fixtureContext fixtureState [right] publishRight := by
  obtain ⟨⟨leftReport⟩, leftDigest⟩ := fixture_report artifacts 11 (by decide)
  obtain ⟨⟨rightReport⟩, rightDigest⟩ := fixture_report artifacts 12 (by decide)
  let left := fixtureSubmission 11
  let right := fixtureSubmission 12
  have leftTrace : CommittedTrace fixtureContext fixtureHash artifacts fixtureState [left]
      (fun _ => fixtureFields 11) left :=
    ⟨by decide, by decide, fun item _ => fixtureAgreement item.1, by simp [left, fixture_qualified], leftReport⟩
  have rightTrace : CommittedTrace fixtureContext fixtureHash artifacts fixtureState [right]
      (fun _ => fixtureFields 12) right :=
    ⟨by decide, by decide, fun item _ => fixtureAgreement item.1, by simp [right, fixture_qualified], rightReport⟩
  refine ⟨⟨leftTrace⟩, ⟨rightTrace⟩, rfl, ?_, ?_⟩
  · change (executeAll fixtureContext [left] fixtureState.before).2 =
      (executeAll fixtureContext [right] fixtureState.before).2
    rw [leftTrace.run, rightTrace.run]
    rfl
  · intro same
    have headers := ((committed_observations_eq_iff leftTrace rightTrace).mp same).2.2
    have digest := congrArg (Option.map Headers.registryDigest) headers
    change (extract (fixtureFields 11)).map Headers.registryDigest =
      (extract (fixtureFields 12)).map Headers.registryDigest at digest
    rw [leftDigest, rightDigest] at digest
    exact (by decide : scalar 51 ≠ scalar 52) (Option.some.inj digest)

end ReportControls

end Noctium.EligibilityEscrowCommittedComparison
