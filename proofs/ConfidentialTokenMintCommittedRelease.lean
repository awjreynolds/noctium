import proofs.ConfidentialTokenMintNativeObservers

/-! The selected membership is available at the checked link before the
reviewed pair settles. This projection publishes the claim and membership
together, after settlement and correlation with the same source attempt.
The host still supplies the authenticated trace and reviewed settlement
inputs. Raw processor fields, finality and recipient secrecy are outside
this projection. -/
namespace OpenZeppelinPort.ConfidentialTokenMintCommittedRelease

open ConfidentialTokenMintCaller (Claim)
open ConfidentialTokenMintRelease (Release release)
open ConfidentialTokenMintPairRelease (Attempt result preview)
open ConfidentialTokenMintNativeObservers (Frame Trace frame selected_exact decoded_link_exact)

def checkedRelease (f : Frame) (committed : _root_.Bool) (expected : Release) :
    Option (Claim × Release) := do
  guard (f.linked && committed)
  let claim ← f.claim
  let membership ← f.selected.2.2
  guard (membership = expected)
  return (claim, membership)

/-- A crossed recipient cannot be published through this gate, even when
the supplied link and settlement decisions both pass. -/
theorem crossed_recipient_refused (f : Frame) (committed : _root_.Bool) (expected observed : Release)
    (decoded : f.selected.2.2 = some observed) (wrong : observed.address ≠ expected.address) :
    checkedRelease f committed expected = none := by
  have different : observed ≠ expected := fun same => wrong (congrArg Release.address same)
  cases gate : f.linked && committed <;> cases claim : f.claim <;>
    simp [checkedRelease, gate, claim, decoded, different, guard]

def observe {a : Attempt} (t : Trace a) : _root_.Bool × Option (Claim × Release) :=
  let issued := checkedRelease (frame t) (result a).isSome (release a.start.callee a.req.recipient)
  (issued.isSome, issued)

def project (view : _root_.Bool × Option ConfidentialTokenMintChainObserver.SuccessView) :
    _root_.Bool × Option (Claim × Release) :=
  (view.1, view.2.bind fun v => v.claim.map fun claim => (claim, v.membership))

/-- The checked release is exactly the claim and membership of this source
pair's chain view with link admission included, including either refusal. -/
theorem source_view_exact {a : Attempt} (t : Trace a) :
    observe t = project (ConfidentialTokenMintChainObserver.observe
      {a with accepted := a.accepted && (frame t).linked}) := by
  by_cases link : (frame t).linked = Bool.true
  · have gated : {a with accepted := a.accepted && (frame t).linked} = a := by
      simp [link]
    rw [gated]
    cases commit : result a with
    | none => simp [observe, project, checkedRelease, link, commit, guard,
        ConfidentialTokenMintChainObserver.observe]
    | some next =>
      have correspondence := selected_exact t link
      obtain ⟨claim, evaluated, _⟩ := decoded_link_exact t link
      have member := congrArg (fun view => view.2.2) correspondence
      rw [ConfidentialTokenMintChainObserver.committed commit]
      simp [observe, checkedRelease, project, link, commit, claim, evaluated, member, guard,
        ConfidentialTokenMintChainObserver.successView]
      exact (ConfidentialTokenMintChainObserver.membership_view commit).symm
  · have failed : (frame t).linked = Bool.false := by simpa using link
    have no : result {a with accepted := a.accepted && (frame t).linked} = none := by
      simp only [result, failed, Bool.and_false]
      rfl
    rw [(ConfidentialTokenMintChainObserver.refused no).1]
    simp [observe, checkedRelease, project, failed, guard]

theorem refused {a : Attempt} (t : Trace a)
    (no : (frame t).linked = Bool.false ∨ result a = none) :
    observe t = (Bool.false, none) := by
  rcases no with link | settlement
  · simp [observe, checkedRelease, link, guard]
  · simp [observe, checkedRelease, settlement, guard]

end OpenZeppelinPort.ConfidentialTokenMintCommittedRelease
