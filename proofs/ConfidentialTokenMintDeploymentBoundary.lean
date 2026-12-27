import proofs.ConfidentialTokenMintCertifiedPair
import Noctium.Compiler

/-! Join the certified caller and mint models to exact artifact bytes and
the installed authorities from one host-authenticated snapshot. The checker
reproduces the caller's production artifacts and validates the callee with
its operation-specific checker. The host still authenticates the expected
authorities, installed verifier keys, entering states and final decision.
The operation certificates supply the execution refinements separately. -/
namespace OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary

open Noctium Noctium.Verification AtomicPair
open ArtifactCertificate (Authenticated Authority BuildIdentity selectedProfile decodeProfile)
open ConfidentialTokenMintCertifiedPair
open ConfidentialTokenMintPair (Endpoint Intent)
open ConfidentialTokenMintCaller (Request callerEntry countCell successor)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (MintEnteringRecords MintJubjubModel mintPendingAt
  mintPendingCiphertext uint128Max)

structure Presented where
  build : BuildIdentity
  sourceIdentity : String
  plan : ArtifactBytes.Bytes
  call : ArtifactBytes.Bytes

/-- The host resolves both reviewed endpoints in the same snapshot. Each
endpoint includes the installed verifier key digest and target profile. -/
abbrev InstalledAuthorities := Endpoint → Option Authority

def selectedCallerLowering :=
  Backend.Zkir.lowerPrunedEntrypoint TokenMinter.state (Passes.pruneEntrypoint callerEntry)
    .rangeAndAssertions

def selectedCallerPlan (plan : Backend.Impact.Plan) : Lean.Json :=
  Compiler.nativePlanJson TargetProfile.current `OpenZeppelinPort.TokenMinter
    TokenMinter.state TokenMinter.constructor (Passes.pruneEntrypoint callerEntry) plan Bool.false

private def fileBytes (text : String) : ArtifactBytes.Bytes := (text ++ "\n").toUTF8.data.toList

def callerProduced (caller : Presented) : _root_.Bool :=
  match selectedCallerLowering with
  | .error _ => Bool.false
  | .ok (plan, relation) => decide (caller.plan = fileBytes (selectedCallerPlan plan).compress ∧
      caller.call = fileBytes relation.pretty)

private def matchesAuthority (authority : Authority) (presented : Presented) : _root_.Bool :=
  decide (presented.build = authority.build ∧ presented.sourceIdentity = authority.build.sourceCommit ∧
    presented.plan = authority.planBytes ∧ presented.call = authority.callBytes)

private def checkPresented (authority : Authority) (presented : Presented) : _root_.Bool :=
  matchesAuthority authority presented &&
  decide ((decodeProfile presented.build.profileBytes).toOption = some selectedProfile) &&
  (ArtifactBytes.parse presented.plan).isOk && (ArtifactBytes.parse presented.call).isOk

abbrev ExactArtifact (authority : Authority) (presented : Presented) : Prop :=
  NativePrivacy.ExactArtifactBinding ArtifactBytes.Bytes BuildIdentity
    presented.sourceIdentity presented.plan presented.call (ArtifactBytes.tree presented.plan)
    (ArtifactBytes.tree presented.call) presented.build ArtifactBytes.parse (Authenticated authority)

private theorem parsedTree {bytes : ArtifactBytes.Bytes} (parsed : (ArtifactBytes.parse bytes).isOk = Bool.true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) := by
  cases h : ArtifactBytes.parse bytes <;> simp_all [Except.isOk, Except.toBool, Except.toOption, ArtifactBytes.tree]

private theorem checkPresented_sound {authority : Authority} {presented : Presented}
    (checked : checkPresented authority presented = Bool.true) :
    ExactArtifact authority presented ∧ decodeProfile presented.build.profileBytes = .ok selectedProfile := by
  simp only [checkPresented, matchesAuthority, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨authenticated, profile⟩, plan⟩, call⟩ := checked
  exact ⟨⟨parsedTree plan, parsedTree call, authenticated⟩, by
    cases h : decodeProfile presented.build.profileBytes <;> simp_all [Except.toOption]⟩

def check (expected : Expected) (installed : InstalledAuthorities) (caller mint : Presented) :
    _root_.Bool :=
  decide (installed expected.review.caller = some expected.caller ∧
    installed expected.review.token = some expected.mint ∧
    expected.review.caller.profile = selectedProfile.name ∧
    expected.review.token.profile = selectedProfile.name) &&
  checkPresented expected.caller caller && checkPresented expected.mint mint &&
  callerProduced caller && ConfidentialTokenMintSoundness.check mint.call mint.plan

structure Admitted (expected : Expected) (installed : InstalledAuthorities)
    (caller mint : Presented) : Prop where
  callerInstalled : installed expected.review.caller = some expected.caller
  mintInstalled : installed expected.review.token = some expected.mint
  callerProfile : expected.review.caller.profile = selectedProfile.name
  mintProfile : expected.review.token.profile = selectedProfile.name
  callerBinding : ExactArtifact expected.caller caller
  mintBinding : ExactArtifact expected.mint mint
  callerTarget : decodeProfile caller.build.profileBytes = .ok selectedProfile
  mintTarget : decodeProfile mint.build.profileBytes = .ok selectedProfile
  callerEmission : ∃ plan relation, selectedCallerLowering = .ok (plan, relation) ∧
    caller.plan = fileBytes (selectedCallerPlan plan).compress ∧ caller.call = fileBytes relation.pretty
  mintLayout : (ArtifactBytes.parse mint.call).bind ConfidentialTokenMintRelation.decode =
      .ok ConfidentialTokenMintLayout.expected ∧
    (ArtifactBytes.parse mint.plan).bind ConfidentialTokenMintImpactPlan.decode =
      .ok ConfidentialTokenMintImpactPlan.expected

theorem check_sound {expected : Expected} {installed : InstalledAuthorities} {caller mint : Presented}
    (checked : check expected installed caller mint = Bool.true) : Admitted expected installed caller mint := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨callerInstalled, mintInstalled, callerProfile, mintProfile⟩,
    callerChecked⟩, mintChecked⟩, produced⟩, layout⟩ := checked
  obtain ⟨callerBinding, callerTarget⟩ := checkPresented_sound callerChecked
  obtain ⟨mintBinding, mintTarget⟩ := checkPresented_sound mintChecked
  refine ⟨callerInstalled, mintInstalled, callerProfile, mintProfile, callerBinding, mintBinding,
    callerTarget, mintTarget, ?_, ConfidentialTokenMintSoundness.checked_layout layout⟩
  unfold callerProduced at produced
  split at produced
  · contradiction
  · rename_i plan relation selected
    exact ⟨plan, relation, selected, of_decide_eq_true produced⟩

def commitReviewed {expected : Expected} (certified : Certified expected) (installed : InstalledAuthorities)
    (caller mint : Presented) (ctx : EvalContext) (intent : Intent) (req : Request) (inputs : Inputs)
    (id : IntentId) (accepted : _root_.Bool) (before : Snapshot LedgerState LedgerState) :=
  if check expected installed caller mint then
    commitCertified certified ctx intent req inputs id accepted before
  else none

theorem rejects_unchecked {expected : Expected} {certified : Certified expected}
    {installed : InstalledAuthorities} {caller mint : Presented}
    (failure : check expected installed caller mint = Bool.false)
    (ctx : EvalContext) (intent : Intent) (req : Request) (inputs : Inputs)
    (id : IntentId) (accepted : _root_.Bool) (before : Snapshot LedgerState LedgerState) :
    commitReviewed certified installed caller mint ctx intent req inputs id accepted before = none := by
  simp [commitReviewed, failure]

/-- A committed pair has both checked artifact bindings and the exact effects
of the separately certified operations. This theorem is conditional on the
host's installation lookup, entering snapshot and final decision, and on
the execution refinements for those authorities. -/
theorem reviewed_credit {expected : Expected} {certified : Certified expected}
    {installed : InstalledAuthorities} {caller mint : Presented}
    {ctx : EvalContext} {intent : Intent} {req : Request} {inputs : Inputs} {id : IntentId}
    {accepted : _root_.Bool} {before after : Snapshot LedgerState LedgerState}
    {G : Type} (model : MintJubjubModel ctx G)
    (supply oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : before.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (records : MintEnteringRecords before.callee req.recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (ok : commitReviewed certified installed caller mint ctx intent req inputs id accepted before = some after) :
    Admitted expected installed caller mint ∧
    (∃ count, before.caller.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧ after.caller = successor before.caller count ∧
      after.caller.trees.lookup "issuanceCount" = some (countCell (count + 1))) ∧
    after.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + req.value)) ∧
    ∃ next1 next2 : Nat × Nat,
      mintPendingAt after.callee req.recipient =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode (oldAmount + req.value) := by
  unfold commitReviewed at ok
  split at ok
  · rename_i checked
    exact ⟨check_sound checked, committed_credit model supply oldAmount secret pk old1 old2
      modulus supplyCell supplyBound records key prior covered ok⟩
  · contradiction

#print axioms reviewed_credit

end OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary
