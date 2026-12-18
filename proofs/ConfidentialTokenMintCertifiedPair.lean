import Noctium.Verification.ArtifactCertificate
import proofs.ConfidentialTokenMintPairExamples

/-! Compose two independently certified operation models. The host supplies
the expected artifact authorities and endpoints from one authenticated snapshot.
Each operation refinement is indexed by the corresponding endpoint and artifact
authority. The interface does not attest a deployed verifier key or prove Rust
or ledger refinement. -/
namespace OpenZeppelinPort.ConfidentialTokenMintCertifiedPair

open Noctium Noctium.Verification AtomicPair
open ArtifactCertificate (Authority)
open ConfidentialTokenMintCaller
open ConfidentialTokenMintPair
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintSupply (MintEnteringRecords MintJubjubModel mintEntry
  mintPendingAt mintPendingCiphertext mint_recipient_credit uint128Max)

/-- The boundary supplies the interpreters associated with the authorized
artifacts and deployment identities. Witnesses remain separate. -/
structure Operations where
  caller : Authority → Endpoint → EvalContext → Request → LedgerState →
    Option (Claim × LedgerState)
  mint : Authority → Endpoint → EvalContext → Inputs → LedgerState →
    Option (EvalEnv × LedgerState)

structure CallerCertificate (operations : Operations) (authority : Authority)
    (endpoint : Endpoint) : Prop where
  source : ∀ {ctx req before claim after},
    operations.caller authority endpoint ctx req before = some (claim, after) →
    run ctx (fun _ => .ok ()) req before = .ok (claim, after)

structure MintCertificate (operations : Operations) (authority : Authority)
    (endpoint : Endpoint) : Prop where
  source : ∀ {ctx inputs before outputs after},
    operations.mint authority endpoint ctx inputs before = some (outputs, after) →
    mintEntry.run ctx inputs.source before = .ok (outputs, after)

structure Expected where
  review : Review
  caller : Authority
  mint : Authority

/-- Both proof fields refer to the same interpreters used by the composed
transition, and to the authorities and endpoints supplied by the review. -/
structure Certified (expected : Expected) where
  operations : Operations
  caller : CallerCertificate operations expected.caller expected.review.caller
  mint : MintCertificate operations expected.mint expected.review.token

def transition {expected : Expected} (checked : Certified expected) (ctx : EvalContext)
    (intent : Intent) (req : Request) (inputs : Inputs) : Pair LedgerState LedgerState Claim where
  first := checked.operations.caller expected.caller expected.review.caller ctx req
  second claim state :=
    if agrees intent req inputs && matchesClaim ctx intent inputs claim then
      (checked.operations.mint expected.mint expected.review.token ctx inputs state).map Prod.snd
    else none

def commitCertified {expected : Expected} (checked : Certified expected) (ctx : EvalContext)
    (intent : Intent) (req : Request) (inputs : Inputs) (id : IntentId) (accepted : _root_.Bool)
    (before : Snapshot LedgerState LedgerState) :=
  commit (transition checked ctx intent req inputs) id (accepted && expected.review.admits id intent) before

def settleCertified {expected : Expected} (checked : Certified expected) (ctx : EvalContext)
    (intent : Intent) (req : Request) (inputs : Inputs) (id : IntentId) (accepted : _root_.Bool)
    (before : Snapshot LedgerState LedgerState) :=
  (commitCertified checked ctx intent req inputs id accepted before).getD before

variable {expected : Expected} {checked : Certified expected} {ctx : EvalContext}
    {intent : Intent} {req : Request} {inputs : Inputs} {id : IntentId} {accepted : _root_.Bool}
    {before after : Snapshot LedgerState LedgerState}

theorem source_calls (ok : commitCertified checked ctx intent req inputs id accepted before = some after) :
    expected.review.admits id intent = Bool.true ∧
    agrees intent req inputs = Bool.true ∧
    ∃ claim outputs, run ctx (fun _ => .ok ()) req before.caller = .ok (claim, after.caller) ∧
      matchesClaim ctx intent inputs claim = Bool.true ∧
      mintEntry.run ctx inputs.source before.callee = .ok (outputs, after.callee) := by
  obtain ⟨host, _, _, claim, caller, mint⟩ := (committed _).mp ok
  simp only [Bool.and_eq_true] at host
  change checked.operations.caller expected.caller expected.review.caller ctx req before.caller =
    some (claim, after.caller) at caller
  simp only [transition] at mint
  split at mint
  · rename_i linked
    simp only [Bool.and_eq_true] at linked
    obtain ⟨same, link⟩ := linked
    cases h : checked.operations.mint expected.mint expected.review.token ctx inputs before.callee with
    | none => simp [h] at mint
    | some step =>
      obtain ⟨outputs, next⟩ := step
      simp only [h, Option.map_some, Option.some.injEq] at mint
      exact ⟨host.2, same, claim, outputs, checked.caller.source caller, link,
        mint ▸ checked.mint.source h⟩
  · contradiction

/-- Both effects follow from the same successful composed execution and the
two independent source refinements. The decryption and entering-state
premises are those of the existing mint credit theorem. -/
theorem committed_credit {G : Type} (model : MintJubjubModel ctx G)
    (supply oldAmount secret : Nat) (pk old1 old2 : Nat × Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : before.callee.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (records : MintEnteringRecords before.callee req.recipient pk.1 pk.2 old1.1 old1.2 old2.1 old2.2)
    (key : model.point pk = model.encode secret)
    (prior : model.decrypt secret old1 old2 = model.encode oldAmount)
    (covered : oldAmount ≤ supply)
    (ok : commitCertified checked ctx intent req inputs id accepted before = some after) :
    (∃ count, before.caller.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧ after.caller = successor before.caller count ∧
      after.caller.trees.lookup "issuanceCount" = some (countCell (count + 1))) ∧
    after.callee.cells.lookup "totalSupply" = some (.uint uint128Max (supply + req.value)) ∧
    ∃ next1 next2 : Nat × Nat,
      mintPendingAt after.callee req.recipient =
        some (mintPendingCiphertext next1.1 next1.2 next2.1 next2.2) ∧
      model.decrypt secret next1 next2 = model.encode (oldAmount + req.value) := by
  obtain ⟨_, same, _, outputs, caller, _, mint⟩ := source_calls ok
  simp only [agrees, decide_eq_true_eq] at same
  obtain ⟨_, _, _, _, _, recipient, amount⟩ := same
  obtain ⟨written, _, _, next1, next2, pending, decrypted, _, _⟩ :=
    mint_recipient_credit ctx model inputs.source outputs before.callee after.callee req.recipient
      supply req.value oldAmount secret pk old1 old2 modulus supplyCell supplyBound
      (by rw [recipient]; rfl) (by rw [amount]; rfl) records key prior covered mint
  exact ⟨(run_success caller).2, written, next1, next2, pending, decrypted⟩

theorem unreviewed (bad : expected.review.admits id intent = Bool.false) :
    settleCertified checked ctx intent req inputs id accepted before = before := by
  change settle (transition checked ctx intent req inputs) id
    (accepted && expected.review.admits id intent) before = before
  rw [bad]
  cases accepted <;> rfl

theorem replay (ok : commitCertified checked ctx intent req inputs id accepted before = some after)
    (decision : _root_.Bool) : settleCertified checked ctx intent req inputs id decision after = after :=
  AtomicPair.replay _ ok _

theorem callee_refusal
    (refused : checked.operations.mint expected.mint expected.review.token ctx inputs before.callee = none) :
    settleCertified checked ctx intent req inputs id accepted before = before := by
  unfold settleCertified commitCertified
  apply unchanged
  cases ok : commit (transition checked ctx intent req inputs) id
      (accepted && expected.review.admits id intent) before with
  | none => rfl
  | some next =>
    obtain ⟨_, _, _, claim, _, mint⟩ := (committed _).mp ok
    simp [transition, refused] at mint

#print axioms committed_credit

end OpenZeppelinPort.ConfidentialTokenMintCertifiedPair

namespace OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls

open Noctium Noctium.Verification AtomicPair
open ArtifactCertificate (Authority)
open ConfidentialTokenMintCaller (run)
open ConfidentialTokenMintPairExamples
open ConfidentialTokenMintRunExamples (expectedOutputs)
open ConfidentialTokenMintSupply (mintEntry)

/-- Distinct synthetic artifact authorities exercise the indexed certificate
interface. These identities do not describe deployed bytes. -/
private def authority (label : String) : Authority :=
  ⟨⟨label, "", "", "", "", "", "", "", [], [], ""⟩, [], [], []⟩

def expected : Expected := ⟨reviewed, authority "fixture caller", authority "fixture mint"⟩

def operations : Operations where
  caller artifact endpoint ctx req state :=
    if artifact = expected.caller ∧ endpoint = expected.review.caller then
      (run ctx (fun _ => .ok ()) req state).toOption
    else none
  mint artifact endpoint ctx inputs state :=
    if artifact = expected.mint ∧ endpoint = expected.review.token then
      (mintEntry.run ctx inputs.source state).toOption
    else none

def certified : Certified expected where
  operations := operations
  caller := ⟨by
    intro ctx req before claim after accepted
    simp only [operations, and_self, ↓reduceIte] at accepted
    cases h : run ctx (fun _ => .ok ()) req before with
    | error => simp [h, Except.toOption] at accepted
    | ok result => simpa [h, Except.toOption] using accepted⟩
  mint := ⟨by
    intro ctx inputs before outputs after accepted
    simp only [operations, and_self, ↓reduceIte] at accepted
    cases h : mintEntry.run ctx inputs.source before with
    | error => simp [h, Except.toOption] at accepted
    | ok result => simpa [h, Except.toOption] using accepted⟩

theorem fixture_commits :
    commitCertified certified ctx intent request inputs identifier Bool.true before = some after := by
  apply (committed _).mpr
  refine ⟨rfl, by decide, rfl, claim, ?_, ?_⟩
  · change (if expected.caller = expected.caller ∧ expected.review.caller = expected.review.caller
      then (run ctx (fun _ => .ok ()) request before.caller).toOption else none) =
        some (claim, after.caller)
    simp [ConfidentialTokenMintPairExamples.source_calls.2.2.1, Except.toOption]
  · simp only [transition, certified, operations]
    rw [show (ConfidentialTokenMintPair.agrees intent request inputs &&
      ConfidentialTokenMintPair.matchesClaim ctx intent inputs claim) = Bool.true from rfl]
    simp [ConfidentialTokenMintPairExamples.source_calls.2.2.2, Except.toOption]

theorem accepts_pair_refuses_replay_and_substitution :
    settleCertified certified ctx intent request inputs identifier Bool.true before = after ∧
    settleCertified certified ctx intent request inputs identifier Bool.true after = after ∧
    settleCertified certified ctx reversed request inputs identifier Bool.true before = before := by
  exact ⟨by simp [settleCertified, fixture_commits], replay fixture_commits _, unreviewed rfl⟩

theorem refuses_colliding_recipient_and_callee_overflow :
    settleCertified certified ctx intent differentRecipient inputs identifier Bool.true before = before ∧
    settleCertified certified ctx intent request inputs identifier Bool.true fullSupply = fullSupply := by
  refine ⟨?_, callee_refusal ?_⟩
  · change (commit (transition certified ctx intent differentRecipient inputs) identifier _ before).getD
      before = before
    apply unchanged
    cases h : commit (transition certified ctx intent differentRecipient inputs) identifier
        (Bool.true && expected.review.admits identifier intent) before with
    | none => rfl
    | some next =>
      have agreed := (source_calls h).2.1
      rw [show ConfidentialTokenMintPair.agrees intent differentRecipient inputs = Bool.false from rfl]
        at agreed
      contradiction
  · simp [certified, operations, callee_overflow.2.1, Except.toOption]

private def withoutSupply : LedgerState := {after.callee with cells := before.callee.cells}

private def withoutCredit : LedgerState := {after.callee with
  trees := updateAssoc "pending" ((before.callee.trees.lookup "pending").getD .null) after.callee.trees}

private def substitute (next : LedgerState) : Operations :=
  {operations with mint := fun _ _ _ _ _ => some (expectedOutputs, next)}

private theorem rejects_other_success (next : LedgerState) (changed : next ≠ after.callee) :
    ¬ MintCertificate (substitute next) expected.mint expected.review.token := by
  intro certificate
  have candidate := certificate.source (ctx := ctx) (inputs := inputs) (before := before.callee)
    (outputs := expectedOutputs) (after := next) rfl
  rw [ConfidentialTokenMintPairExamples.source_calls.2.2.2] at candidate
  injection candidate with pair
  exact changed (congrArg Prod.snd pair).symm

/-- A successful return at the same mint slot cannot certify either weakened
successor. The two controls restore one entering effect at a time. -/
theorem refuses_missing_supply_or_credit :
    (¬ MintCertificate (substitute withoutSupply) expected.mint expected.review.token) ∧
    (¬ MintCertificate (substitute withoutCredit) expected.mint expected.review.token) := by
  constructor
  · apply rejects_other_success
    intro same
    have cells := congrArg (fun s : LedgerState => s.cells.lookup "totalSupply") same
    contradiction
  · apply rejects_other_success
    intro same
    let readX := fun s : LedgerState => do
      let .map [(_, .composite _ (.native x :: _))] ← s.trees.lookup "pending" | none
      some x
    have first := congrArg readX same
    change some 1 = some 3 at first
    contradiction

private def callerWithoutCount : Operations :=
  {operations with caller := fun _ _ _ _ _ => some (claim, before.caller)}

theorem refuses_missing_increment :
    ¬ CallerCertificate callerWithoutCount expected.caller expected.review.caller := by
  intro certificate
  have candidate := certificate.source (ctx := ctx) (req := request) (before := before.caller)
    (claim := claim) (after := before.caller) rfl
  rw [ConfidentialTokenMintPairExamples.source_calls.2.2.1] at candidate
  injection candidate with pair
  let readCount := fun s : LedgerState => do
    let .scalar (.uint _ n) ← s.trees.lookup "issuanceCount" | none
    some n
  have counts := congrArg readCount (congrArg Prod.snd pair)
  change some 8 = some 7 at counts
  contradiction

#print axioms refuses_missing_supply_or_credit
#print axioms refuses_missing_increment

end OpenZeppelinPort.ConfidentialTokenMintCertifiedPair.Controls
