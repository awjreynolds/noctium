import proofs.PrivateClaimHistory
import proofs.PrivateClaimNativeState

/-! Compose the decoded PrivateClaim VM relation across calls. Only the
persistent stack passes from one execution to the next. Each claim starts
with a fresh read tape. All steps use the same two decoded programs and
hash oracle. The claims concern VM and circuit relations. They assume no
SNARK acceptance, budget, commitment or chain-level execution. -/

namespace Noctium.PrivateClaimNativeHistory
open PrivateClaimProofs PrivateClaimLowering PrivateClaimNativeState
open Verification.NativeRelation Verification.NativeState

structure Artifacts where
  planJson : Lean.Json
  callJson : Lean.Json
  checkedPlan : Verification.NativeStateJson.decode planJson = .ok symbolicPlan
  checkedCall : Verification.NativeRelationJson.decode callJson = .ok callProgram

structure Frame where
  root : Scalar
  campaign : Scalar
  entries : List (Scalar × _root_.Bool)

def Frame.stack (s : Frame) :=
  (initial s.root s.campaign (encodedEntries s.entries)).stack

def Frame.source (s : Frame) :=
  state s.root.val s.campaign.val (sourceValues s.entries)

private theorem encode_injective (xs ys : List (Scalar × _root_.Bool))
    (same : encodedEntries xs = encodedEntries ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encodedEntries]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨c, d⟩ := y
      obtain ⟨pair, tail⟩ := List.cons.inj same
      have keys : a = c := congrArg (fun p => p.1.value) pair
      have bits : bit b = bit d := congrArg (fun p => p.2.value) pair
      have equal : b = d := by
        cases b <;> cases d <;> first | rfl | exact False.elim (zero_ne_one bits) |
          exact False.elim (zero_ne_one bits.symm)
      have eq : (a, b) = (c, d) := Prod.ext keys equal
      rw [eq, ih ys tail]

theorem stack_injective {left right : Frame} (same : left.stack = right.stack) :
    left = right := by
  cases left
  cases right
  simp only [Frame.stack, initial, List.cons.injEq, Node.array.injEq, field, Cell.mk.injEq,
    true_and, and_true] at same
  obtain ⟨⟨rfl, rfl⟩, entries⟩ := same
  rw [encode_injective _ _ entries]

/-- A link records only a satisfying decoded operation and a matching next
stack. The witness, supplied reads, transcript and final VM are arbitrary. -/
def Step (a : Artifacts) (hash : Hash) (input : Inputs) (before next : Frame) : Prop :=
  ∃ sr sc presence w transcript after,
    DecodedExecution a.planJson a.callJson hash (callStreams input sr sc presence)
      w before.root before.campaign before.entries transcript after ∧ after.stack = next.stack

inductive History (a : Artifacts) (hash : Hash) : Frame → Frame → Prop where
  | empty (s : Frame) : History a hash s s
  | step {input : Inputs} {before next final : Frame}
      (accepted : Step a hash input before next)
      (rest : History a hash next final) : History a hash before final

variable {a : Artifacts} {ctx : EvalContext} {hash : Hash}

theorem source_step (agreement : HashAgreement ctx hash) {input : Inputs} {before next : Frame}
    (accepted : Step a hash input before next) :
    next = ⟨input.root, input.campaign, mark input.nullifier before.entries⟩ ∧
      claimEntry.run ctx (inputEnvironment input.source) before.source =
        .ok ([("nullifier", .native input.nullifier.val)], next.source) := by
  obtain ⟨sr, sc, presence, w, transcript, after, execution, link⟩ := accepted
  obtain ⟨success, stack⟩ := decoded_execution_sound _ _ a.checkedPlan a.checkedCall ctx hash
    agreement input sr sc presence w _ _ _ transcript after execution
  have exactNext : next = ⟨input.root, input.campaign, mark input.nullifier before.entries⟩ :=
    stack_injective (link.symm.trans stack)
  exact ⟨exactNext, by rw [exactNext]; exact success⟩

theorem source_history (agreement : HashAgreement ctx hash) {before final : Frame}
    (history : History a hash before final) :
    PrivateClaimHistory.History ctx before.source final.source := by
  induction history with
  | empty => exact .empty _
  | step accepted _ ih =>
    exact .step (source_canonical ctx _ agreement.modulus) (source_step agreement accepted).2 ih

/-- The diagnostic refers to the source projection of the attempted inputs.
The scalar direction fields project to Booleans via equality with one. -/
theorem source_retry (agreement : HashAgreement ctx hash) {first retry : Inputs}
    {before next final : Frame} (accepted : Step a hash first before next)
    (history : History a hash next final) (same : retry.nullifier = first.nullifier) :
    claimEntry.run ctx (inputEnvironment retry.source) final.source =
      .error (match claimEntry.circuit.run ctx (inputEnvironment retry.source) with
        | .error message => message
        | .ok _ => if before.root.val = retry.root.val ∧ before.campaign.val = retry.campaign.val then
            "state map key already present" else "state transition guard failed") := by
  exact PrivateClaimHistory.replay ctx before.root.val before.campaign.val (sourceValues before.entries)
    (agreement.modulus.symm ▸ before.root.isLt) (agreement.modulus.symm ▸ before.campaign.isLt)
    first.source retry.source (source_canonical _ _ agreement.modulus)
    (source_canonical _ _ agreement.modulus) (congrArg Fin.val same)
    (source_step agreement accepted).2 (source_history agreement history)

/-- No decoded retry can execute, even without demanding a well-shaped
successor for the final attempt. -/
theorem native_retry (agreement : HashAgreement ctx hash) {first retry : Inputs}
    {before next final : Frame} (accepted : Step a hash first before next)
    (history : History a hash next final) (same : retry.nullifier = first.nullifier)
    (sr sc presence : Scalar) (w : Assignment) (transcript : List (List Scalar)) (after : Machine) :
    ¬ DecodedExecution a.planJson a.callJson hash (callStreams retry sr sc presence)
      w final.root final.campaign final.entries transcript after := by
  intro execution
  have success := (decoded_execution_sound _ _ a.checkedPlan a.checkedCall ctx hash
    agreement retry sr sc presence w _ _ _ transcript after execution).1
  have failure := source_retry agreement accepted history same
  unfold Frame.source at failure
  rw [failure] at success
  contradiction

/-- A changed post-stack cannot belong to an accepted link on the same
inputs. This compares the entire encoded map, including its order. -/
theorem crossed_successor (agreement : HashAgreement ctx hash) {input : Inputs}
    {before next other : Frame} (accepted : Step a hash input before next)
    (changed : other.stack ≠ next.stack) : ¬ Step a hash input before other := by
  intro crossed
  exact changed (congrArg Frame.stack ((source_step agreement crossed).1.trans
    (source_step agreement accepted).1.symm))

/-- Refuse an assignment crossed with another private stream. A different
witness paired with its own stream does not trigger this check. -/
theorem crossed_witness {input : Inputs} {before : Frame}
    (sr sc presence : Scalar) (w : Assignment) (transcript : List (List Scalar)) (after : Machine)
    (changed : callProgram.inputValues .«private» w ≠ input.streams.privateValues) :
    ¬ DecodedExecution a.planJson a.callJson hash (callStreams input sr sc presence)
      w before.root before.campaign before.entries transcript after := by
  rintro ⟨target, _, decoded, _, sat, _⟩
  have eq := Except.ok.inj (decoded.symm.trans a.checkedCall)
  subst target
  exact changed sat.privateInputs

theorem linked_complete (a : Artifacts) (agreement : HashAgreement ctx hash)
    (raw : InputValues) (canonical : CanonicalInputs ctx raw) (leaf node : Nat)
    (trace : HashTrace ctx raw leaf node) (entries : List (Scalar × _root_.Bool))
    (fresh : (typedEntries (sourceValues entries)).lookup (.native raw.nullifier) = none) :
    let input := Inputs.ofSource ctx raw canonical agreement.modulus
    Step a hash input ⟨input.root, input.campaign, entries⟩
      ⟨input.root, input.campaign, mark input.nullifier entries⟩ := by
  intro input
  obtain ⟨w, after, exec⟩ := decoded_execution_complete _ _ a.checkedPlan a.checkedCall
    ctx hash agreement raw canonical leaf node trace entries fresh
  exact ⟨input.root, input.campaign, zero, w, groups (operations w), after, exec,
    (decoded_execution_sound _ _ a.checkedPlan a.checkedCall ctx hash agreement input
      input.root input.campaign zero w _ _ _ _ after exec).2⟩

-- An abstract oracle for two different valid keys. This supplies no
-- statement about Poseidon, ledger admission or cryptographic verification.
def sampleHash : Hash
  | [domain, left, _] => if domain.val == 3 then left else zero
  | _ => zero

private def sampleContext : EvalContext :=
  {fixtureContext with poseidon2 := fun domain left _ => .ok (if domain == 3 then left else 0)}

private theorem agreement : HashAgreement sampleContext sampleHash := by
  refine ⟨rfl, ?_⟩
  intro domain left right
  change Except.ok (if domain.val == 3 then left.val else 0) =
    Except.ok (if domain.val == 3 then left else zero).val
  split <;> rfl

private def rawSample (key : Nat) : InputValues :=
  {fixtureValues with secret := key, nullifier := key}

def sample (key : Nat) : Inputs :=
  ⟨zero, zero, scalar key, scalar key, zero, zero, zero, one⟩

/-- For every pair of correctly decoded artifacts, the two links are
inhabited. Neither link assumes an execution, a witness or a transcript. -/
theorem nonempty_history (a : Artifacts) :
    let start : Frame := ⟨zero, zero, []⟩
    let middle : Frame := ⟨zero, zero, [(one, Bool.true)]⟩
    let last : Frame := ⟨zero, zero, [(scalar 2, Bool.true), (one, Bool.true)]⟩
    Step a sampleHash (sample 1) start middle ∧
    Step a sampleHash (sample 2) middle last ∧
    History a sampleHash start last ∧
    ¬ Step a sampleHash (sample 1) start last ∧
    ∀ next, ¬ Step a sampleHash {sample 1 with sibling0 := one} last next := by
  intro start middle last
  have first : Step a sampleHash (sample 1) start middle :=
    linked_complete a agreement (rawSample 1) (by constructor <;> decide) 0 0
      (by constructor <;> first | rfl | decide) [] rfl
  have second : Step a sampleHash (sample 2) middle last :=
    linked_complete a agreement (rawSample 2) (by constructor <;> decide) 0 0
      (by constructor <;> first | rfl | decide) middle.entries (by decide)
  refine ⟨first, second, .step first (.step second (.empty last)),
    crossed_successor agreement first (by decide), ?_⟩
  rintro _ ⟨sr, sc, presence, w, transcript, after, execution, _⟩
  exact native_retry (retry := {sample 1 with sibling0 := one}) agreement first
    (.step second (.empty last)) rfl sr sc presence w transcript after execution

end Noctium.PrivateClaimNativeHistory
