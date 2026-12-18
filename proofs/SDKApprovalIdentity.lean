import proofs.SDKRecovery
import Noctium.Verification.ImpactDecimal

/-! One approval closure in the SDK transaction adapters. The expected identity
comes from the application and the pending request from the trusted Rust client.
This model checks their agreement. It assumes faithful decoding and no forgery
of the native handle. It does not prove the JS or Rust implementations, the
authority of a capability, wallet behavior or transaction construction.
Only the approval callback and the first handoff to the wallet are observed.
Chain snapshots and reporting service failure to Rust are outside this trace. -/
namespace Noctium.SDKApprovalIdentity

structure Subject where
  profile : String
  attempt : String
  address : String
  event : String
  deriving DecidableEq

/-- A transaction identifier does not exist at the time of approval. Only
the attempt and address from a later recovery target are relevant here. -/
def subjectOf (profile event : String) (target : SDKRecovery.Target) : Subject :=
  ⟨profile, target.attempt, target.address, event⟩

/-- Empty strings stand for absent or ill-typed string fields. The metadata
token represents equality of the complete pending request, including fields
outside the callback projection. It contains no private payload. -/
structure Request where
  subject : Subject
  abiVersion : Nat
  requestId : String
  operation : String
  capability : String
  metadata : Nat
  deriving DecidableEq

structure Prompt where
  attempt : String
  requestId : String
  operation : String
  capability : String
  profile : String
  deriving DecidableEq

def prompt (r : Request) : Prompt :=
  ⟨r.subject.attempt, r.requestId, r.operation, r.capability, r.subject.profile⟩

def digest (text : String) : Bool :=
  text.length == 64 && text.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def validId (text : String) : Bool :=
  match Verification.ImpactDecimal.parseCanonical text with
  | some n => 0 < n && n < 2 ^ 64
  | none => false

theorem validId_iff (text : String) :
    validId text = true ↔ ∃ n : Nat, text = toString n ∧ 0 < n ∧ n < 2 ^ 64 := by
  constructor
  · unfold validId Verification.ImpactDecimal.parseCanonical
    cases h : text.toNat? with
    | none => simp
    | some n =>
      by_cases eq : n.repr = text
      · simp [eq]
        exact fun lo hi => ⟨n, eq.symm, lo, hi⟩
      · simp [eq]
  · rintro ⟨n, rfl, lo, hi⟩
    unfold validId
    rw [Verification.ImpactDecimal.parseCanonical_toString]
    simp [lo, hi]

/-- Freshness covers both wallet services within one closure and uses the
whole positive UInt64 range, including values above JavaScript's safe integer. -/
def Eligible (expected : Subject) (command : String) (seen : List String) (r : Request) : Prop :=
  r.subject = expected ∧ command = "prepare" ∧ r.abiVersion = 1 ∧
    expected.profile ≠ "" ∧ digest expected.attempt = true ∧ digest expected.address = true ∧
    (expected.event = "Deploy" ∨ expected.event = "Call") ∧
    (∃ n : Nat, r.requestId = toString n ∧ 0 < n ∧ n < 2 ^ 64) ∧
    r.requestId ∉ seen ∧ r.capability ≠ "" ∧
    (r.operation = "funding.native.v1" ∨ r.operation = "approval.sign.v1")

private def gate (expected : Subject) (command : String) (seen : List String) (r : Request) : Bool :=
  decide (r.subject = expected) && command == "prepare" && r.abiVersion == 1 &&
  expected.profile != "" && digest expected.attempt && digest expected.address &&
  (expected.event == "Deploy" || expected.event == "Call") &&
  validId r.requestId && !seen.contains r.requestId && r.capability != "" &&
  (r.operation == "funding.native.v1" || r.operation == "approval.sign.v1")

private theorem gate_iff (expected : Subject) (command : String) (seen : List String) (r : Request) :
    gate expected command seen r = true ↔ Eligible expected command seen r := by
  simp [gate, Eligible, validId_iff, and_assoc]

/-- The first point where cancellation is visible. The model ends at the
wallet handoff, before any response from funding or signing. -/
inductive Signal where
  | beforeDecision | awaitingDecision | beforeWallet | clear
  deriving DecidableEq

inductive Effect where
  | ask (publicFields : Prompt)
  | wallet (pending : Request)
  deriving DecidableEq

structure Result where
  seen : List String
  effects : List Effect
  deriving DecidableEq

/-- A callback exception or non-affirmative reply never grants access.
`current` models the adapter checking the same pending metadata again
after the callback. The browser checks before privateRequest, and the
Node binding checks the pending request when resolving the service. -/
def run (expected : Subject) (command : String) (seen : List String) (r : Request)
    (signal : Signal) (answer : Option Bool) (current : Option Request) : Result :=
  if gate expected command seen r && decide (signal ≠ .beforeDecision) then
    let reserved := r.requestId :: seen
    let ask := Effect.ask (prompt r)
    if signal = .clear ∧ answer = some true ∧ current = some r then
      ⟨reserved, [ask, .wallet r]⟩
    else ⟨reserved, [ask]⟩
  else ⟨seen, []⟩

variable (expected : Subject) (command : String) (seen : List String) (r : Request)
    (signal : Signal) (answer : Option Bool) (current : Option Request)

/-- The callback sees precisely the five projected fields. An invalid or
pre-cancelled request produces no callback and consumes no identifier. -/
theorem ask_iff (p : Prompt) :
    Effect.ask p ∈ (run expected command seen r signal answer current).effects ↔
    Eligible expected command seen r ∧ signal ≠ .beforeDecision ∧ p = prompt r := by
  unfold run
  split
  · rename_i entered
    simp only [Bool.and_eq_true, gate_iff, decide_eq_true_eq] at entered
    split <;> simp [entered.1, entered.2]
  · rename_i stopped
    simp only [Bool.and_eq_true, gate_iff, decide_eq_true_eq] at stopped
    simp [← and_assoc, stopped]

theorem wallet_iff (released : Request) :
    Effect.wallet released ∈ (run expected command seen r signal answer current).effects ↔
    Eligible expected command seen r ∧ signal = .clear ∧ answer = some true ∧
      current = some r ∧ released = r := by
  by_cases ok : Eligible expected command seen r
  · have pass := (gate_iff expected command seen r).mpr ok
    cases signal <;> simp [run, pass, ok]
    split <;> simp_all
  · have fail := mt (gate_iff expected command seen r).mp ok
    simp [run, fail, ok]

theorem crossed (different : r.subject ≠ expected) :
    run expected command seen r signal answer current = ⟨seen, []⟩ := by
  have fail : ¬ gate expected command seen r = true :=
    fun ok => different ((gate_iff expected command seen r).mp ok).1
  simp [run, fail]

theorem crossed_target (profile event : String) (target : SDKRecovery.Target)
    (different : r.subject.profile ≠ profile ∨ r.subject.event ≠ event ∨
      r.subject.attempt ≠ target.attempt ∨ r.subject.address ≠ target.address) :
    run (subjectOf profile event target) command seen r signal answer current = ⟨seen, []⟩ := by
  apply crossed
  intro matched
  simp [matched, subjectOf] at different

theorem stale (used : r.requestId ∈ seen) :
    run expected command seen r signal answer current = ⟨seen, []⟩ := by
  simp [run, gate, used]

theorem cancelled_before :
    run expected command seen r .beforeDecision answer current = ⟨seen, []⟩ := by
  simp [run]

theorem asked_once (ok : Eligible expected command seen r)
    (started : signal ≠ .beforeDecision)
    (blocked : signal ≠ .clear ∨ answer ≠ some true ∨ current ≠ some r) :
    run expected command seen r signal answer current = ⟨r.requestId :: seen, [.ask (prompt r)]⟩ := by
  have stop : ¬ (signal = .clear ∧ answer = some true ∧ current = some r) := by
    rintro ⟨clear, yes, same⟩
    simp [clear, yes, same] at blocked
  simp [run, (gate_iff expected command seen r).mpr ok, started, stop]

/-- A late affirmative answer cannot override cancellation during the
callback or between the decision and the wallet handoff. -/
theorem cancelled_after (ok : Eligible expected command seen r)
    (aborted : signal = .awaitingDecision ∨ signal = .beforeWallet) :
    run expected command seen r signal answer current = ⟨r.requestId :: seen, [.ask (prompt r)]⟩ := by
  apply asked_once expected command seen r signal answer current ok
  · rcases aborted with rfl | rfl <;> decide
  · left
    rcases aborted with rfl | rfl <;> decide

/-- A refusal, thrown callback, late cancellation or changed pending request
leaves the ID reserved. A retry cannot spend it on another service either. -/
theorem no_second_decision (next : Request) (nextSignal : Signal) (nextAnswer : Option Bool)
    (nextCurrent : Option Request) (same : next.requestId = r.requestId)
    (asked : Effect.ask (prompt r) ∈ (run expected command seen r signal answer current).effects) :
    let after := (run expected command seen r signal answer current).seen
    run expected command after next nextSignal nextAnswer nextCurrent = ⟨after, []⟩ := by
  have entered := (ask_iff expected command seen r signal answer current (prompt r)).mp asked
  apply stale
  simp only [run, (gate_iff expected command seen r).mpr entered.1,
    decide_eq_true entered.2.1, Bool.and_self, ite_true]
  split <;> simp [same]

theorem wallet_trace (granted : Effect.wallet r ∈
    (run expected command seen r signal answer current).effects) :
    run expected command seen r signal answer current =
      ⟨r.requestId :: seen, [.ask (prompt r), .wallet r]⟩ := by
  obtain ⟨ok, rfl, rfl, rfl, _⟩ := (wallet_iff expected command seen r signal answer current r).mp granted
  simp [run, (gate_iff expected command seen r).mpr ok]

/-- A successful funding decision cannot authorize signing. Both releases
require distinct fresh IDs and affirmative responses to distinct prompts. -/
theorem two_services (sign : Request) (signSignal : Signal) (signAnswer : Option Bool)
    (signCurrent : Option Request) (funding : r.operation = "funding.native.v1")
    (signing : sign.operation = "approval.sign.v1")
    (funded : Effect.wallet r ∈ (run expected "prepare" seen r signal answer current).effects)
    (signed : Effect.wallet sign ∈ (run expected "prepare"
      (run expected "prepare" seen r signal answer current).seen sign signSignal signAnswer signCurrent).effects) :
    r.subject = expected ∧ sign.subject = expected ∧ r.requestId ≠ sign.requestId ∧
      prompt r ≠ prompt sign ∧ answer = some true ∧ signAnswer = some true := by
  have first := (wallet_iff expected "prepare" seen r signal answer current r).mp funded
  rw [wallet_trace expected "prepare" seen r signal answer current funded] at signed
  have second := (wallet_iff expected "prepare" (r.requestId :: seen) sign signSignal
    signAnswer signCurrent sign).mp signed
  refine ⟨first.1.1, second.1.1, ?_, ?_, first.2.2.1, second.2.2.1⟩
  · intro same
    have ok := second.1
    simp [Eligible, same] at ok
  · intro eq
    have same := congrArg Prompt.operation eq
    simp [prompt, funding, signing] at same

end Noctium.SDKApprovalIdentity
