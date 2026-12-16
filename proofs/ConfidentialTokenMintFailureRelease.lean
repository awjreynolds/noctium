import proofs.ConfidentialTokenMintRelease
import proofs.ConfidentialTokenMintRunExamples

/-! The successful mint membership statement has a public decision channel as
well as its padded Impact groups. This observer uses the actual source entry
result and re-evaluates the two source membership reads. It exposes the
success bit, recipient, and two presence bits only after a successful run.
It excludes other public input fields, error text, timing, fees, proof bytes,
unrelated state, and host traffic. This is a scoped observer, not the full
chain view or a privacy theorem for every observer. -/
namespace OpenZeppelinPort.ConfidentialTokenMintFailureRelease

open Noctium Noctium.Verification
open ConfidentialTokenMintSupply (mintEntry MintHistory uint128Max)
open ConfidentialTokenMintRelease (Release release probe probe_exact source_guards)
open ConfidentialTokenMintNativeMeaning (ValidDigest)

structure Attempt where
  ctx : EvalContext
  env : EvalEnv
  state : LedgerState

/-- Read the recipient from the actual source call, not a second host input. -/
def recipient (a : Attempt) : Option (List Nat) :=
  match a.env.lookup "recipient" with
  | some (.bytes 32 address) => some address
  | _ => none

def decision (a : Attempt) : _root_.Bool :=
  (mintEntry.run a.ctx a.env a.state).isOk

/-- `probe` executes the actual two membership effects and their guards on
the entering state. A refused mint releases neither recipient nor presence. -/
def observe (a : Attempt) : _root_.Bool × Option Release :=
  (decision a, if decision a then
    (recipient a).bind fun address =>
      (probe a.ctx a.state address).toOption.map fun guards =>
        ⟨address, !guards.1, !guards.2⟩
    else none)

def allowed (a : Attempt) : _root_.Bool × Option Release :=
  (decision a, if decision a then
    (recipient a).map fun address => release a.state address else none)

theorem release_exact {a : Attempt} {address : List Nat}
    {ms : Option (List (List Value))} {old : Option Nat}
    (binding : recipient a = some address)
    (valid : ValidDigest address)
    (history : MintHistory a.state address ms old) :
    observe a = allowed a := by
  rw [observe, allowed, binding]
  simp only [Option.bind_some, Option.map_some]
  rw [probe_exact a.ctx valid history,
    source_guards a.ctx (release a.state address)]
  cases h : decision a <;> simp [release, Except.toOption]

/-- The decision is visible on both success and refusal. Only a successful
decision requires equality of the authorized release. Neither private input
nor the reason for a refusal is compared. -/
theorem two_run {a b : Attempt}
    {aa ab : List Nat}
    {ma mb : Option (List (List Value))} {ea eb : Option Nat}
    (bindingA : recipient a = some aa) (bindingB : recipient b = some ab)
    (validA : ValidDigest aa) (validB : ValidDigest ab)
    (historyA : MintHistory a.state aa ma ea)
    (historyB : MintHistory b.state ab mb eb)
    (sameDecision : decision a = decision b)
    (sameRelease : decision a = _root_.Bool.true →
      release a.state aa = release b.state ab) :
    observe a = observe b := by
  rw [release_exact bindingA validA historyA,
    release_exact bindingB validB historyB, allowed, allowed,
    bindingA, bindingB, ← sameDecision]
  cases h : decision a <;> simp_all

section Controls

open ConfidentialTokenMintRunExamples

private def address : List Nat := 9 :: List.replicate 31 0

private def cap : Attempt :=
  ⟨testContext, inputs 6 1, initial (uint128Max - 1)⟩

private def stale : Attempt := {cap with env := inputs 5 1}

private def wrongRead : Attempt := {cap with env := inputs 6 2}

private def overflow : Attempt := {cap with state := initial uint128Max}

private def withValue (n : Nat) : EvalEnv :=
  (inputs 6 1).map fun (name, value) =>
    if name == "value" then (name, Value.uint uint128Max n) else (name, value)

private def doubled : Attempt := {cap with env := withValue 2}

private def withoutValue (env : EvalEnv) : EvalEnv :=
  env.filter fun (name, _) => name != "value"

theorem doubled_overflows :
    mintEntry.run doubled.ctx doubled.env doubled.state =
      .error "scalar conversion exceeds unsigned bound" := by
  with_unfolding_all rfl

theorem cap_accepted : decision cap = _root_.Bool.true := by
  change (mintEntry.run testContext (inputs 6 1) (initial (uint128Max - 1))).isOk = _
  rw [mint_run_at_cap]
  rfl

theorem stale_refused : decision stale = _root_.Bool.false := by
  change (mintEntry.run testContext (inputs 5 1) (initial (uint128Max - 1))).isOk = _
  rw [mint_run_stale_epoch]
  rfl

theorem wrong_read_refused : decision wrongRead = _root_.Bool.false := by
  change (mintEntry.run testContext (inputs 6 2) (initial (uint128Max - 1))).isOk = _
  rw [mint_run_wrong_previous_ciphertext]
  rfl

theorem overflow_refused : decision overflow = _root_.Bool.false := by
  change (mintEntry.run testContext (inputs 6 1) (initial uint128Max)).isOk = _
  rw [mint_run_overflow]
  rfl

theorem doubled_refused : decision doubled = _root_.Bool.false := by
  rw [decision, doubled_overflows]
  rfl

/-- The stored presence bits and recipient are identical. An epoch change
still alters the public success bit. Epoch is itself a public call input,
outside this deliberately narrow view. -/
theorem decision_leak :
    recipient cap = recipient stale ∧
    release cap.state address = release stale.state address ∧
    observe cap ≠ observe stale := by
  refine ⟨rfl, rfl, ?_⟩
  · intro same
    have bit := congrArg Prod.fst same
    simp [observe, cap_accepted, stale_refused] at bit

/-- `value` is the private UInt128 mint input. The two calls retain all other
source inputs and the same entering state. Changing it from 1 to 2 at
`uint128Max - 1` flips the public decision through supply overflow. -/
theorem private_value_decision_leak :
    withoutValue cap.env = withoutValue doubled.env ∧
    cap.state = doubled.state ∧
    recipient cap = recipient doubled ∧
    observe cap ≠ observe doubled := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro same
  have bit := congrArg Prod.fst same
  simp [observe, cap_accepted, doubled_refused] at bit

/-- The pending comparison fails at effect 8 in
`mint_effects_wrong_previous`; the stale epoch fails later. Both refused
calls hide recipient and presence, despite those different guard paths. -/
theorem changed_guard_hidden : observe wrongRead = observe stale := by
  simp [observe, wrong_read_refused, stale_refused]

/-- These distinct source errors have the same public refusal view. -/
theorem refusal_hides_reason :
    mintEntry.run stale.ctx stale.env stale.state ≠
      mintEntry.run overflow.ctx overflow.env overflow.state ∧
    observe stale = observe overflow := by
  constructor
  · change mintEntry.run testContext (inputs 5 1) (initial (uint128Max - 1)) ≠
      mintEntry.run testContext (inputs 6 1) (initial uint128Max)
    rw [mint_run_stale_epoch, mint_run_overflow]
    simp
  · simp [observe, stale_refused, overflow_refused]

end Controls

end OpenZeppelinPort.ConfidentialTokenMintFailureRelease
