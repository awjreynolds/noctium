import examples.Ballot.Contract
import examples.CellProof.Contract
import examples.TwoPersonBlind.Contract
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.FirstState

namespace CellFirstStates
open Noctium (Constructor LedgerState)
open Noctium.Verification Noctium.Verification.Entry
open Noctium.Verification.Outcomes (bind_ok)

theorem lamp : FirstState Lamp fun () => {ledger := {cells := [("lit", .bool false)]} } := by
  refine .of_success ⟨(), trivial⟩ ?_ ?_
  · intro ctx _ _ _
    exact accept_construction rfl rfl (initializes_cons known_bool initializes_nil) rfl
  · intros
    trivial

def Bytes32 (bytes : List Nat) : Prop := bytes.length = 32 ∧ ∀ byte ∈ bytes, byte < 256

theorem fits {ctx : Noctium.EvalContext} {bytes : List Nat} (good : Bytes32 bytes) :
    Fits ctx (.bytes 32) bytes :=
  fits_bytes.mpr ⟨good.1, fun byte inside => Nat.le_of_lt_succ (good.2 byte inside)⟩

theorem of_fits {ctx : Noctium.EvalContext} {bytes : List Nat} (good : Fits ctx (.bytes 32) bytes) :
    Bytes32 bytes :=
  have good := fits_bytes.mp good
  ⟨good.1, fun byte inside => Nat.lt_succ_of_le (good.2 byte inside)⟩

def setup : Constructor := TwoCodeRelease.constructor.get rfl

def given (a b : List Nat) : Noctium.EvalEnv :=
  [("codeHashA", .bytes 32 a), ("codeHashB", .bytes 32 b)]

def stored (a b : List Nat) : LedgerState where
  cells := [("approvedB", .bool false), ("approvedA", .bool false),
    ("fingerprintB", .bytes 32 b), ("fingerprintA", .bytes 32 a)]

variable {ctx : Noctium.EvalContext} {a b : List Nat}

theorem stores (field : ctx.modulus = Noctium.Field.modulus) (first : Bytes32 a)
    (second : Bytes32 b) (apart : a ≠ b) :
    setup.run ctx [("codeHashA", .bytes 32 a), ("codeHashB", .bytes 32 b)] TwoCodeRelease.state =
      .ok (stored a b) := by
  have fitsA := fits (ctx := ctx) first
  have fitsB := fits (ctx := ctx) second
  have good : ((a == b) != true) = true := by simpa using apart
  accept_constructor

theorem allows (field : ctx.modulus = Noctium.Field.modulus) {ledger : LedgerState}
    (ran : setup.run ctx (given a b) TwoCodeRelease.state = .ok ledger) :
    Bytes32 a ∧ Bytes32 b ∧ a ≠ b := by
  obtain ⟨_, _, _, _, writes, acted⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
  obtain ⟨_, one, writes⟩ := bind_ok.mp writes
  obtain ⟨_, two, _⟩ := bind_ok.mp writes
  obtain ⟨_, givenA, _⟩ := bind_ok.mp one
  obtain ⟨_, givenB, _⟩ := bind_ok.mp two
  have ⟨foundA, fitsA⟩ := ref_ok givenA
  have ⟨foundB, fitsB⟩ := ref_ok givenB
  cases Option.some.inj foundA
  cases Option.some.inj foundB
  refine ⟨of_fits fitsA, of_fits fitsB, fun same => ?_⟩
  subst same
  have compared (state : LedgerState) : setup.runActions ctx
      [("codeHashA", .bytes 32 a), ("codeHashB", .bytes 32 a)] TwoCodeRelease.state state = _ :=
    actions_require (good := (a == a) != true) rfl rfl rfl rfl (by accept_value)
  change setup.runActions ctx [("codeHashA", .bytes 32 a), ("codeHashB", .bytes 32 a)]
    TwoCodeRelease.state _ = _ at acted
  rw [compared] at acted
  simp at acted

theorem two_codes : FirstState TwoCodeRelease fun (hashes : List Nat × List Nat) => {
    allowed := Bytes32 hashes.1 ∧ Bytes32 hashes.2 ∧ hashes.1 ≠ hashes.2
    ledger := {cells := [("approvedB", .bool false), ("approvedA", .bool false),
      ("fingerprintB", .bytes 32 hashes.2), ("fingerprintA", .bytes 32 hashes.1)]} } := by
  refine .of_success ⟨(List.replicate 32 0, List.replicate 32 1), ?_⟩ ?_ ?_
  · exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by decide⟩
  · rintro ctx field ⟨a, b⟩ ⟨first, second, apart⟩
    exact stores field first second apart
  · rintro ctx field ⟨a, b⟩ ledger ran
    exact allows field ran

theorem both_hold {ctor : Constructor} {ctx : Noctium.EvalContext} {env : Noctium.EvalEnv}
    {fields : List Noctium.StateDecl} {state after : LedgerState} {first second : Noctium.Expr .bool}
    {one two : Bool}
    (only : ctor.actions = [.step (.require first) none, .step (.require second) none])
    (maps : ctor.mapInserts = []) (counters : ctor.counterIncrements = [])
    (sets : ctor.setInserts = []) (known : first.eval ctx env = .ok one)
    (known' : second.eval ctx env = .ok two)
    (ran : ctor.runActions ctx env fields state = .ok after) : one = true ∧ two = true := by
  have step {test : Noctium.Expr .bool} {good : Bool} (value : test.eval ctx env = .ok good) :
      Noctium.runEffectsWithGuardsAndEnv ctx [.require test] [none] env state =
        if good then .ok (env, state) else .error "state transition guard failed" := by
    rw [show Noctium.runEffectsWithGuardsAndEnv ctx [.require test] [none] env state =
      Noctium.runEffectsWithEnv ctx [.require test] env state from rfl,
      Noctium.runEffectsWithEnv_singleton]
    cases good <;> simp [Noctium.runEffectWithEnv, value] <;> rfl
  unfold Constructor.runActions at ran
  simp only [only, maps, counters, sets] at ran
  cases one <;> cases two <;>
    simp [step known, step known', Bind.bind, Except.bind, Pure.pure, Except.pure] at ran ⊢

theorem ballot : FirstState Ballot fun ((root, cutoff) : List Nat × Nat) => {
    allowed := Bytes32 root ∧ 1700000000 < cutoff ∧ cutoff < 100000000000
    ledger := {
      cells := [("yesCount", .uint 255 0), ("counted", .bool false),
        ("cutoff", .uint 18446744073709551615 cutoff), ("root", .bytes 32 root)]
      maps := [("votes", [])]} } := by
  refine .of_success ⟨((List.replicate 32 0 : List Nat), (1893456000 : Nat)), ⟨by simp, by simp⟩, by decide, by decide⟩
    ?_ ?_
  · rintro ctx field ⟨(root : List Nat), (cutoff : Nat)⟩ ⟨bytes, late, early⟩
    have fitsRoot := fits (ctx := ctx) bytes
    have fitsCutoff : Fits ctx (.uint 18446744073709551615) cutoff := by
      refine fits_uint.mpr ?_
      rw [field]
      refine ⟨by decide, by omega, Nat.lt_trans early ?_⟩
      decide +kernel
    have low : decide (cutoff > 1700000000) = true := by simpa using late
    have high : decide (cutoff < 100000000000) = true := by simpa using early
    change (Ballot.constructor.get rfl).run ctx
      [("rootHash", .bytes 32 root), ("second", .uint 18446744073709551615 cutoff)] Ballot.state = _
    accept_constructor
  · rintro ctx field ⟨(root : List Nat), (cutoff : Nat)⟩ ledger ran
    change (Ballot.constructor.get rfl).run ctx
      [("rootHash", .bytes 32 root), ("second", .uint 18446744073709551615 cutoff)] Ballot.state = _
      at ran
    obtain ⟨_, _, _, _, writes, acted⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
    obtain ⟨_, one, writes⟩ := bind_ok.mp writes
    obtain ⟨_, two, _⟩ := bind_ok.mp writes
    obtain ⟨_, givenRoot, _⟩ := bind_ok.mp one
    obtain ⟨_, givenCutoff, _⟩ := bind_ok.mp two
    have ⟨foundRoot, fitsRoot⟩ := ref_ok givenRoot
    have ⟨foundCutoff, fitsCutoff⟩ := ref_ok givenCutoff
    cases Option.some.inj foundRoot
    cases Option.some.inj foundCutoff
    have ⟨late, early⟩ := both_hold (one := decide (1700000000 < cutoff))
      (two := decide (cutoff < 100000000000)) rfl rfl rfl rfl (by accept_value) (by accept_value) acted
    exact ⟨of_fits fitsRoot, of_decide_eq_true late, of_decide_eq_true early⟩

end CellFirstStates
