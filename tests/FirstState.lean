import Noctium
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.FirstState

open scoped Noctium

noctium_circuit firstStateInputs where
end

noctium_contract KeptOwner where
  cell owner : Bytes32
  constructor(ownerHash : Bytes32) where
    initialize owner := ownerHash
  end
  entry keep uses firstStateInputs where
    read owner as held
  end
end

noctium_contract ClosedOwner where
  cell owner : Bytes32
  constructor(ownerHash : Bytes32) where
    initialize owner := assert(false, "never deploy", ownerHash)
  end
  entry keep uses firstStateInputs where
    read owner as held
  end
end

noctium_contract HashedOwner where
  cell owner : Bytes32
  constructor() where
    initialize owner := persistentHash32(bytes32("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"))
  end
  entry keep uses firstStateInputs where
    read owner as held
  end
end

noctium_contract GivenPoint where
  cell receiver : JubjubPoint
  constructor(receiverKey : JubjubPoint) where
    initialize receiver := receiverKey
  end
  entry keep uses firstStateInputs where
    read receiver as held
  end
end

noctium_contract PromisedOwner where
  cell owner : Bytes32
  constructor(ownerHash : Bytes32) where
    initialize owner := ownerHash
  end
  entry keep uses firstStateInputs where
    read owner as held
  end
end

namespace FirstStateTest
open Noctium Noctium.Verification Noctium.Verification.Entry
open Noctium.Verification.Outcomes (bind_ok)

theorem kept : FirstState KeptOwner fun (ownerHash : List Nat) => {
    allowed := ownerHash.length = 32 ∧ ∀ byte ∈ ownerHash, byte < 256
    ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := by
  refine .of_success ⟨List.replicate 32 0, by simp⟩ ?_ ?_
  · intro ctx _ (hash : List Nat) bytes
    have given : Fits ctx (.bytes 32) hash :=
      fits_bytes.mpr ⟨bytes.1, fun byte inside => Nat.le_of_lt_succ (bytes.2 byte inside)⟩
    exact accept_construction rfl rfl (initializes_cons (known_here given) initializes_nil) rfl
  · intro ctx _ (hash : List Nat) ledger ran
    obtain ⟨_, start, initialized, defaults, writes, _⟩ :=
      (Constructor.run_iff _ _ _ _ _).mp ran
    obtain ⟨_, owner, _⟩ := bind_ok.mp writes
    obtain ⟨held, given, _⟩ := bind_ok.mp owner
    have ⟨found, fits⟩ := ref_ok given
    cases Option.some.inj found
    have bytes := fits_bytes.mp fits
    exact ⟨bytes.1, fun byte inside => Nat.lt_succ_of_le (bytes.2 byte inside)⟩

def answering (digest : List Nat) : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "not used"
  persistentHash32 := fun _ => .ok digest

def zeros := List.replicate 32 0
def ones := List.replicate 32 1

def letters := List.replicate 32 65

theorem hashes_to {env : EvalEnv} (digest : List Nat)
    (bytes : digest.length = 32 ∧ digest.all (· < 256)) :
    (Expr.bytes32Literal letters).persistentHash32.eval (answering digest) env = .ok digest := by
  rw [Expr.eval, known_bytes32Literal (by decide)]
  obtain ⟨length, small⟩ := bytes
  simp_all [bind, Except.bind, evaluatePersistentHash, answering, letters]
  rw [ite_eq_right]
  · rfl
  · rintro ⟨byte, inside, large⟩
    exact absurd (small byte inside) (by omega)

theorem another_ledger_is_refused : ¬FirstState KeptOwner fun (_ : List Nat) => {
    ledger := {cells := [("owner", .bytes 32 zeros)]} } := fun stated => by
  have ran := (stated.2 (answering zeros) rfl ones).1 trivial
  have held := (kept.2 (answering zeros) rfl ones).1 ⟨rfl, by decide⟩
  have cells := congrArg LedgerState.cells (Except.ok.inj (held.symm.trans ran))
  have same : Value.bytes 32 ones = Value.bytes 32 zeros :=
    (Prod.mk.inj (List.cons.inj cells).1).2
  injection same with _ same
  exact absurd same (by decide)

theorem more_than_the_constructor_allows_is_refused :
    ¬FirstState KeptOwner fun (ownerHash : List Nat) => {
      ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := fun stated => by
  have ran := (stated.2 (answering zeros) rfl ([] : List Nat)).1 trivial
  obtain ⟨_, refused⟩ := (kept.2 (answering zeros) rfl ([] : List Nat)).2
    (fun allowed => absurd allowed.1 (by decide))
  cases refused.symm.trans ran

theorem closed_has_no_first_state (deployment : Arguments (parametersOf ClosedOwner) → Deployment) :
    ¬FirstState ClosedOwner deployment := fun stated => by
  obtain ⟨arguments, allowed⟩ := stated.1
  have ran := (stated.2 (answering zeros) rfl arguments).1 allowed
  obtain ⟨_, _, _, _, writes, _⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
  obtain ⟨_, owner, _⟩ := bind_ok.mp writes
  obtain ⟨_, given, _⟩ := bind_ok.mp owner
  rw [Expr.eval, known_bool] at given
  cases given

theorem a_calculated_hash_has_no_first_state
    (deployment : Arguments (parametersOf HashedOwner) → Deployment) :
    ¬FirstState HashedOwner deployment := fun stated => by
  obtain ⟨arguments, allowed⟩ := stated.1
  have left := (stated.2 (answering zeros) rfl arguments).1 allowed
  have right := (stated.2 (answering ones) rfl arguments).1 allowed
  have first : deploy HashedOwner (answering zeros) arguments =
      .ok {cells := [("owner", .bytes 32 zeros)]} :=
    accept_construction rfl rfl
      (initializes_cons (hashes_to zeros (by decide)) initializes_nil) rfl
  have second : deploy HashedOwner (answering ones) arguments =
      .ok {cells := [("owner", .bytes 32 ones)]} :=
    accept_construction rfl rfl
      (initializes_cons (hashes_to ones (by decide)) initializes_nil) rfl
  have cells := congrArg LedgerState.cells
    (Except.ok.inj ((first.symm.trans left).trans (second.symm.trans right).symm))
  have same : Value.bytes 32 zeros = Value.bytes 32 ones :=
    (Prod.mk.inj (List.cons.inj cells).1).2
  injection same with _ same
  exact absurd same (by decide)

theorem a_given_point_has_no_first_state
    (deployment : Arguments (parametersOf GivenPoint) → Deployment) :
    ¬FirstState GivenPoint deployment := fun stated => by
  obtain ⟨arguments, allowed⟩ := stated.1
  have ran := (stated.2 (answering zeros) rfl arguments).1 allowed
  obtain ⟨_, _, _, _, writes, _⟩ := (Constructor.run_iff _ _ _ _ _).mp ran
  obtain ⟨_, receiver, _⟩ := bind_ok.mp writes
  obtain ⟨_, given, _⟩ := bind_ok.mp receiver
  have fits : canonical (answering zeros) .jubjubPoint _ = _root_.Bool.true := (ref_ok given).2
  simp [canonical, answering, Except.isOk, Except.toBool] at fits

theorem promised (assumed : FirstState PromisedOwner fun (ownerHash : List Nat) => {
    ledger := {cells := [("owner", .bytes 32 ownerHash)]} }) :
    FirstState PromisedOwner fun (ownerHash : List Nat) => {
      ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := assumed

end FirstStateTest
