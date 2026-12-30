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

theorem another_ledger_is_refused : ¬FirstState KeptOwner fun (_ : List Nat) => {
    ledger := {cells := [("owner", .bytes 32 zeros)]} } := fun stated => by
  have ran := (stated.2 (answering zeros) rfl ones).1 trivial
  have held : deploy KeptOwner (answering zeros) ones =
    .ok {cells := [("owner", .bytes 32 ones)]} := rfl
  rw [held] at ran
  exact absurd (Except.ok.inj ran) (by decide +kernel)

theorem more_than_the_constructor_allows_is_refused :
    ¬FirstState KeptOwner fun (ownerHash : List Nat) => {
      ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := fun stated => by
  have ran := (stated.2 (answering zeros) rfl []).1 trivial
  have refused : ∃ reason, deploy KeptOwner (answering zeros) [] = .error reason := ⟨_, rfl⟩
  obtain ⟨_, refused⟩ := refused
  rw [refused] at ran
  cases ran

theorem closed_has_no_first_state (deployment : Arguments (parametersOf ClosedOwner) → Deployment) :
    ¬FirstState ClosedOwner deployment := fun stated => by
  obtain ⟨given, allowed⟩ := stated.1
  have ran := (stated.2 (answering zeros) rfl given).1 allowed
  have refused : ∃ reason, deploy ClosedOwner (answering zeros) given = .error reason := ⟨_, rfl⟩
  obtain ⟨_, refused⟩ := refused
  rw [refused] at ran
  cases ran

theorem a_state_that_depends_on_the_context_has_no_first_state
    (deployment : Arguments (parametersOf HashedOwner) → Deployment) :
    ¬FirstState HashedOwner deployment := fun stated => by
  obtain ⟨given, allowed⟩ := stated.1
  have left := (stated.2 (answering zeros) rfl given).1 allowed
  have right := (stated.2 (answering ones) rfl given).1 allowed
  have first : deploy HashedOwner (answering zeros) given =
    .ok {cells := [("owner", .bytes 32 zeros)]} := rfl
  have second : deploy HashedOwner (answering ones) given =
    .ok {cells := [("owner", .bytes 32 ones)]} := rfl
  rw [first] at left
  rw [second] at right
  exact absurd (Except.ok.inj (left.trans right.symm)) (by decide +kernel)

theorem promised (assumed : FirstState PromisedOwner fun (ownerHash : List Nat) => {
    ledger := {cells := [("owner", .bytes 32 ownerHash)]} }) :
    FirstState PromisedOwner fun (ownerHash : List Nat) => {
      ledger := {cells := [("owner", .bytes 32 ownerHash)]} } := assumed

end FirstStateTest
