import tests.CellSwitch.SwitchOn

namespace SwitchProof
open EitherKeyRules (Bytes32 CodeHash context secretTape Run)
open Noctium.Verification.NativeRelation (Hash one)
open CellTrace

def switched (s : State) : State := ⟨s.lock, true, 5⟩

def Opens (H : CodeHash) (s : State) (code : Bytes32) : Prop :=
  H code = s.lock ∧ s.opened = false

theorem succeeds {H : CodeHash} {s : State} {env results next}
    (ran : switchOn.run (context H) env (ledger s) = .ok (results, next)) :
    ∃ code : Bytes32, env = [("code", .bytes 32 code.bytes)] ∧ Opens H s code ∧
      results.map Prod.snd = [] ∧ (fields (switched s)).Fit ∧ (fields (switched s)).In next := by
  obtain ⟨code, rfl⟩ := one_code (name := "code") rfl ran
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  open_entry ran
  refine ⟨code, rfl, ⟨Bytes32.ext checked_1, checked_2⟩, by rw [outputs_are]; rfl,
    fit _ (show 5 ≤ 255 by decide), ?_⟩
  rw [after_is]
  simp [Fields.In, fields, Held.In, switched, lock]

theorem accepts (H : CodeHash) (s : State) (small : s.level ≤ 255) (code : Bytes32)
    (opens : Opens H s code) :
    ∃ result, switchOn.run (context H) [("code", .bytes 32 code.bytes)] (ledger s) =
      .ok result := by
  obtain ⟨same, closed⟩ := opens
  have field : (context H).modulus = Noctium.Field.modulus := rfl
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have opened : (ledger s).cells.lookup "opened" = some (.bool s.opened) := rfl
  have fitsCode := fits_code (context H) code
  have fitsHash := fits_code (context H) (H code)
  have fitsLock := fits_code (context H) s.lock
  have fitsLevel := fits_number field small (by decide)
  have fitsFive := fits_number field (maximum := 255) (value := 5) (by decide) (by decide)
  have right : ((H code).bytes == s.lock.bytes) = true := by simp [same]
  accept_entry

theorem switch_rule (H : CodeHash) (hash : Hash) (s : State) (small : s.level ≤ 255)
    (run : Run) : Runs SwitchOnBytes.circuit (context H) hash (nodes s) run ↔
      ∃ code, Opens H s code ∧
        run = ⟨secretTape code, holds (nodes (switched s)), [],
          publicView (nodes s) (nodes (switched s))⟩ := by
  have call := exactCall (ctx := context H) (hash := hash) (before := ledger s) (run := run) s rfl
    (context_law H) rfl (encode_fields (declared s) (fit s small) (start s))
  refine (circuit_rule call
    (fun code => [("code", .bytes 32 code.bytes)]) (Opens H s) (fun _ => fields (switched s))
    (fun _ => []) distinct_codes (fun _ => declared _)
    ?successful ?accepted).trans ?readable
  case successful => exact succeeds
  case accepted => exact accepts H s small
  case readable =>
    have tape := code_tape (inputs := switchOn.circuit.inputs) (name := "code") rfl
    simp only [tape]
    rfl

theorem opens_once (H : CodeHash) (hash : Hash) (s : State) (run : Run) :
    ¬ Runs SwitchOnBytes.circuit (context H) hash (nodes (switched s)) run := by
  rw [switch_rule H hash (switched s) (show 5 ≤ 255 by decide) run]
  rintro ⟨_, opens, _⟩
  cases opens.2

run_cmd CellTrace.checkAxioms [``exactCall, ``switch_rule, ``opens_once]

end SwitchProof
