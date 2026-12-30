import tests.CellGate.Circuit

namespace GateProof
open EitherKeyRules (Bytes32 CodeHash context secretTape Run)
open Noctium.Verification.NativeRelation (Hash scalar)
open CellTrace

def entered (s : State) : State := ⟨s.lock, s.visits + 1⟩

def Opens (H : CodeHash) (s : State) (code : Bytes32) : Prop :=
  H code = s.lock ∧ s.visits < 1000

theorem succeeds {H : CodeHash} {s : State} {env results next}
    (ran : enter.run (context H) env (ledger s) = .ok (results, next)) :
    ∃ code : Bytes32, env = [("code", .bytes 32 code.bytes)] ∧ Opens H s code ∧
      results.map Prod.snd = [.uint 4294967295 (s.visits + 1)] ∧
      (fields (entered s)).Fit ∧ (fields (entered s)).In next := by
  obtain ⟨code, rfl⟩ := one_code (name := "code") rfl ran
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have visits : (ledger s).cells.lookup "visits" = some (.uint 4294967295 s.visits) := rfl
  open_entry ran
  refine ⟨code, rfl, ⟨Bytes32.ext checked_1.1, checked_1.2⟩, by rw [outputs_are]; rfl,
    fit _ (by simp only [entered]; omega), ?_⟩
  rw [after_is]
  simp [Fields.In, fields, Held.In, entered, lock]

theorem accepts (H : CodeHash) (s : State) (code : Bytes32) (opens : Opens H s code) :
    ∃ result, enter.run (context H) [("code", .bytes 32 code.bytes)] (ledger s) = .ok result := by
  obtain ⟨same, room⟩ := opens
  have field : (context H).modulus = Noctium.Field.modulus := rfl
  have hash := hashed H code
  have lock : (ledger s).cells.lookup "lock" = some (.bytes 32 s.lock.bytes) := rfl
  have visits : (ledger s).cells.lookup "visits" = some (.uint 4294967295 s.visits) := rfl
  have fitsCode := fits_code (context H) code
  have fitsHash := fits_code (context H) (H code)
  have fitsLock := fits_code (context H) s.lock
  have fitsNow := fits_number field (maximum := 4294967295) (value := s.visits) (by omega)
    (by decide)
  have fitsNext := fits_number field (maximum := 4294967295) (value := s.visits + 1) (by omega)
    (by decide)
  have fitsSum := fits_number field (maximum := 4294967296) (value := s.visits + 1) (by omega)
    (by decide)
  have good : ((H code).bytes == s.lock.bytes && decide (s.visits < 1000)) = true := by
    simp [same, room]
  accept_entry

theorem enter_rule (H : CodeHash) (hash : Hash) (s : State) (small : s.visits ≤ 4294967295)
    (run : Run) : Runs EnterBytes.circuit (context H) hash (nodes s) run ↔
      ∃ code, Opens H s code ∧
        run = ⟨secretTape code, holds (nodes (entered s)), [scalar (s.visits + 1)],
          publicView (nodes s) (nodes (entered s))⟩ := by
  have call := exactCall (ctx := context H) (hash := hash) (before := ledger s) (run := run) s rfl
    (context_law H) rfl (encode_fields (declared s) (fit s small) (start s))
  refine (circuit_rule call
    (fun code => [("code", .bytes 32 code.bytes)]) (Opens H s) (fun _ => fields (entered s))
    (fun _ => [.uint 4294967295 (s.visits + 1)]) distinct_codes (fun _ => declared _)
    ?successful ?accepted).trans ?readable
  case successful => exact succeeds
  case accepted => exact accepts H s
  case readable =>
    have tape := code_tape (inputs := enter.circuit.inputs) (name := "code") rfl
    simp only [tape]
    rfl

theorem wrong_code_refused (H : CodeHash) (hash : Hash) (s : State)
    (small : s.visits ≤ 4294967295) (code : Bytes32) (wrong : H code ≠ s.lock) (run : Run)
    (used : run.secrets = secretTape code) :
    ¬ Runs EnterBytes.circuit (context H) hash (nodes s) run := by
  rw [enter_rule H hash s small run]
  rintro ⟨other, opens, rfl⟩
  exact wrong (same_code used ▸ opens.1)

run_cmd CellTrace.checkAxioms [``exactCall, ``enter_rule, ``wrong_code_refused]

end GateProof
