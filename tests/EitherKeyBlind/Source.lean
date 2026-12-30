import tests.EitherKeyBlind.Contract
import proofs.EitherKeySource

namespace BlindSource

open EitherKeyRules EitherKeySource Noctium.Verification.Entry

def stop := EmergencyStop.entrypoints[0]'(by decide)

theorem stop_facts : StopsByCode stop "success" where
  facts H around s before args outputs after stores ran := by
    obtain ⟨A, B, stopped⟩ := stores
    simp only [Bytes32.value] at A B
    obtain ⟨bytes, rfl, good⟩ := run_single (name := "code") (ty := .bytes 32) rfl ran
    open_entry ran
    cases Except.ok.inj ((hashes H around (fitted good)).symm.trans checked_2_hash)
    exact ⟨fitted good, rfl, ⟨checked_1, checked_2.imp Bytes32.ext Bytes32.ext⟩, outputs_are,
      after_is⟩
  runs H around s before code stores opens := by
    obtain ⟨A, B, stopped⟩ := stores
    obtain ⟨running, either⟩ := opens
    have rangeA := fits H around s.A
    have rangeB := fits H around s.B
    have rangeCode := fits H around code
    have rangeHash := fits H around (H code)
    have digest := hashes H around code
    have right_code := matches_key either
    accept_entry

theorem interface : Interface EmergencyStop where
  state := rfl
  constructor := rfl
  exports := rfl
  inputs := List.forall_mem_singleton.mpr rfl
  promoted := List.forall_mem_singleton.mpr ⟨rfl, rfl⟩
  returns := List.forall_mem_singleton.mpr ⟨rfl, rfl, rfl, rfl⟩

theorem first_state : FirstState EmergencyStop := by
  intro ctor made H around A B
  cases made
  have rangeA := fits H around A
  have rangeB := fits H around B
  accept_constructor

theorem source_rules : SourceRules EmergencyStop :=
  source_rules_of interface first_state rfl stop_facts

end BlindSource
