import proofs.EitherKeySource
import tests.EitherKey.Control
import tests.EitherKey.Leak

namespace EitherKeySourcePairs

open EitherKeyRules EitherKeySource
open Noctium.Verification.Entry

local macro "frozen_interface" : tactic => `(tactic|
  exact ⟨rfl, rfl, rfl, List.forall_mem_singleton.mpr rfl,
    List.forall_mem_singleton.mpr ⟨rfl, rfl⟩,
    List.forall_mem_singleton.mpr ⟨rfl, rfl, rfl, rfl⟩⟩)

local macro "frozen_first_state" : tactic => `(tactic| (
  intro ctor made H around A B
  cases made
  have rangeA := fits H around A
  have rangeB := fits H around B
  accept_constructor))

set_option hygiene false in
local macro "opened_stop" : tactic => `(tactic| (
  obtain ⟨A, B, stopped⟩ := stores
  simp only [Bytes32.value] at A B
  obtain ⟨bytes, rfl, good⟩ := run_single (name := "code") (ty := .bytes 32) rfl ran
  open_entry ran
  cases Except.ok.inj ((hashes H around (fitted good)).symm.trans checked_2_hash)
  exact ⟨fitted good, rfl, ⟨checked_1, checked_2.imp Bytes32.ext Bytes32.ext⟩, outputs_are,
    after_is⟩))

set_option hygiene false in
local macro "accepted_stop" : tactic => `(tactic| (
  obtain ⟨A, B, stopped⟩ := stores
  obtain ⟨running, either⟩ := opens
  have rangeA := fits H around s.A
  have rangeB := fits H around s.B
  have rangeCode := fits H around code
  have rangeHash := fits H around (H code)
  have digest := hashes H around code
  have right_code := matches_key either
  accept_entry))

def leak := EitherKeyLeak.entrypoints[0]'(by decide)

theorem leak_stops : StopsByCode leak where
  facts H around s before args outputs after stores ran := by opened_stop
  runs H around s before code stores opens := by accepted_stop

theorem leak_meets_source_rules : SourceRules EitherKeyLeak :=
  source_rules_of (by frozen_interface) (by frozen_first_state) rfl leak_stops

def phrase : Bytes32 where
  bytes := [97, 32, 112, 117, 98, 108, 105, 115, 104, 101, 100, 32, 114, 101, 99, 111, 118, 101,
    114, 121, 32, 99, 111, 100, 101, 0, 0, 0, 0, 0, 0, 0]
  length := rfl
  small := by decide

def control := EitherKeyControl.entrypoints[0]'(by decide)

theorem control_stops : StopsByCode control where
  facts H around s before args outputs after stores ran := by opened_stop
  runs H around s before code stores opens := by
    have published := hashes H around phrase
    have rangePublished := fits H around (H phrase)
    accepted_stop

theorem control_meets_source_rules : SourceRules EitherKeyControl :=
  source_rules_of (by frozen_interface) (by frozen_first_state) rfl control_stops

run_cmd do
  for root in [``leak_stops, ``leak_meets_source_rules, ``control_stops,
      ``control_meets_source_rules] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeySourcePairs
