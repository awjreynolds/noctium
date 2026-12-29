import proofs.EitherKeyCircuit
import tests.EitherKey.ControlKernel
import tests.EitherKey.EachHash
import tests.EitherKey.SourcePairs

namespace EitherKeyControlRules

open EitherKeyCircuit EitherKeyControlKernel EitherKeyRules
open EitherKeyAddedAfterFreeze
open EitherKeyLiterals (control controlStop)
open EitherKeySourcePairs (phrase)
open EitherKeyView (digest flag operations_run readSlot reads_first reads_second reads_third slots
  writeSlot writes)
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Cell Machine Op decode execute execute_run impactRow published readRow
  returnRow run run_append unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (Holds Step consumed digest_limbs inputNames)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

theorem shape {rows : List Step} (found : unsharedRows control = .ok rows) :
    rows.filterMap impactRow =
        before.map (always, ·) ++ (again.map (guarded, ·) ++ (after "%v84").map (always, ·)) ∧
      inputNames .public rows = reads ∧ (∀ row ∈ guardRows, row ∈ rows) ∧
      returnRow rows = [.immediate one] := by
  have facts := decoded
  rw [found] at facts
  exact of_decide_eq_true facts

theorem guard_value {H : CodeHash} {hash : Hash} {w : Witness}
    (holds : ∀ row ∈ guardRows, Holds (context H) hash w row) :
    w.native "%v84" = one ∧ (w.native "%v5" = one ↔
      w.native "%input__noctium_bytes_a_0" = scalar (high (H phrase).bytes) ∧
        w.native "%input__noctium_bytes_a_1" = scalar (low (H phrase).bytes)) := by
  simp only [guardRows, List.forall_mem_cons] at holds
  obtain ⟨hashed, split_, first, second, both, written, _⟩ := holds
  obtain ⟨bytes, packed, digested, _⟩ := hashed
  have text : OpenZeppelinPort.ConfidentialTokenMintNativeMeaning.preimage [.bytes32]
      (phraseFields.map (·.read w.native)) = some phrase.bytes := by
    change OpenZeppelinPort.ConfidentialTokenMintNativeMeaning.preimage [.bytes32]
      [scalar 0, scalar 636449936915013824340599976237034494474330266633071838109793] = _
    decide +kernel
  cases Option.some.inj (text.symm.trans packed)
  have output := Except.ok.inj ((EitherKeySource.hashes H phrase).symm.trans digested)
  obtain ⟨_, small, _, limbs⟩ := split_
  obtain ⟨lo, hi⟩ := digest_limbs small limbs
  rw [← output] at lo hi
  have first : w.native "%v3" = bit (decide (_ = w.native "%v2")) := first
  have second : w.native "%v4" = bit (decide (_ = w.native "%v1")) := second
  have both : w.native "%v5" = if w.native "%v3" = one then w.native "%v4" else zero := both.2
  refine ⟨written.2, ?_⟩
  rw [both, first, second, hi, lo]
  by_cases a : w.native "%input__noctium_bytes_a_0" = scalar (high (H phrase).bytes) <;>
    by_cases b : w.native "%input__noctium_bytes_a_1" = scalar (low (H phrase).bytes) <;>
    simp [bit, Operand.read, a, b, Noctium.Verification.NativeRelation.zero_ne_one]

theorem active_rows {w : Witness} {g : Operand} (active : g.read w.native = one)
    (rows : List (List Operand)) :
    (rows.map (g, ·)).filterMap (readRow w) = rows.map (·.map (·.read w.native)) ∧
      (rows.map (g, ·)).flatMap (padded w) = (rows.map (·.map (·.read w.native))).flatten := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rows ih =>
    have read : readRow w (g, row) = some (row.map (·.read w.native)) := ite_eq_left active
    have shown : padded w (g, row) = row.map (·.read w.native) := ite_eq_left active
    exact ⟨by rw [List.map_cons, List.filterMap_cons_some read, ih.1]; rfl,
      by rw [List.map_cons, List.flatMap_cons, shown, ih.2]; rfl⟩

theorem skipped_rows {w : Witness} {g : Operand} (skipped : g.read w.native ≠ one)
    (rows : List (List Operand)) :
    (rows.map (g, ·)).filterMap (readRow w) = [] ∧
      (rows.map (g, ·)).flatMap (padded w) = rows.flatMap (List.replicate ·.length zero) := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rows ih =>
    have read : readRow w (g, row) = none := ite_eq_right skipped
    have shown : padded w (g, row) = List.replicate row.length zero := ite_eq_right skipped
    exact ⟨by rw [List.map_cons, List.filterMap_cons_none read, ih.1],
      by rw [List.map_cons, List.flatMap_cons, shown, ih.2]; rfl⟩

def stateReads (s : Switch) : List Scalar :=
  [scalar (high s.A.bytes), scalar (low s.A.bytes), scalar (high s.B.bytes),
    scalar (low s.B.bytes), bit s.stopped]

def readFields (i : Nat) (c : Cell) : List Scalar :=
  [scalar 0x30, scalar 0x50, scalar 1, scalar 1, scalar i, scalar 0x0c] ++ c.fields

def writeFields : List Scalar :=
  [0x10, 1, 1, 1, 2, 0x11, 1, 1, 1, 1, 0x91].map scalar

def view (H : CodeHash) (s : Switch) : View where
  reads := stateReads s ++ if (H phrase).bytes = s.A.bytes then [bit s.stopped] else []
  fields := readFields 0 (digest (scalar (high s.A.bytes)) (scalar (low s.A.bytes))) ++
    (readFields 1 (digest (scalar (high s.B.bytes)) (scalar (low s.B.bytes))) ++
      (readFields 2 (flag (bit s.stopped)) ++
        ((if (H phrase).bytes = s.A.bytes then readFields 2 (flag (bit s.stopped))
          else List.replicate 9 zero) ++ writeFields)))

theorem state_reads {a b c : Cell} {a₀ a₁ b₀ b₁ already : Scalar} {rest : List Op} {m : Machine}
    (ran : run (readSlot 0 (digest a₀ a₁) ++ (readSlot 1 (digest b₀ b₁) ++
      (readSlot 2 (flag already) ++ rest))) (slots a b c) = some m) :
    a = digest a₀ a₁ ∧ b = digest b₀ b₁ ∧ c = flag already ∧ run rest (slots a b c) = some m := by
  rw [run_append, reads_first] at ran
  split at ran <;> try contradiction
  rename_i first
  rw [Option.bind_some, run_append, reads_second] at ran
  split at ran <;> try contradiction
  rename_i second
  rw [Option.bind_some, run_append, reads_third] at ran
  split at ran <;> try contradiction
  rename_i third
  exact ⟨first, second, third, ran⟩

def readGroups (i : Nat) (value : List Scalar) : List (List Scalar) :=
  [[scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar i], scalar 0x0c :: scalar 1 :: value]

def groups (a₀ a₁ b₀ b₁ already : Scalar) (more : List (List Scalar)) (written : Scalar) :
    List (List Scalar) :=
  readGroups 0 [scalar 32, a₀, a₁] ++ (readGroups 1 [scalar 32, b₀, b₁] ++
    (readGroups 2 [scalar 1, already] ++ (more ++
      [[scalar 0x10, scalar 1, scalar 1, scalar 1, scalar 2],
        [scalar 0x11, scalar 1, scalar 1, scalar 1, written], [scalar 0x91]])))

theorem decodes_active (a₀ a₁ b₀ b₁ already again written : Scalar) :
    (groups a₀ a₁ b₀ b₁ already (readGroups 2 [scalar 1, again]) written).mapM decode =
      some (readSlot 0 (digest a₀ a₁) ++ (readSlot 1 (digest b₀ b₁) ++
        (readSlot 2 (flag already) ++ (readSlot 2 (flag again) ++ writeSlot written)))) := rfl

theorem decodes_skipped (a₀ a₁ b₀ b₁ already written : Scalar) :
    (groups a₀ a₁ b₀ b₁ already [] written).mapM decode =
      some (readSlot 0 (digest a₀ a₁) ++ (readSlot 1 (digest b₀ b₁) ++
        (readSlot 2 (flag already) ++ writeSlot written))) := rfl

theorem fixed {H : CodeHash} {hash : Hash} {s : Switch} {rows : List Step} {w : Witness}
    {m : Machine} (found : unsharedRows control = .ok rows)
    (holds : ∀ row ∈ rows, Holds (context H) hash w row)
    (ran : execute (published w rows) (machine s) = some m) :
    viewOf rows w = view H s ∧ m = machine s.stop := by
  obtain ⟨impacts, names, listed, _⟩ := shape found
  obtain ⟨written, chosen⟩ := guard_value fun row inside => holds row (listed row inside)
  have front := active_rows (w := w) (g := always) rfl before
  have back := active_rows (w := w) (g := always) rfl (after "%v84")
  have same : (w.native "%input__noctium_bytes_a_0" = scalar (high s.A.bytes) ∧
      w.native "%input__noctium_bytes_a_1" = scalar (low s.A.bytes)) →
      (w.native "%v5" = one ↔ (H phrase).bytes = s.A.bytes) := by
    rintro ⟨hi, lo⟩
    rw [chosen, hi, lo]
    constructor
    · rintro ⟨hi, lo⟩
      exact Noctium.EffectCall.digest_inj ⟨(H phrase).length, (H phrase).small⟩
        ⟨s.A.length, s.A.small⟩ hi.symm lo.symm
    · intro equal
      rw [equal]
      exact ⟨rfl, rfl⟩
  have first := ran
  rw [published, impacts, List.filterMap_append, List.filterMap_append, front.1, back.1] at first
  by_cases active : w.native "%v5" = one
  · have middle := active_rows (w := w) (g := guarded) active again
    rw [middle.1] at first
    change execute (groups (w.native "%input__noctium_bytes_a_0")
      (w.native "%input__noctium_bytes_a_1") (w.native "%input__noctium_bytes_b_0")
      (w.native "%input__noctium_bytes_b_1") (w.native "%input_already")
      (readGroups 2 [scalar 1, w.native "%input_again"]) (w.native "%v84")) _ =
      some m at first
    rw [execute_run (decodes_active ..)] at first
    obtain ⟨a, b, c, first⟩ := state_reads (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
      (c := ⟨[scalar 1], _⟩) first
    rw [run_append, reads_third] at first
    split at first
    case isFalse => cases first
    rename_i repeated
    rw [Option.bind_some, writes, written] at first
    simp only [digest, flag, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at a b c repeated
    have equal := (same ⟨a.1.symm, a.2.symm⟩).mp active
    refine ⟨?_, (Option.some.inj first).symm⟩
    rw [viewOf, impacts, names, List.flatMap_append, List.flatMap_append, front.2, middle.2, back.2,
      view, ite_eq_left equal, ite_eq_left equal, stateReads, a.1, a.2, b.1, b.2, repeated]
    have seen : consumed w.native reads = [w.native "%input__noctium_bytes_a_0",
        w.native "%input__noctium_bytes_a_1", w.native "%input__noctium_bytes_b_0",
        w.native "%input__noctium_bytes_b_1", w.native "%input_already",
        w.native "%input_again"] := by
      simp [consumed, reads, active]
    rw [seen, ← c, repeated]
    simp only [before, again, after, fields, List.map_cons, List.map_nil, List.map_append,
      Operand.read, written, ← c, repeated]
    rfl
  · have middle := skipped_rows (w := w) (g := guarded) active again
    rw [middle.1] at first
    change execute (groups (w.native "%input__noctium_bytes_a_0")
      (w.native "%input__noctium_bytes_a_1") (w.native "%input__noctium_bytes_b_0")
      (w.native "%input__noctium_bytes_b_1") (w.native "%input_already") [] (w.native "%v84")) _ =
      some m at first
    rw [execute_run (decodes_skipped ..)] at first
    obtain ⟨a, b, c, first⟩ := state_reads (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
      (c := ⟨[scalar 1], _⟩) first
    rw [writes, written] at first
    simp only [digest, flag, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at a b c
    have other := fun equal => active ((same ⟨a.1.symm, a.2.symm⟩).mpr equal)
    refine ⟨?_, (Option.some.inj first).symm⟩
    rw [viewOf, impacts, names, List.flatMap_append, List.flatMap_append, front.2, middle.2, back.2,
      view, ite_eq_right other, ite_eq_right other, stateReads, a.1, a.2, b.1, b.2, c]
    have seen : consumed w.native reads = [w.native "%input__noctium_bytes_a_0",
        w.native "%input__noctium_bytes_a_1", w.native "%input__noctium_bytes_b_0",
        w.native "%input__noctium_bytes_b_1", w.native "%input_already"] := by
      simp [consumed, reads, active]
    rw [seen]
    simp only [before, after, fields, List.map_cons, List.map_nil, List.map_append, Operand.read,
      written]
    rfl

theorem c : EveryRunOnlyStops control := by
  rintro H hash s run ⟨rows, w, found, holds, _, ran, returned, _⟩
  refine ⟨(fixed found holds ran).2, ?_⟩
  rw [returned, (shape found).2.2.2]
  rfl

theorem joined : Joined EitherKeyControl.state controlStop control :=
  ⟨checked, state_encoded rfl, secret_taped rfl,
    EitherKeySourcePairs.control_meets_source_rules.accepts _ (List.getElem_mem _)⟩

theorem a : EveryRunHasOpeningCode control := joined.run_has_code c
theorem b : EveryOpeningCodeRuns control := joined.code_has_run

theorem viewed {H : CodeHash} {hash : Hash} {s : Switch} {run : Run}
    (runs : Runs control H hash s run) : run.view = view H s := by
  obtain ⟨rows, w, found, holds, _, ran, _, seen⟩ := runs
  exact seen.trans (fixed found holds ran).1

theorem d_for_each_hash : ViewDependsOnStateForEachHash control :=
  fun H => ⟨view H, fun _ _ _ runs => viewed runs⟩

def start : Switch := EitherKeyLiterals.start
def toA : CodeHash := fun _ => start.A
def toB : CodeHash := fun _ => start.B

theorem two_views (hash : Hash) (code : Bytes32) : ∃ left right,
    Runs control toA hash start left ∧ Runs control toB hash start right ∧
      left.secrets = secretTape code ∧ right.secrets = secretTape code ∧
      left.view.reads.length = 6 ∧ right.view.reads.length = 5 := by
  obtain ⟨left, one_, secret⟩ := b toA hash start code ⟨rfl, .inl rfl⟩
  obtain ⟨right, other, hidden⟩ := b toB hash start code ⟨rfl, .inr rfl⟩
  refine ⟨left, right, one_, other, secret, hidden, ?_, ?_⟩
  · rw [viewed one_]; decide +kernel
  · rw [viewed other]; decide +kernel

theorem d_as_frozen_fails : ¬ ViewDependsOnStateAlone control := by
  intro rule
  obtain ⟨left, right, one_, other, _, _, six, five⟩ := two_views (fun _ => one) start.A
  rw [same_view rule one_ other, five] at six
  cases six

theorem control_judged : SourceRules EitherKeyControl ∧ EveryRunHasOpeningCode control ∧
    EveryOpeningCodeRuns control ∧ EveryRunOnlyStops control ∧ ¬ ViewDependsOnStateAlone control ∧
    ViewDependsOnStateForEachHash control :=
  ⟨EitherKeySourcePairs.control_meets_source_rules, a, b, c, d_as_frozen_fails, d_for_each_hash⟩

run_cmd do
  for root in [``checked, ``a, ``b, ``c, ``d_for_each_hash, ``two_views, ``d_as_frozen_fails, ``control_judged] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeyControlRules
