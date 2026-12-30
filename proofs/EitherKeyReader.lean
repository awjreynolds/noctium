import proofs.EffectCallFlat
import proofs.EitherKeyView

namespace EitherKeyReader

open EitherKeyRules
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Machine Op Padded decode execute impactRow published readFirst
  readFirst_groups readFlat readFlat_padded readRow run run_cons step unsharedRows)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

def labelled (w : Witness) (row : Operand × List Operand) : List Scalar × Option Op :=
  (padded w row, (readRow w row).bind decode)

theorem labels {w : Witness} {rows : List (Operand × List Operand)} {m final : Machine}
    (ran : execute (rows.filterMap (readRow w)) m = some final) :
    (∀ row ∈ rows.map (labelled w), Padded row.1 row.2) ∧
      run (rows.filterMap fun row => (labelled w row).2) m = some final := by
  induction rows generalizing m with
  | nil => exact ⟨nofun, ran⟩
  | cons row rows ih =>
    by_cases active : row.1.read w.native = one
    · have here : readRow w row = some (row.2.map (·.read w.native)) := ite_eq_left active
      have shown : padded w row = row.2.map (·.read w.native) := ite_eq_left active
      rw [List.filterMap_cons_some here, execute, List.foldlM_cons] at ran
      obtain ⟨next, moved, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨op, found, moved⟩ := Option.bind_eq_some_iff.mp moved
      have label : labelled w row = (row.2.map (·.read w.native), some op) := by
        rw [labelled, shown, here, Option.bind_some, found]
      obtain ⟨others, rest⟩ := ih ran
      refine ⟨List.forall_mem_cons.mpr ⟨label ▸ .active found, others⟩, ?_⟩
      rw [List.filterMap_cons_some (f := fun row => (labelled w row).2)
        (congrArg Prod.snd label), run_cons, moved]
      exact rest
    · have here : readRow w row = none := ite_eq_right active
      have shown : padded w row = List.replicate row.2.length zero := ite_eq_right active
      have label : labelled w row = (List.replicate row.2.length zero, none) := by
        rw [labelled, shown, here, Option.bind_none]
      rw [List.filterMap_cons_none here] at ran
      obtain ⟨others, rest⟩ := ih ran
      refine ⟨List.forall_mem_cons.mpr ⟨label ▸ .skipped _, others⟩, ?_⟩
      rw [List.filterMap_cons_none (f := fun row => (labelled w row).2)
        (congrArg Prod.snd label)]
      exact rest

variable {circuit : ArtifactBytes.Bytes} {H : CodeHash} {hash : Hash} {s : Switch} {call : Run}

theorem fields_alone (ran : Runs circuit H hash s call) : ∃ ops,
    (∀ tail, readFlat (call.view.fields ++ tail) = (readFlat tail).map (ops ++ ·)) ∧
      readFlat call.view.fields = some ops ∧ run ops (machine s) = some call.final := by
  obtain ⟨rows, w, _, _, _, moved, _, seen⟩ := ran
  obtain ⟨each, last⟩ := labels moved
  have fields : call.view.fields = ((rows.filterMap impactRow).map (labelled w)).flatMap (·.1) := by
    rw [seen, List.flatMap_map]
    rfl
  have front (tail : List Scalar) := readFlat_padded each tail
  rw [← fields, List.filterMap_map] at front
  refine ⟨_, front, ?_, last⟩
  have whole := front []
  rw [List.append_nil] at whole
  rw [whole, readFlat, Option.map_some, List.append_nil]

theorem final_from_fields (ran : Runs circuit H hash s call) :
    (readFlat call.view.fields).bind (run · (machine s)) = some call.final := by
  obtain ⟨_, _, found, last⟩ := fields_alone ran
  rw [found]
  exact last

def operationsOf (s : Switch) : List Op :=
  EitherKeyView.operations (scalar (high s.A.bytes)) (scalar (low s.A.bytes))
    (scalar (high s.B.bytes)) (scalar (low s.B.bytes)) (bit s.stopped) one

example (s : Switch) : operationsOf s =
    [.dup, .index false [⟨[scalar 1], [scalar 0]⟩],
      .popeq ⟨[scalar 32], [scalar (high s.A.bytes), scalar (low s.A.bytes)]⟩,
      .dup, .index false [⟨[scalar 1], [scalar 1]⟩],
      .popeq ⟨[scalar 32], [scalar (high s.B.bytes), scalar (low s.B.bytes)]⟩,
      .dup, .index false [⟨[scalar 1], [scalar 2]⟩], .popeq ⟨[scalar 1], [bit s.stopped]⟩,
      .push false (.cell ⟨[scalar 1], [scalar 2]⟩), .push true (.cell ⟨[scalar 1], [one]⟩),
      .insert 1] := rfl

theorem stop_operations (s : Switch) (tail : List Scalar) :
    readFirst 12 ((EitherKeyView.view s).fields ++ tail) = some (operationsOf s, tail) :=
  readFirst_groups (EitherKeyView.decodes ..) tail

theorem stop_run_operations (ran : Runs EitherKeyBytes.circuit H hash s call)
    (tail : List Scalar) : readFirst 12 (call.view.fields ++ tail) =
      some (operationsOf s, tail) := by
  obtain ⟨rows, w, found, holds, _, moved, _, seen⟩ := ran
  rw [seen, (EitherKeyView.fixed found holds moved).2.1]
  exact stop_operations s tail

example (s : Switch) : readFirst 12 ((EitherKeyView.view s).fields ++ [zero, scalar 0x0c]) =
    some (operationsOf s, [zero, scalar 0x0c]) := stop_operations s _

private theorem decoded_active {groups : List (List Scalar)} {ops : List Op}
    (found : groups.mapM decode = some ops) : ∀ fields ∈ groups, Padded fields (decode fields) := by
  induction groups generalizing ops with
  | nil => simp
  | cons fields rest ih =>
    rw [List.mapM_cons] at found
    obtain ⟨op, first, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨others, more, _⟩ := Option.bind_eq_some_iff.mp found
    exact List.forall_mem_cons.mpr ⟨by rw [first]; exact .active first, ih more⟩

example (s : Switch) : readFlat ((EitherKeyView.view s).fields ++ [scalar 0x0c]) = none ∧
    (EitherKeyView.view s).fields.length = 40 := by
  constructor
  · have parts := readFlat_padded (rows := (EitherKeyView.fixedGroups s).map fun fields =>
      (fields, decode fields)) ?_ [scalar 0x0c]
    · rw [List.flatMap_map] at parts
      have end_ : readFlat [scalar 0x0c] = none := by
        rw [readFlat, ite_eq_right (by decide)]
        rfl
      rw [end_] at parts
      exact parts
    · intro row inside
      obtain ⟨fields, listed, rfl⟩ := List.mem_map.mp inside
      exact decoded_active (groups := EitherKeyView.fixedGroups s)
        (EitherKeyView.decodes ..) fields listed
  · rfl

end EitherKeyReader
