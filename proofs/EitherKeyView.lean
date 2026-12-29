import proofs.EitherKeyKernel
import proofs.EitherKeyRules

namespace EitherKeyView

open EitherKeyBytes (circuit)
open EitherKeyKernel EitherKeyRules
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Cell Machine Node Op decode execute execute_run impactRow published
  readRow returnRow run run_append unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

theorem shape {rows : List Constraint} (found : unsharedRows circuit = .ok rows) :
    rows.filterMap impactRow = impacts ∧ inputNames .public rows = reads ∧
      constantWrite ∈ rows ∧ returnRow rows = [.immediate one] := by
  have facts := decoded
  rw [found] at facts
  exact of_decide_eq_true facts

def digest (hi lo : Scalar) : Cell := ⟨[scalar 32], [hi, lo]⟩
def flag (value : Scalar) : Cell := ⟨[scalar 1], [value]⟩

def readSlot (i : Nat) (c : Cell) : List Op := [.dup, .index false [flag (scalar i)], .popeq c]

def writeSlot (value : Scalar) : List Op :=
  [.push false (.cell (flag (scalar 2))), .push true (.cell (flag value)), .insert 1]

def operations (a₀ a₁ b₀ b₁ already written : Scalar) : List Op :=
  readSlot 0 (digest a₀ a₁) ++ (readSlot 1 (digest b₀ b₁) ++
    (readSlot 2 (flag already) ++ writeSlot written))

def fieldsOf (a₀ a₁ b₀ b₁ already written : Scalar) : List (List Scalar) :=
  [[scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 0],
    [scalar 0x0c, scalar 1, scalar 32, a₀, a₁],
    [scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 1],
    [scalar 0x0c, scalar 1, scalar 32, b₀, b₁],
    [scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 2],
    [scalar 0x0c, scalar 1, scalar 1, already],
    [scalar 0x10, scalar 1, scalar 1, scalar 1, scalar 2],
    [scalar 0x11, scalar 1, scalar 1, scalar 1, written], [scalar 0x91]]

theorem decodes (a₀ a₁ b₀ b₁ already written : Scalar) :
    (fieldsOf a₀ a₁ b₀ b₁ already written).mapM decode =
      some (operations a₀ a₁ b₀ b₁ already written) := rfl

def slots (a b c : Cell) : Machine := ⟨[(true, .array [.cell a, .cell b, .cell c])], [], 0⟩

theorem reads_first (a b c d : Cell) :
    run (readSlot 0 d) (slots a b c) = if a = d then some (slots a b c) else none := by
  change (if a = d then some (slots a b c) else none).bind some = _
  split <;> rfl

theorem reads_second (a b c d : Cell) :
    run (readSlot 1 d) (slots a b c) = if b = d then some (slots a b c) else none := by
  change (if b = d then some (slots a b c) else none).bind some = _
  split <;> rfl

theorem reads_third (a b c d : Cell) :
    run (readSlot 2 d) (slots a b c) = if c = d then some (slots a b c) else none := by
  change (if c = d then some (slots a b c) else none).bind some = _
  split <;> rfl

theorem writes (a b c : Cell) (value : Scalar) :
    run (writeSlot value) (slots a b c) = some (slots a b (flag value)) := rfl

theorem operations_run {a b c : Cell} {a₀ a₁ b₀ b₁ already written : Scalar} {m : Machine}
    (ran : run (operations a₀ a₁ b₀ b₁ already written) (slots a b c) = some m) :
    a = digest a₀ a₁ ∧ b = digest b₀ b₁ ∧ c = flag already ∧ m = slots a b (flag written) := by
  rw [operations, run_append, reads_first] at ran
  split at ran <;> try contradiction
  rename_i first
  rw [Option.bind_some, run_append, reads_second] at ran
  split at ran <;> try contradiction
  rename_i second
  rw [Option.bind_some, run_append, reads_third] at ran
  split at ran <;> try contradiction
  rename_i third
  rw [Option.bind_some, writes] at ran
  exact ⟨first, second, third, (Option.some.inj ran).symm⟩

def fixedGroups (s : Switch) : List (List Scalar) :=
  fieldsOf (scalar (high s.A.bytes)) (scalar (low s.A.bytes)) (scalar (high s.B.bytes))
    (scalar (low s.B.bytes)) (bit s.stopped) one

def view (s : Switch) : View where
  reads := [scalar (high s.A.bytes), scalar (low s.A.bytes), scalar (high s.B.bytes),
    scalar (low s.B.bytes), bit s.stopped]
  fields := (fixedGroups s).flatten

theorem every_impact_active {rows : List Constraint} (found : unsharedRows circuit = .ok rows)
    (w : Witness) : ∀ row ∈ rows.filterMap impactRow, row.1.read w.native = one := by
  rw [(shape found).1]
  intro row inside
  simp only [impacts, always, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fixed {ctx : Noctium.EvalContext} {hash : Hash} {s : Switch} {rows : List Constraint}
    {w : Witness} {m : Machine} (found : unsharedRows circuit = .ok rows)
    (holds : ∀ row ∈ rows, Holds ctx hash w row)
    (ran : execute (published w rows) (machine s) = some m) :
    published w rows = fixedGroups s ∧ viewOf rows w = view s ∧ m = machine s.stop := by
  obtain ⟨impacts_, reads_, constant_, _⟩ := shape found
  have written : w.native "%v76" = one := (holds _ constant_).2
  have groups : published w rows = fieldsOf (w.native "%input__noctium_bytes_a_0")
      (w.native "%input__noctium_bytes_a_1") (w.native "%input__noctium_bytes_b_0")
      (w.native "%input__noctium_bytes_b_1") (w.native "%input_already") (w.native "%v76") := by
    rw [published, impacts_]
    rfl
  have flat : (rows.filterMap impactRow).flatMap (padded w) = (published w rows).flatten := by
    rw [published, impacts_]
    rfl
  have seen : consumed w.native (inputNames .public rows) =
      [w.native "%input__noctium_bytes_a_0", w.native "%input__noctium_bytes_a_1",
        w.native "%input__noctium_bytes_b_0", w.native "%input__noctium_bytes_b_1",
        w.native "%input_already"] := by
    rw [reads_]
    rfl
  have first := ran
  rw [groups, execute_run (decodes ..)] at first
  obtain ⟨a, b, c, last⟩ := operations_run (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
    (c := ⟨[scalar 1], _⟩) first
  simp only [digest, flag, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at a b c
  rw [written] at groups last
  rw [← a.1, ← a.2, ← b.1, ← b.2, ← c] at groups seen
  exact ⟨groups, by rw [viewOf, flat, groups, seen]; rfl, last⟩

theorem c : EveryRunOnlyStops circuit := by
  rintro H hash s run ⟨rows, w, found, holds, _, ran, returned, _⟩
  refine ⟨(fixed found holds ran).2.2, ?_⟩
  rw [returned, (shape found).2.2.2]
  rfl

theorem earlier_form : ViewDependsOnStateAlone circuit := by
  refine ⟨view, ?_⟩
  rintro H hash s run ⟨rows, w, found, holds, _, ran, _, seen⟩
  exact seen.trans (fixed found holds ran).2.1

theorem d : ViewDependsOnStateForEachHash circuit := earlier_form_suffices earlier_form

end EitherKeyView
