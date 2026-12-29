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

def digest (hi lo : Scalar) : Cell := ⟨[scalar 32], [hi, lo]⟩
def flag (value : Scalar) : Cell := ⟨[scalar 1], [value]⟩

def readSlot (i : Nat) (c : Cell) : List Op := SlotTrace.readSlot i c

def writeSlot (value : Scalar) : List Op :=
  [.push false (.cell (flag (scalar 2))), .push true (.cell (flag value)), .insert 1]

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

def three (a b c : Cell) : Nat → Cell
  | 0 => a
  | 1 => b
  | _ => c

def switchCells (a₀ a₁ b₀ b₁ already : Scalar) : Nat → Cell :=
  three (digest a₀ a₁) (digest b₀ b₁) (flag already)

theorem read_switch {plan : List SlotTrace.Read} {a b c : Cell} {cells : Nat → Cell}
    {m : Machine} {written : Scalar}
    (bounded : ∀ i ∈ plan.map SlotTrace.Read.index, i < 3)
    (ran : run (SlotTrace.readThen plan cells (writeSlot written)) (slots a b c) = some m) :
    (∀ i ∈ plan.map SlotTrace.Read.index, three a b c i = cells i) ∧
      m = slots a b (flag written) := by
  have lookup (i : Nat) (small : i < 3) : run (readSlot i (cells i)) (slots a b c) =
      if three a b c i = cells i then some (slots a b c) else none := by
    match i with
    | 0 => exact reads_first ..
    | 1 => exact reads_second ..
    | 2 => exact reads_third ..
    | _ + 3 => omega
  obtain ⟨seen, last⟩ := SlotTrace.reads_agree_and_tail_runs (actual := three a b c)
    (fun r h => lookup r.index (bounded _ (List.mem_map_of_mem h))) ran
  rw [writes] at last
  exact ⟨seen, (Option.some.inj last).symm⟩

set_option hygiene false in
macro "derive_stop_view " contract:ident " against " circuit:ident " from " kernel:ident :
    command => do
  let field := fun name => Lean.mkIdent (kernel.getId ++ name)
  let entry := field `stop
  let planned := field `every_read_planned
  let plan := field `plan
  let impacts := field `impacts
  let reads := field `reads
  let decoded := field `decoded
  let declarations : Array Lean.Syntax := #[
    (← `(command|
      example : SlotTrace.cellReads ($contract).state $entry = .ok $plan := $planned)).raw,
    (← `(command|
      theorem shape {rows : List Constraint} (found : unsharedRows $circuit = .ok rows) :
          rows.filterMap impactRow = $impacts ∧ inputNames .public rows = $reads ∧
            EitherKeyKernel.constantWrite ∈ rows ∧ returnRow rows = [.immediate one] := by
        extract_row_facts $decoded using found)).raw,
    (← `(command|
      def operations (a₀ a₁ b₀ b₁ already written : Scalar) : List Op :=
        SlotTrace.readThen $plan (switchCells a₀ a₁ b₀ b₁ already)
          (writeSlot written))).raw,
    (← `(command|
      def fieldsOf (a₀ a₁ b₀ b₁ already written : Scalar) : List (List Scalar) :=
        SlotTrace.readFields $plan (switchCells a₀ a₁ b₀ b₁ already) ++
          SlotTrace.writeFields 2 (flag written))).raw,
    (← `(command|
      theorem decodes (a₀ a₁ b₀ b₁ already written : Scalar) :
          (fieldsOf a₀ a₁ b₀ b₁ already written).mapM decode =
            some (operations a₀ a₁ b₀ b₁ already written) := rfl)).raw,
    (← `(command|
      theorem operations_run {a b c : Cell} {a₀ a₁ b₀ b₁ already written : Scalar} {m : Machine}
          (ran : run (operations a₀ a₁ b₀ b₁ already written) (slots a b c) = some m) :
          a = digest a₀ a₁ ∧ b = digest b₀ b₁ ∧ c = flag already ∧
            m = slots a b (flag written) := by
        obtain ⟨seen, last⟩ := read_switch (plan := $plan)
          (cells := switchCells a₀ a₁ b₀ b₁ already)
          (by decide +kernel) ran
        exact ⟨seen 0 (by decide +kernel), seen 1 (by decide +kernel),
          seen 2 (by decide +kernel), last⟩)).raw,
    (← `(command|
      def fixedGroups (s : Switch) : List (List Scalar) :=
        fieldsOf (scalar (high s.A.bytes)) (scalar (low s.A.bytes)) (scalar (high s.B.bytes))
          (scalar (low s.B.bytes)) (bit s.stopped) one)).raw,
    (← `(command|
      def view (s : Switch) : View where
        reads := SlotTrace.values $plan
          (switchCells (scalar (high s.A.bytes)) (scalar (low s.A.bytes))
          (scalar (high s.B.bytes)) (scalar (low s.B.bytes)) (bit s.stopped))
        fields := (fixedGroups s).flatten)).raw,
    (← `(command|
      theorem fixed {ctx : Noctium.EvalContext} {hash : Hash} {s : Switch} {rows : List Constraint}
          {w : Witness} {m : Machine} (found : unsharedRows $circuit = .ok rows)
          (holds : ∀ row ∈ rows, Holds ctx hash w row)
          (ran : execute (published w rows) (machine s) = some m) :
          published w rows = fixedGroups s ∧ viewOf rows w = view s ∧ m = machine s.stop := by
        obtain ⟨impacts_, reads_, constant_, _⟩ := shape found
        have written : w.native EitherKeyKernel.writeWire = one :=
          (holds _ constant_).2
        have groups : published w rows = fieldsOf (w.native (SlotTrace.wire $plan 0 0))
            (w.native (SlotTrace.wire $plan 0 1)) (w.native (SlotTrace.wire $plan 1 0))
            (w.native (SlotTrace.wire $plan 1 1)) (w.native (SlotTrace.wire $plan 2 0))
            (w.native EitherKeyKernel.writeWire) := by
          rw [published, impacts_]
          rfl
        have flat : (rows.filterMap impactRow).flatMap (padded w) = (published w rows).flatten := by
          rw [published, impacts_]
          rfl
        have seen : consumed w.native (inputNames .public rows) =
            SlotTrace.values $plan (switchCells (w.native (SlotTrace.wire $plan 0 0))
              (w.native (SlotTrace.wire $plan 0 1)) (w.native (SlotTrace.wire $plan 1 0))
              (w.native (SlotTrace.wire $plan 1 1)) (w.native (SlotTrace.wire $plan 2 0))) := by
          rw [reads_]
          rfl
        have first := ran
        rw [groups, execute_run (decodes ..)] at first
        obtain ⟨a, b, c, last⟩ := operations_run (a := ⟨[scalar 32], _⟩) (b := ⟨[scalar 32], _⟩)
          (c := ⟨[scalar 1], _⟩) first
        simp only [digest, flag, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at a b c
        rw [written] at groups last
        rw [← a.1, ← a.2, ← b.1, ← b.2, ← c] at groups seen
        exact ⟨groups, by rw [viewOf, flat, groups, seen]; rfl, last⟩)).raw,
    (← `(command|
      theorem c : EveryRunOnlyStops $circuit := by
        rintro H hash s run ⟨rows, w, found, holds, _, ran, returned, _⟩
        refine ⟨(fixed found holds ran).2.2, ?_⟩
        rw [returned, (shape found).2.2.2]
        rfl)).raw,
    (← `(command|
      theorem earlier_form : ViewDependsOnStateAlone $circuit := by
        refine ⟨view, ?_⟩
        rintro H hash s run ⟨rows, w, found, holds, _, ran, _, seen⟩
        exact seen.trans (fixed found holds ran).2.1)).raw,
    (← `(command|
      theorem d : ViewDependsOnStateForEachHash $circuit := earlier_form_suffices earlier_form)).raw]
  return ⟨Lean.mkNullNode declarations⟩

derive_stop_view EitherKey against EitherKeyBytes.circuit from EitherKeyKernel

theorem every_impact_active {rows : List Constraint} (found : unsharedRows circuit = .ok rows)
    (w : Witness) : ∀ row ∈ rows.filterMap impactRow, row.1.read w.native = one := by
  rw [(shape found).1]
  have active : ∀ row ∈ impacts, row.1 = .immediate one := by decide +kernel
  intro row inside
  rw [active row inside]
  rfl

end EitherKeyView
