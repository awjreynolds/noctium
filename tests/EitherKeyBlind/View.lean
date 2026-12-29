import tests.EitherKeyBlind.Kernel
import proofs.EitherKeyCircuit
import proofs.EitherKeyRules

namespace BlindView

open EitherKeyView (digest flag readSlot writeSlot slots reads_third reads_first reads_second writes)
open EitherKeyKernel (constantWrite)
open BlindBytes (circuit)
open BlindKernel EitherKeyRules
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Cell Machine Op decode execute execute_run impactRow published
  returnRow run run_append unsharedRows)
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

def operations (a₀ a₁ b₀ b₁ already written : Scalar) : List Op :=
  readSlot 2 (flag already) ++ (readSlot 0 (digest a₀ a₁) ++
    (readSlot 1 (digest b₀ b₁) ++ writeSlot written))

def fieldsOf (a₀ a₁ b₀ b₁ already written : Scalar) : List (List Scalar) :=
  [[scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 2],
    [scalar 0x0c, scalar 1, scalar 1, already],
    [scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 0],
    [scalar 0x0c, scalar 1, scalar 32, a₀, a₁],
    [scalar 0x30], [scalar 0x50, scalar 1, scalar 1, scalar 1],
    [scalar 0x0c, scalar 1, scalar 32, b₀, b₁],
    [scalar 0x10, scalar 1, scalar 1, scalar 1, scalar 2],
    [scalar 0x11, scalar 1, scalar 1, scalar 1, written], [scalar 0x91]]

theorem decodes (a₀ a₁ b₀ b₁ already written : Scalar) :
    (fieldsOf a₀ a₁ b₀ b₁ already written).mapM decode =
      some (operations a₀ a₁ b₀ b₁ already written) := rfl

theorem operations_run {a b c : Cell} {a₀ a₁ b₀ b₁ already written : Scalar} {m : Machine}
    (ran : run (operations a₀ a₁ b₀ b₁ already written) (slots a b c) = some m) :
    a = digest a₀ a₁ ∧ b = digest b₀ b₁ ∧ c = flag already ∧ m = slots a b (flag written) := by
  rw [operations, run_append, reads_third] at ran
  split at ran <;> try contradiction
  rename_i first
  rw [Option.bind_some, run_append, reads_first] at ran
  split at ran <;> try contradiction
  rename_i second
  rw [Option.bind_some, run_append, reads_second] at ran
  split at ran <;> try contradiction
  rename_i third
  rw [Option.bind_some, writes] at ran
  exact ⟨second, third, first, (Option.some.inj ran).symm⟩

def fixedGroups (s : Switch) : List (List Scalar) :=
  fieldsOf (scalar (high s.A.bytes)) (scalar (low s.A.bytes)) (scalar (high s.B.bytes))
    (scalar (low s.B.bytes)) (bit s.stopped) one

def view (s : Switch) : View where
  reads := [bit s.stopped, scalar (high s.A.bytes), scalar (low s.A.bytes), scalar (high s.B.bytes),
    scalar (low s.B.bytes)]
  fields := (fixedGroups s).flatten

theorem fixed {ctx : Noctium.EvalContext} {hash : Hash} {s : Switch} {rows : List Constraint}
    {w : Witness} {m : Machine} (found : unsharedRows circuit = .ok rows)
    (holds : ∀ row ∈ rows, Holds ctx hash w row)
    (ran : execute (published w rows) (machine s) = some m) :
    published w rows = fixedGroups s ∧ viewOf rows w = view s ∧ m = machine s.stop := by
  obtain ⟨impacts_, reads_, constant_, _⟩ := shape found
  have written : w.native "%v76" = one := (holds _ constant_).2
  have groups : published w rows = fieldsOf (w.native "%input__noctium_bytes_first_0")
      (w.native "%input__noctium_bytes_first_1") (w.native "%input__noctium_bytes_second_0")
      (w.native "%input__noctium_bytes_second_1") (w.native "%input_halted") (w.native "%v76") := by
    rw [published, impacts_]
    rfl
  have flat : (rows.filterMap impactRow).flatMap (padded w) = (published w rows).flatten := by
    rw [published, impacts_]
    rfl
  have seen : consumed w.native (inputNames .public rows) =
      [w.native "%input_halted", w.native "%input__noctium_bytes_first_0",
        w.native "%input__noctium_bytes_first_1", w.native "%input__noctium_bytes_second_0", w.native "%input__noctium_bytes_second_1"] := by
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

end BlindView
