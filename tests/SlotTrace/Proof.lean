import proofs.SlotTrace
import tests.SlotTrace.Contract
import tests.SlotTrace.Bytes

namespace ParcelProof

open Noctium.EffectCall
open Noctium.Verification.NativeRelation (Hash Operand scalar zero)
open OpenZeppelinPort.ConfidentialTokenNative (Step instr Holds inputNames)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

def unload := ParcelTally.entrypoints[0]'(by decide)

check_emitted checked for ParcelTally unload against ParcelBytes.circuit

def impacts : List (Operand × List Operand) :=
  [SlotTrace.active [0x70, 1, 1, 0], SlotTrace.active [0x0e, 2], SlotTrace.active [0x91]]

def steps : List Step :=
  impacts.map (fun row => instr (.impact row.1 row.2)) ++ [instr (.output [])]

theorem decoded : unsharedRows ParcelBytes.circuit = .ok steps := by
  have found : (unsharedRows ParcelBytes.circuit).toOption = some steps := by decide +kernel
  cases h : unsharedRows ParcelBytes.circuit <;> rw [h] at found
  · contradiction
  · exact congrArg Except.ok (Option.some.inj found)

theorem fixed (w : Witness) :
    published w steps = [[scalar 0x70, scalar 1, scalar 1, scalar 0], [scalar 0x0e, scalar 2],
      [scalar 0x91]] ∧ inputNames .public steps = [] ∧ returnRow steps = [] := ⟨rfl, rfl, rfl⟩

def tally (n : Nat) : Noctium.LedgerState where
  trees := [("parcels", .scalar (.uint (2 ^ 64 - 1) n))]

def result (n : Nat) : Outcome := ⟨⟨[], []⟩, [.cell (countCell n)], [], []⟩

theorem counted (w : Witness) (n : Nat) (fits : (countCell n).number (2 ^ 64) = some n) :
    execute (published w steps) (holding [] [.cell (countCell n)] []) =
      (adjusted false n 2).map fun k => holding [] [.cell (countCell k)] [] := by
  have addTwo : decode [scalar 0x0e, scalar 2] = some (.bump false 2) := by
    change (if (scalar 2).val < 2 ^ 32 then some (Op.bump false (scalar 2).val) else none) = _
    rw [ite_eq_left (by decide +kernel)]
    rfl
  have ops : (published w steps).mapM decode =
      some (enter [slotCell 0] ++ [.bump false 2, .insert [slotCell 0].length]) := by
    rw [(fixed w).1]
    simp only [List.mapM_cons, addTwo]
    rfl
  rw [execute_run ops]
  change run _ ⟨[(true, .array [.cell (countCell n)])], [], 0⟩ = _
  rw [bump_run false 2 [slotCell 0], nodeChange]
  have child_at : child (.array [.cell (countCell n)]) (slotCell 0) =
      some (.cell (countCell n)) := rfl
  rw [child_at, Option.bind_some, nodeChange, bumpCount, fits, Option.bind_some]
  cases adjusted false n 2 <;> rfl

theorem seven (w : Witness) :
    execute (published w steps) (holding [] [.cell (countCell 5)] []) =
      some (holding [] [.cell (countCell 7)] []) := by
  rw [counted w 5 (by decide +kernel), show adjusted false 5 2 = some 7 by decide +kernel]
  rfl

theorem unload_pair (ctx : Noctium.EvalContext) (modulus : ctx.modulus = Noctium.Field.modulus)
    (hash : Hash) (out : Outcome) :
    Accepted ParcelBytes.circuit ctx hash [.cell (countCell 5)] [] out ↔ out = result 7 := by
  have accepted := accepted_emitted (ctx := ctx) (hash := hash) (out := out)
    (state := tally 5) (xs := [.cell (countCell 5)]) checked rfl
  constructor
  · intro success
    obtain ⟨_, rows, w, found, _, pub, priv, ran, returned⟩ := accepted.mp success
    cases Except.ok.inj (decoded.symm.trans found)
    rw [show (tally 5).events = [] from rfl, seven] at ran
    obtain ⟨⟨_, _⟩, _, _, _⟩ := out
    change _ = [] at pub priv returned
    simp only [holding, Machine.mk.injEq, Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
      Node.array.injEq, true_and, and_true, List.map_nil] at ran
    obtain ⟨rfl, rfl⟩ := ran
    cases pub
    cases priv
    cases returned
    rfl
  · rintro rfl
    let w : Witness := ⟨fun _ => zero, fun _ => (0, 0), fun _ => ⟨0, by decide⟩, fun _ => []⟩
    refine accepted.mpr ⟨modulus, steps, w, decoded, ?_, rfl, rfl, seven w, rfl⟩
    intro row member
    simp only [steps, impacts, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · trivial

theorem overflow (ctx : Noctium.EvalContext) (hash : Hash) (out : Outcome) :
    ¬ Accepted ParcelBytes.circuit ctx hash [.cell (countCell (2 ^ 64 - 2))] [] out := by
  intro accepted
  obtain ⟨_, rows, w, found, _, _, _, ran, _⟩ := (accepted_emitted
    (state := tally (2 ^ 64 - 2)) (xs := [.cell (countCell (2 ^ 64 - 2))]) checked rfl).mp accepted
  cases Except.ok.inj (decoded.symm.trans found)
  rw [show (tally (2 ^ 64 - 2)).events = [] from rfl,
    counted w (2 ^ 64 - 2) (by decide +kernel),
    show adjusted false (2 ^ 64 - 2) 2 = none by decide +kernel] at ran
  rw [Option.map_none] at ran
  cases ran

run_cmd SlotTrace.checkAxioms [``checked, ``decoded, ``fixed, ``unload_pair, ``overflow]

end ParcelProof
