import proofs.ConfidentialTokenBurnDebitWitness
import proofs.ConfidentialTokenBurnGuardWitness

namespace OpenZeppelinPort.ConfidentialTokenBurn.Coverage

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open ConfidentialTokenBurnFrom.FullCircuit (pick)

/-- The ten unconditional Impact rows and terminal output add no arithmetic
premises. The separate Impact projection checks their operands. -/
def finalIndices := List.range' 503 8 ++ [513,514,515]

def passive : Step → _root_.Bool
  | .shared (.scalar (.impact (.immediate g) _)) => g == one
  | .shared (.scalar (.output _)) => Bool.true
  | _ => Bool.false

def Valid (ctx : EvalContext) (hash : Hash) (w : Witness) (idx : List Nat) :=
  ∀ row ∈ pick NativeProgram.expected idx, Holds ctx hash w row

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {a b : List Nat}

theorem append : Valid ctx hash w (a ++ b) ↔ Valid ctx hash w a ∧ Valid ctx hash w b := by
  simp only [Valid, pick, List.filterMap_append, List.forall_mem_append]

theorem final_rows (h : (pick NativeProgram.expected finalIndices).all passive = Bool.true) :
    Valid ctx hash w finalIndices := by
  intro row mem
  have p := List.all_eq_true.mp h row mem
  unfold passive at p
  split at p
  · exact Or.inr (eq_of_beq p)
  · exact True.intro
  · exact False.elim (Bool.noConfusion p)

theorem complete {steps : List Step} (allRows : ∀ i ∈ List.range steps.length, i ∈ a) :
    (∀ row ∈ pick steps a, Holds ctx hash w row) ↔ ∀ row ∈ steps, Holds ctx hash w row := by
  constructor
  · intro h row mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact h _ (List.mem_filterMap.mpr ⟨i, allRows i (List.mem_range.mpr hi),
      List.getElem?_eq_getElem hi⟩)
  · intro h row mem
    obtain ⟨_, _, found⟩ := List.mem_filterMap.mp mem
    exact h row (List.mem_of_getElem? found)

#eval show IO Unit from do
  unless (pick NativeProgram.expected finalIndices).all passive do
    throw <| IO.userError "unexpected direct burn settlement guard"

end OpenZeppelinPort.ConfidentialTokenBurn.Coverage
