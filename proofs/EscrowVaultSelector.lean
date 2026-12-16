import proofs.EligibilityEscrowComposition
import Noctium.Verification.NativeRelation

namespace Noctium.EscrowVaultSelector

open Verification.NativeRelation EligibilityEscrowCompositionProof

def wire (i : Nat) := "%v" ++ toString i

/-- Compile the fixed low limb from the most significant byte down. -/
def steps (src : Operand) (i : Nat) : List Nat → List Instruction
  | [] => []
  | b :: bs =>
    .mul (.immediate (scalar 256)) src (wire i) ::
    .add (.immediate (scalar b)) (.reference (wire i)) (wire (i+1)) ::
    steps (.reference (wire (i+1))) (i+2) bs

def pack (v : Scalar) : List Nat → Scalar
  | [] => v
  | b :: bs => pack (scalar ((scalar b).val + (scalar (256 * v.val)).val)) bs

theorem steps_sound (h : Hash) (w : Assignment) (src : Operand) (i : Nat)
    (bs : List Nat) (ok : ∀ op ∈ steps src i bs, op.Holds h w) :
    (if bs.isEmpty then src.read w else w (wire (i + 2 * bs.length - 1))) =
      pack (src.read w) bs := by
  induction bs generalizing src i with
  | nil => rfl
  | cons b bs ih =>
    simp only [steps, List.forall_mem_cons] at ok
    obtain ⟨mul, add, rest⟩ := ok
    change w (wire i) = scalar (256 * (src.read w).val) at mul
    change w (wire (i+1)) = scalar ((scalar b).val + (w (wire i)).val) at add
    rw [mul] at add
    have next := ih (.reference (wire (i+1))) (i+2) rest
    rw [show Operand.read w (.reference (wire (i+1))) = w (wire (i+1)) from rfl, add] at next
    rw [pack, ← next]
    cases bs <;> simp [Operand.read, add] <;> congr 2 <;> omega

def instructions := steps (.immediate (scalar 186)) 3 ((selector.take 30).reverse)
def low := pack (scalar 186) ((selector.take 30).reverse)

def unpack (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => n % 256 :: unpack (n / 256) k

theorem exact_selector : unpack low.val 31 ++ [45] = EntryPointHash.hash registry.name := by
  rw [← selector_exact]
  decide +kernel

theorem constrained (h : Hash) (w : Assignment)
    (ok : ∀ op ∈ instructions, op.Holds h w) : w "%v62" = low :=
  steps_sound h w (.immediate (scalar 186)) 3 ((selector.take 30).reverse) ok

end Noctium.EscrowVaultSelector
