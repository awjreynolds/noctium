import proofs.ConfidentialTokenBurnFromSpendEpoch

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.PairFrame

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open NativeEscrow (Entries)

def lookup (xs : Ledger) (slot : Nat) (owner spender : List Nat) : Option Node := do
  let some (.map parents) := xs[slot]? | none
  let some (.map children) := parents.lookup owner | none
  children.lookup spender

private theorem other {key query : List Nat} (v : Node) (entries : Entries) (ne : query ≠ key) :
    (updateAssoc key v entries).lookup query = entries.lookup query := by
  have diff : (query == key) = Bool.false := beq_eq_false_iff_ne.mpr ne
  simp only [updateAssoc,List.lookup_cons,diff]
  induction entries with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨item,x⟩ := pair
    by_cases h : item = key
    · subst item
      simp [List.lookup_cons,diff,ih]
    · simp [List.lookup_cons,h,ih]

structure Holds (xs ys : Ledger) (owner spender : List Nat) : Prop where
  slots : ∀ i, i ≠ 8 → ys[i]? = xs[i]?
  others : ∀ a b, a ≠ owner ∨ b ≠ spender → lookup ys 8 a b = lookup xs 8 a b

variable {xs ys zs : Ledger} {parents children : Entries} {owner spender : List Nat}

theorem refl (xs : Ledger) (owner spender : List Nat) : Holds xs xs owner spender :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Holds.trans (h : Holds xs ys owner spender) (k : Holds ys zs owner spender) :
    Holds xs zs owner spender :=
  ⟨fun i ne => (k.slots i ne).trans (h.slots i ne),
   fun a b ne => (k.others a b ne).trans (h.others a b ne)⟩

theorem create (root : xs[8]? = some (.map parents)) (missing : parents.lookup owner = none)
    (spender : List Nat) :
    Holds xs (xs.set 8 (.map (updateAssoc owner (.map []) parents))) owner spender := by
  refine ⟨fun _ ne => List.getElem?_set_ne (Ne.symm ne),?_⟩
  intro a b _
  unfold lookup
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp root).choose,root]
  by_cases same : a = owner
  · subst a
    simp [updateAssoc,missing]
  · simp only [other _ _ same]

theorem write_pair (slot : Nat) (root : xs[slot]? = some (.map parents))
    (found : parents.lookup owner = some (.map children)) (v : Node)
    (a b : List Nat) (ne : a ≠ owner ∨ b ≠ spender) :
    lookup (xs.set slot (.map (updateAssoc owner (.map (updateAssoc spender v children)) parents)))
      slot a b = lookup xs slot a b := by
  unfold lookup
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp root).choose,root]
  by_cases same : a = owner
  · subst a
    simp only [updateAssoc,List.lookup_cons_self,found]
    exact other _ _ (ne.resolve_left (fun h => h rfl))
  · simp only [other _ _ same]

theorem advance (root : xs[8]? = some (.map parents))
    (found : parents.lookup owner = some (.map children)) (spender : List Nat) (n : Nat) :
    Holds xs (SpendEpoch.advance xs parents children owner spender n) owner spender :=
  ⟨fun _ ne => List.getElem?_set_ne (Ne.symm ne),write_pair 8 root found (.cell (.u64 n))⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.PairFrame
