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

/-- Replacing a key twice moves it to the front only once. -/
theorem replace_twice {α β : Type} [BEq α] (k : α) (eq : (k == k) = Bool.true)
    (old new : β) (xs : List (α × β)) :
    updateAssoc k new (updateAssoc k old xs) = updateAssoc k new xs := by
  simp [updateAssoc,eq,List.filter_filter]

def put (parents : Entries) (owner spender : List Nat) (v : Node) : Entries :=
  let children := match parents.lookup owner with
    | some (.map xs) => xs
    | _ => []
  updateAssoc owner (.map (updateAssoc spender v children)) parents

def overwrite (xs : Ledger) (owner spender : List Nat) (v : Node) : Option Entries := do
  let some (Node.map parents) := xs[8]? | none
  return put parents owner spender v

structure Holds (xs ys : Ledger) (owner spender : List Nat) : Prop where
  slots : ∀ i, i ≠ 8 → ys[i]? = xs[i]?
  ordered : ∀ v, overwrite ys owner spender v = overwrite xs owner spender v
  others : ∀ a b, a ≠ owner ∨ b ≠ spender → lookup ys 8 a b = lookup xs 8 a b

variable {xs ys zs : Ledger} {parents children : Entries} {owner spender : List Nat}

theorem refl (xs : Ledger) (owner spender : List Nat) : Holds xs xs owner spender :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem Holds.trans (h : Holds xs ys owner spender) (k : Holds ys zs owner spender) :
    Holds xs zs owner spender :=
  ⟨fun i ne => (k.slots i ne).trans (h.slots i ne),
   fun v => (k.ordered v).trans (h.ordered v),
   fun a b ne => (k.others a b ne).trans (h.others a b ne)⟩

theorem create (root : xs[8]? = some (.map parents)) (missing : parents.lookup owner = none)
    (spender : List Nat) :
    Holds xs (xs.set 8 (.map (updateAssoc owner (.map []) parents))) owner spender := by
  refine ⟨fun _ ne => List.getElem?_set_ne (Ne.symm ne),?_,?_⟩
  · intro v
    unfold overwrite
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp root).choose,root]
    change some (put _ _ _ _) = some (put _ _ _ _)
    have hit : (updateAssoc owner (.map [] : Node) parents).lookup owner = some (.map []) := by
      rw [updateAssoc,List.lookup_cons_self]
    simp only [put,hit,missing,replace_twice owner (by simp)]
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
    Holds xs (SpendEpoch.advance xs parents children owner spender n) owner spender := by
  refine ⟨fun _ ne => List.getElem?_set_ne (Ne.symm ne),?_,write_pair 8 root found (.cell (.u64 n))⟩
  intro v
  unfold overwrite SpendEpoch.advance
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp root).choose,root]
  change some (put _ _ _ _) = some (put _ _ _ _)
  have hit (xs : Entries) :
      (updateAssoc owner (Node.map xs) parents).lookup owner = some (.map xs) := by
    rw [updateAssoc,List.lookup_cons_self]
  simp only [put,hit,found,replace_twice owner (by simp),replace_twice spender (by simp)]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.PairFrame
