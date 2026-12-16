import proofs.ConfidentialTokenBurnFromNativeProgram

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateInputs

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness preimage)
open NativeBytes (Block seed secret)

abbrev Octets := Vector UInt8 32

structure Inputs where
  amount : Fin (2 ^ 128)
  identity : Octets
  opening : Octets
  balance : Fin (2 ^ 128)
  randomness : Octets

def byte (x : Octets) (j : Nat) := scalar (x[j]?.getD 0).toNat

def shift (a : Scalar) := scalar (256 * a.val)

def word (x : Octets) : Nat → Scalar
  | 0 => byte x 30
  | j+1 => scalar ((byte x (29-j)).val + (shift (word x j)).val)

def block (b : Block) (x : Octets) : List (String × Scalar) :=
  (List.range 32).map (fun j => (b.byteName j, byte x j)) ++
  (List.range 30).map (fun j => (b.shifted j, shift (word x j))) ++
  (List.range 30).map (fun j => (b.accumulated (j+1), word x (j+1)))

def entries (i : Inputs) :=
  [(NativeSupply.debit, scalar i.amount.val), (NativeEscrow.balance, scalar i.balance.val)] ++
  block NativeBytes.identity i.identity ++ block secret i.opening ++ block seed i.randomness

def names (b : Block) :=
  (List.range 32).map b.byteName ++ (List.range 30).map b.shifted ++
    (List.range 30).map (fun j => b.accumulated (j+1))

def nativeNames :=
  [NativeSupply.debit, NativeEscrow.balance] ++ names NativeBytes.identity ++ names secret ++ names seed

def install (i : Inputs) (base : Witness) : Witness :=
  {base with native := fun n => ((entries i).lookup n).getD (base.native n)}

variable {i : Inputs} {base w : Witness} {n : String} {v : Scalar}

theorem keys (i : Inputs) : (entries i).map Prod.fst = nativeNames := by
  simp only [entries, block, nativeNames, names, List.map_append, List.map_map, Function.comp_def]
  rfl

private theorem lookup {xs : List (String × Scalar)} (unique : (xs.map Prod.fst).Nodup)
    (mem : (n, v) ∈ xs) : xs.lookup n = some v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨k, val⟩ := a
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp
    · have ne : n ≠ k := by
        intro eq
        subst k
        exact unique.1 (List.mem_map.mpr ⟨(n,v),h,rfl⟩)
      have diff : (n == k) = Bool.false := by simp [ne]
      simp [List.lookup, diff, ih unique.2 h]

def Bound (i : Inputs) (w : Witness) : Prop :=
  ∀ n v, (n, v) ∈ entries i → w.native n = v

set_option maxHeartbeats 4000000 in
private theorem unique : nativeNames.Nodup := by decide +kernel

theorem installed (i : Inputs) (base : Witness) : Bound i (install i base) := by
  intro n v mem
  have u : ((entries i).map Prod.fst).Nodup := by rw [keys]; exact unique
  simp only [install, lookup u mem, Option.getD_some]

theorem frame (outside : n ∉ nativeNames) : (install i base).native n = base.native n := by
  have missing : (entries i).lookup n = none := by
    rw [List.lookup_eq_none_iff]
    intro a h
    have mem := List.mem_map_of_mem (f := Prod.fst) h
    rw [keys] at mem
    have ne : n ≠ a.1 := fun eq => outside (eq.symm ▸ mem)
    simp [ne]
  simp [install, missing]

def HasBlock (b : Block) (x : Octets) (w : Witness) : Prop :=
  ∀ n v, (n, v) ∈ block b x → w.native n = v

variable {b : Block} {x : Octets}

theorem HasBlock.readByte (h : HasBlock b x w) (j : Nat) (hj : j < 32) :
    w.native (b.byteName j) = byte x j := by
  apply h
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

theorem HasBlock.word (h : HasBlock b x w) (j : Nat) (hj : j ≤ 30) :
    w.native (b.accumulated j) = word x j := by
  cases j with
  | zero => exact h.readByte 30 (by decide)
  | succ j =>
    apply h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)

theorem HasBlock.packing (h : HasBlock b x w) (ctx : EvalContext) (hash : Hash) :
    b.Packing ctx hash w := by
  constructor
  · intro r mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    change (w.native (b.byteName j)).val < 256
    have bound := (x[j]?.getD 0).toNat_lt
    rw [h.readByte j (List.mem_range.mp hj), byte, scalar_no_wrap _ (Nat.lt_trans bound (by decide))]
    exact bound
  · intro r mem
    obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp mem
    have lt := List.mem_range.mp hj
    have mul : w.native (b.shifted j) = shift (PrivateInputs.word x j) := by
      apply h
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
    rcases List.mem_cons.mp hr with rfl | hr
    · change w.native (b.shifted j) = scalar ((scalar 256).val * (w.native (b.accumulated j)).val)
      rw [mul, h.word j (by omega)]
      rfl
    · obtain rfl := List.mem_singleton.mp hr
      change w.native (b.accumulated (j+1)) =
        scalar ((w.native (b.byteName (29-j))).val + (w.native (b.shifted j)).val)
      rw [h.word (j+1) (by omega), h.readByte _ (by omega), mul]
      rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateInputs
