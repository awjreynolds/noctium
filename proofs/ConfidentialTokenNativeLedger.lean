import proofs.ConfidentialTokenNativePlan
import proofs.ConfidentialTokenBurnFromMapUpdate

/-! Native layout of the token ledger.

`encodeState` encodes every typed slot of the contract, with name, symbol and
decimals as opaque cells. The path lemmas show that each source access to a nested
map is the native access to the encoded node. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (RecordKind)
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenBurnFrom.SourceEncoding (Encoder encodeTree entries)
open ConfidentialTokenBurnFrom.NativeEscrow (Entries start)

def layout : RecordKind → String
  | .jubjubKey => "OpenZeppelinPort.ConfidentialToken.JubjubKey"
  | .pending => "OpenZeppelinPort.ConfidentialToken.PendingCiphertext"
  | .spendable => "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext"
  | .memo => "OpenZeppelinPort.ConfidentialToken.Memo"
  | .escrow => "OpenZeppelinPort.ConfidentialToken.EscrowEntry"

private def leaf (kind : RecordKind) : Encoder
  | .composite (.structure id) fields => if id = layout kind then record kind fields else none
  | _ => none

private def number64 : Encoder
  | .scalar (.uint maximum n) =>
    if maximum = 2 ^ 64 - 1 ∧ n ≤ maximum then some (.cell (.u64 n)) else none
  | _ => none

private def memoNode : Encoder
  | .list xs => memoList xs
  | _ => none

/-- Maps keyed by address, `depth` levels deep. -/
def nested : Nat → Encoder → Encoder
  | 0, f => f
  | depth + 1, f => encodeTree (nested depth f)

/-- The values at the end of a contract map's path. -/
inductive Content where
  | record (kind : RecordKind)
  | number
  | memos
  deriving DecidableEq, Repr

def Content.encode : Content → Encoder
  | .record kind => leaf kind
  | .number => number64
  | .memos => memoNode

inductive Slot where
  | tree (depth : Nat) (value : Content)
  | flag
  | amount
  | metadata

/-- The contract's slots in declaration order. -/
def slots : List (String × Slot) :=
  [("encryptionKeys", .tree 1 (.record .jubjubKey)), ("balances", .tree 1 (.record .spendable)),
   ("pending", .tree 1 (.record .pending)), ("memos", .tree 1 .memos),
   ("creditEpochs", .tree 1 .number), ("initialized", .flag), ("totalSupply", .amount),
   ("escrow", .tree 2 (.record .escrow)), ("escrowSpendEpochs", .tree 2 .number),
   ("name", .metadata), ("symbol", .metadata), ("decimals", .metadata)]

def encodeSlot (state : LedgerState) : String × Slot → Option Node
  | (name, .tree depth value) => (state.trees.lookup name).bind (nested depth value.encode)
  | (name, .flag) => match state.cells.lookup name with
    | some (.bool b) => some (.cell (fieldCell (bit b).val))
    | _ => none
  | (name, .amount) => match state.cells.lookup name with
    | some (.uint maximum n) =>
      if maximum = uint128Max ∧ n ≤ maximum then some (.cell (fieldCell n)) else none
    | _ => none
  | (name, .metadata) => (state.cells.lookup name).map .frozenCell

def encodeState (state : LedgerState) : Option Ledger := slots.mapM (encodeSlot state)

/-- The position and encoding of a map slot. -/
def treeSlot (name : String) : Option (Nat × Nat × Content) := do
  let i ← slots.findIdx? (·.1 = name)
  let some (_, .tree depth value) := slots[i]? | none
  return (i, depth, value)

/-! ### Native paths -/

def getPath : Node → List (List Nat) → Option Node
  | node, [] => some node
  | .map xs, k :: ks => (xs.lookup k).bind (getPath · ks)
  | _, _ => none

def setPath : Node → List (List Nat) → Node → Option Node
  | _, [], value => some value
  | .map xs, k :: ks, value =>
    if ks.isEmpty then some (.map (updateAssoc k value xs))
    else (xs.lookup k).bind fun child =>
      (setPath child ks value).map fun next => .map (updateAssoc k next xs)
  | _, _, _ => none

def dropPath : Node → List (List Nat) → Option Node
  | .map xs, [k] => some (.map (xs.filter fun pair => pair.1 != k))
  | .map xs, k :: ks => (xs.lookup k).bind fun child =>
    (dropPath child ks).map fun next => .map (updateAssoc k next xs)
  | _, _ => none

abbrev keys (ks : List (List Nat)) : List Value := ks.map (Value.bytes 32)

/-- Both sides are absent, or both are present and one encodes the other. -/
def Agree? (f : Encoder) : Option LedgerValue → Option Node → Prop
  | none, none => True
  | some a, some b => f a = some b
  | _, _ => False

theorem nested_nested (a b : Nat) (f : Encoder) : nested (a + b) f = nested a (nested b f) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, nested, nested, ih]

private theorem as_map {f : Encoder} {value : LedgerValue} {node : Node}
    (ok : encodeTree f value = some node) :
    ∃ xs ys, value = .map xs ∧ node = .map ys ∧ entries f xs = some ys := by
  cases value <;> try contradiction
  rename_i xs
  obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨xs, ys, rfl, rfl, found⟩

private theorem child {f : Encoder} {xs : List (Value × LedgerValue)} {ys : Entries}
    (ok : entries f xs = some ys) (k : List Nat) :
    Agree? f (xs.lookup (.bytes 32 k)) (ys.lookup k) := by
  have h := ConfidentialTokenBurnFrom.SourceEncoding.lookup ok k
  cases hx : xs.lookup (Value.bytes 32 k) with
  | none =>
    rw [hx] at h
    rw [← Option.some.inj h]
    trivial
  | some v =>
    rw [hx] at h
    change some <$> f v = some (ys.lookup k) at h
    cases hv : f v with
    | none => rw [hv] at h; contradiction
    | some n => rw [hv] at h; rw [← Option.some.inj h]; exact hv

theorem get_agrees {f : Encoder} {ks : List (List Nat)} {root : LedgerValue} {node : Node}
    (ok : nested ks.length f root = some node) :
    Agree? f ((mint_semantics_helper% treeLookup) root (keys ks)) (getPath node ks) := by
  induction ks generalizing root node with
  | nil => exact ok
  | cons k ks ih =>
    obtain ⟨xs, ys, rfl, rfl, found⟩ := as_map ok
    have here := child found k
    change Agree? f ((xs.lookup (.bytes 32 k)).bind fun value =>
      (mint_semantics_helper% treeLookup) value (keys ks)) ((ys.lookup k).bind (getPath · ks))
    cases hx : xs.lookup (Value.bytes 32 k) <;> cases hy : ys.lookup k <;>
      rw [hx, hy] at here <;> first | trivial | contradiction | exact ih here

theorem set_agrees {f : Encoder} {ks : List (List Nat)} {root : LedgerValue} {node : Node}
    {value : LedgerValue} {next : Node} (ok : nested ks.length f root = some node)
    (canonical : ∀ k ∈ ks, byteKey k = Bool.true) (encoded : f value = some next) :
    Agree? (nested ks.length f) ((mint_semantics_helper% treeSet) root (keys ks) value)
      (setPath node ks next) := by
  induction ks generalizing root node with
  | nil => cases root <;> exact encoded
  | cons k ks ih =>
    obtain ⟨xs, ys, rfl, rfl, found⟩ := as_map ok
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp canonical
    cases ks with
    | nil =>
      change encodeTree f (.map _) = some _
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.update found first encoded)
    | cons k' ks =>
      have here := child found k
      change Agree? (encodeTree (nested (ks.length + 1) f))
        ((xs.lookup (.bytes 32 k)).bind fun inner =>
          ((mint_semantics_helper% treeSet) inner (keys (k' :: ks)) value).bind fun next =>
            some (.map (updateAssoc (.bytes 32 k) next xs)))
        ((ys.lookup k).bind fun inner =>
          (setPath inner (k' :: ks) next).map fun next => .map (updateAssoc k next ys))
      cases hx : xs.lookup (Value.bytes 32 k) <;> cases hy : ys.lookup k <;>
        rw [hx, hy] at here <;> try first | trivial | contradiction
      have below := ih here rest
      simp only [Option.bind_some]
      revert below
      cases (mint_semantics_helper% treeSet) _ (keys (k' :: ks)) value <;>
        cases setPath _ (k' :: ks) next <;> intro below <;> try first | trivial | contradiction
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.update found first below)

theorem drop_agrees {f : Encoder} {ks : List (List Nat)} {root : LedgerValue} {node : Node}
    (ok : nested ks.length f root = some node) (canonical : ∀ k ∈ ks, byteKey k = Bool.true) :
    Agree? (nested ks.length f) ((mint_semantics_helper% treeRemove) root (keys ks))
      (dropPath node ks) := by
  induction ks generalizing root node with
  | nil => cases node <;> trivial
  | cons k ks ih =>
    obtain ⟨xs, ys, rfl, rfl, found⟩ := as_map ok
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp canonical
    cases ks with
    | nil =>
      change encodeTree f (.map _) = some _
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.erase found k)
    | cons k' ks =>
      have here := child found k
      change Agree? (encodeTree (nested (ks.length + 1) f))
        ((xs.lookup (.bytes 32 k)).bind fun inner =>
          ((mint_semantics_helper% treeRemove) inner (keys (k' :: ks))).bind fun next =>
            some (.map (updateAssoc (.bytes 32 k) next xs)))
        ((ys.lookup k).bind fun inner =>
          (dropPath inner (k' :: ks)).map fun next => .map (updateAssoc k next ys))
      cases hx : xs.lookup (Value.bytes 32 k) <;> cases hy : ys.lookup k <;>
        rw [hx, hy] at here <;> try first | trivial | contradiction
      have below := ih here rest
      simp only [Option.bind_some]
      revert below
      cases (mint_semantics_helper% treeRemove) _ (keys (k' :: ks)) <;>
        cases dropPath _ (k' :: ks) <;> intro below <;> try first | trivial | contradiction
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.update found first below)

/-! ### Slots of an encoded state -/

private theorem mapM_get {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) (i : Nat) : ys[i]? = (xs[i]?).bind f ∧ ys.length = xs.length := by
  induction xs generalizing ys i with
  | nil => cases ok; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, two, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    refine ⟨?_, by simp [(ih two 0).2]⟩
    cases i with
    | zero => exact one.symm
    | succ i => simpa using (ih two i).1

private theorem mapM_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (same : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp same
    rw [List.mapM_cons, List.mapM_cons, here, ih later]

private theorem mapM_set {α β : Type} {f g : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) {i : Nat} {y : β}
    (here : (xs[i]?).bind g = some y) (other : ∀ j, j ≠ i → (xs[j]?).bind g = (xs[j]?).bind f) :
    xs.mapM g = some (ys.set i y) := by
  induction xs generalizing ys i with
  | nil => cases here
  | cons x xs ih =>
    rw [List.mapM_cons] at ok ⊢
    obtain ⟨z, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, two, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    cases i with
    | zero =>
      have same : xs.mapM g = some rest := by
        rw [← two]
        refine mapM_congr fun x mem => ?_
        obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.mp mem
        have := other (j + 1) (by omega)
        simpa [List.getElem?_eq_getElem lt] using this
      rw [show g x = some y by simpa using here, same]
      rfl
    | succ i =>
      have first : g x = some z := by rw [← one]; simpa using other 0 (by omega)
      rw [first, ih two (by simpa using here) fun j ne => by simpa using other (j + 1) (by omega)]
      rfl

private theorem names_nodup : (slots.map Prod.fst).Nodup := by decide

variable {state : LedgerState} {xs : Ledger} {name : String} {i depth : Nat} {f : Content}

private theorem slot_at (at_ : treeSlot name = some (i, depth, f)) :
    slots[i]? = some (name, .tree depth f) := by
  unfold treeSlot at at_
  obtain ⟨j, found, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨lt, eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  split at at_
  · rename_i name' _ _ look
    cases at_
    rw [List.getElem?_eq_getElem lt] at look ⊢
    have := Option.some.inj look
    rw [this] at eq ⊢
    simp only [decide_eq_true_eq] at eq
    rw [show name' = name from eq]
  · contradiction

theorem slot_small (at_ : treeSlot name = some (i, depth, f)) : i < 256 := by
  have := (List.getElem?_eq_some_iff.mp (slot_at at_)).1
  exact Nat.lt_trans this (by decide)

theorem tree_at (ok : encodeState state = some xs) (at_ : treeSlot name = some (i, depth, f)) :
    ∃ root node, state.trees.lookup name = some root ∧ xs[i]? = some node ∧
      nested depth f.encode root = some node := by
  have here := (mapM_get ok i).1
  rw [slot_at at_] at here
  have lt : i < slots.length := (List.getElem?_eq_some_iff.mp (slot_at at_)).1
  have lt : i < xs.length := (mapM_get ok i).2.symm ▸ lt
  rw [List.getElem?_eq_getElem lt] at here ⊢
  have here : (state.trees.lookup name).bind (nested depth f.encode) = some xs[i] := here.symm
  obtain ⟨root, found, eq⟩ := Option.bind_eq_some_iff.mp here
  exact ⟨root, _, found, rfl, eq⟩

theorem lookup_update {β : Type} (entries : List (String × β)) (name other : String) (value : β) :
    (updateAssoc name value entries).lookup other =
      if other = name then some value else entries.lookup other := by
  rw [updateAssoc, List.lookup_cons]
  by_cases same : other = name
  · simp [same]
  · simp only [beq_eq_false_iff_ne.mpr same, same, ite_false]
    induction entries with
    | nil => rfl
    | cons pair entries ih =>
      obtain ⟨key, stored⟩ := pair
      rw [List.filter_cons, List.lookup_cons]
      split
      · rw [List.lookup_cons, ih]
      · rename_i dropped
        have eq : key = name := by simpa using dropped
        rw [ih, eq, beq_eq_false_iff_ne.mpr same]

/-- Replacing one source map replaces one native slot. -/
theorem encode_update (ok : encodeState state = some xs)
    (at_ : treeSlot name = some (i, depth, f)) {root : LedgerValue} {node : Node}
    (encoded : nested depth f.encode root = some node) :
    encodeState { state with trees := updateAssoc name root state.trees } =
      some (xs.set i node) := by
  refine mapM_set ok ?_ ?_
  · rw [slot_at at_]
    simp [encodeSlot, lookup_update, encoded]
  · intro j ne
    cases found : slots[j]? with
    | none => rfl
    | some slot =>
      obtain ⟨other, kind⟩ := slot
      cases kind <;> try rfl
      have distinct : other ≠ name := by
        rintro rfl
        obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp found
        obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp (slot_at at_)
        have := names_nodup.getElem_inj (hi := by simpa using hj) (hj := by simpa using hi)
        exact ne (this.mp (by simp [ej, ei]))
      simp [encodeSlot, lookup_update, distinct]

/-- The initialization flag as the machine and the source read it. -/
theorem flag_at (ok : encodeState state = some xs) :
    ∃ b, state.cells.lookup "initialized" = some (.bool b) ∧
      xs[5]? = some (.cell (fieldCell (bit b).val)) := by
  have here := (mapM_get ok 5).1
  have lt : 5 < xs.length := (mapM_get ok 5).2.symm ▸ (by decide)
  rw [List.getElem?_eq_getElem lt] at here ⊢
  change some _ = (match state.cells.lookup "initialized" with
    | some (.bool b) => some (Node.cell (fieldCell (bit b).val))
    | _ => none) at here
  split at here
  · rename_i b found; exact ⟨b, found, here⟩
  · contradiction

end OpenZeppelinPort.ConfidentialTokenNative
