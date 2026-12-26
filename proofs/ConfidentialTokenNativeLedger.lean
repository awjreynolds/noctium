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

/-- A counter leaf holds one bounded unsigned number. -/
theorem number_encoded {a : LedgerValue} {b : Node}
    (encoded : Content.number.encode a = some b) : ∃ n, a = .scalar (.uint (2 ^ 64 - 1) n) ∧
      b = .cell (.u64 n) ∧ n ≤ 2 ^ 64 - 1 := by
  simp only [Content.encode] at encoded
  unfold number64 at encoded
  split at encoded <;> try contradiction
  split at encoded <;> cases encoded
  rename_i fits
  obtain ⟨rfl, fits⟩ := fits
  exact ⟨_, rfl, rfl, fits⟩

theorem number_encode {n : Nat} (fits : n ≤ 2 ^ 64 - 1) :
    Content.number.encode (.scalar (.uint (2 ^ 64 - 1) n)) = some (.cell (.u64 n)) := by
  simp only [Content.encode, number64, fits, and_self, ite_true]

private theorem native_fields {fields : List Value} {values : List Scalar}
    (all : fields.mapM (fun v => do
      let .native n := v | none
      guard (n < Field.modulus)
      return scalar n) = some values) :
    ∃ ns : List Nat, fields = ns.map Value.native ∧ (∀ n ∈ ns, n < Field.modulus) ∧
      values = ns.map scalar := by
  induction fields generalizing values with
  | nil => cases all; exact ⟨[], rfl, by simp, rfl⟩
  | cons field fields ih =>
    rw [List.mapM_cons] at all
    obtain ⟨value, one, all⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨rest, two, all⟩ := Option.bind_eq_some_iff.mp all
    cases all
    obtain ⟨ns, rfl, small, rfl⟩ := ih two
    cases field <;> try contradiction
    rename_i n
    obtain ⟨_, bound, one⟩ := Option.bind_eq_some_iff.mp one
    cases one
    exact ⟨n :: ns, rfl, List.forall_mem_cons.mpr ⟨by simpa [guard] using bound, small⟩, rfl⟩

/-- A record leaf holds canonical field elements in the layout of its kind. -/
theorem record_encoded {kind : RecordKind} {a : LedgerValue} {b : Node}
    (encoded : (Content.record kind).encode a = some b) :
    ∃ ns : List Nat, a = .composite (.structure (layout kind)) (ns.map Value.native) ∧
      ns.length = kind.fields.length ∧ (∀ n ∈ ns, n < Field.modulus) ∧
      b = .cell (.record kind (ns.map scalar)) := by
  simp only [Content.encode] at encoded
  unfold leaf at encoded
  split at encoded <;> try contradiction
  rename_i id fields
  split at encoded <;> try contradiction
  rename_i same
  subst same
  obtain ⟨_, checked, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨values, all, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  have length : fields.length = kind.fields.length := by simpa [guard] using checked
  obtain ⟨ns, rfl, small, rfl⟩ := native_fields all
  cases encoded
  exact ⟨ns, rfl, by simpa using length, small, rfl⟩

theorem record_encode {kind : RecordKind} {ns : List Nat}
    (length : ns.length = kind.fields.length) (small : ∀ n ∈ ns, n < Field.modulus) :
    (Content.record kind).encode (.composite (.structure (layout kind)) (ns.map Value.native)) =
      some (.cell (.record kind (ns.map scalar))) := by
  have all : (ns.map Value.native).mapM (fun v => do
      let .native n := v | none
      guard (n < Field.modulus)
      return scalar n) = some (ns.map scalar) := by
    clear length
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      obtain ⟨one, rest⟩ := List.forall_mem_cons.mp small
      rw [List.map_cons, List.mapM_cons, ih rest]
      simp [guard, one]
  simp only [Content.encode, leaf, ite_true, record, List.length_map, length, guard]
  exact congrArg (Option.bind · _) all

theorem memos_encoded {a : LedgerValue} {b : Node}
    (encoded : Content.memos.encode a = some b) : ∃ xs, a = .list xs ∧ memoList xs = some b := by
  simp only [Content.encode] at encoded
  unfold memoNode at encoded
  split at encoded <;> first | contradiction | exact ⟨_, rfl, encoded⟩

/-- Put one record in front of a memo list, as the native list macro does. -/
def consNode (fields : List Scalar) : Node → Option Node
  | .array [head, tail, .cell (.u64 n)] => do
    guard (validMemoNode (.array [head, tail, .cell (.u64 n)]) = Bool.true ∧
      fields.length = RecordKind.memo.fields.length ∧ n + 1 < 2 ^ 64)
    return .array [.cell (.record .memo fields), .array [head, tail, .cell (.u64 n)],
      .cell (.u64 (n + 1))]
  | _ => none

/-- The length of a list bounds its extension on both sides. -/
theorem memos_push {memos : List (List Value)} {node : Node} {ns : List Nat}
    (encoded : memoList memos = some node) (length : ns.length = RecordKind.memo.fields.length)
    (small : ∀ n ∈ ns, n < Field.modulus) :
    match consNode (ns.map scalar) node with
    | some next => memos.length + 1 < 2 ^ 64 ∧
      Content.memos.encode (.list (ns.map Value.native :: memos)) = some next
    | none => ¬memos.length + 1 < 2 ^ 64 := by
  have made : record .memo (ns.map Value.native) = some (.cell (.record .memo (ns.map scalar))) :=
    record_encode (kind := .memo) length small
  have shape : ∃ head tail, node = .array [head, tail, .cell (.u64 memos.length)] ∧
      validMemoNode node = Bool.true := by
    cases memos with
    | nil => cases encoded; exact ⟨_, _, rfl, rfl⟩
    | cons first others =>
      obtain ⟨_, fits, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨head, one, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨tail, two, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      cases encoded
      have one : (Content.record .memo).encode
          (.composite (.structure (layout .memo)) first) = some head := by
        simpa [Content.encode, leaf] using one
      obtain ⟨values, _, size, _, rfl⟩ := record_encoded one
      have fits : others.length + 1 < 2 ^ 64 := by
        simp [guard] at fits; omega
      refine ⟨_, _, rfl, ?_⟩
      have array : ∃ parts, tail = .array parts := by
        cases others with
        | nil => cases two; exact ⟨_, rfl⟩
        | cons =>
          obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
          obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
          obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
          cases two; exact ⟨_, rfl⟩
      obtain ⟨parts, rfl⟩ := array
      simp only [validMemoNode, List.length_map, size, Bool.and_eq_true, beq_self_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨trivial, by omega⟩, fits⟩
  obtain ⟨head, tail, rfl, valid⟩ := shape
  by_cases room : memos.length + 1 < 2 ^ 64
  · simp only [consNode, valid, List.length_map, length, room, and_self, guard, ite_true]
    refine ⟨trivial, ?_⟩
    change memoList (_ :: memos) = _
    rw [memoList, made, encoded]
    simp [guard, room]
  · simp only [consNode, valid, List.length_map, length, room, and_false, guard, ite_false]
    exact not_false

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
    | some (.bool b) => some (.cell (bitCell b))
    | _ => none
  | (name, .amount) => match state.cells.lookup name with
    | some (.uint maximum n) =>
      if maximum = uint128Max ∧ n ≤ maximum then some (.cell (uint128Cell n)) else none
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

theorem map_pair {f : Encoder} {value : LedgerValue} {node : Node}
    (ok : encodeTree f value = some node) :
    ∃ xs ys, value = .map xs ∧ node = .map ys ∧ entries f xs = some ys := by
  cases value <;> try contradiction
  rename_i xs
  obtain ⟨ys, found, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨xs, ys, rfl, rfl, found⟩

theorem child_agrees {f : Encoder} {xs : List (Value × LedgerValue)} {ys : Entries}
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
    obtain ⟨xs, ys, rfl, rfl, found⟩ := map_pair ok
    have here := child_agrees found k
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
    obtain ⟨xs, ys, rfl, rfl, found⟩ := map_pair ok
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp canonical
    cases ks with
    | nil =>
      change encodeTree f (.map _) = some _
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.update found first encoded)
    | cons k' ks =>
      have here := child_agrees found k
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
    obtain ⟨xs, ys, rfl, rfl, found⟩ := map_pair ok
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp canonical
    cases ks with
    | nil =>
      change encodeTree f (.map _) = some _
      exact ConfidentialTokenBurnFrom.SourceEncoding.tree_iff.mpr
        (ConfidentialTokenBurnFrom.MapUpdate.erase found k)
    | cons k' ks =>
      have here := child_agrees found k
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

theorem mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := (mapM_get ok 0).2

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
      xs[5]? = some (.cell (bitCell b)) := by
  have here := (mapM_get ok 5).1
  have lt : 5 < xs.length := (mapM_get ok 5).2.symm ▸ (by decide)
  rw [List.getElem?_eq_getElem lt] at here ⊢
  change some _ = (match state.cells.lookup "initialized" with
    | some (.bool b) => some (Node.cell (bitCell b))
    | _ => none) at here
  split at here
  · rename_i b found; exact ⟨b, found, here⟩
  · contradiction

/-- The public supply as the machine and the source read it. -/
theorem amount_at (ok : encodeState state = some xs) :
    ∃ n ≤ uint128Max, state.cells.lookup "totalSupply" = some (.uint uint128Max n) ∧
      xs[6]? = some (.cell (uint128Cell n)) := by
  have here := (mapM_get ok 6).1
  have lt : 6 < xs.length := (mapM_get ok 6).2.symm ▸ (by decide)
  rw [List.getElem?_eq_getElem lt] at here ⊢
  change some _ = (match state.cells.lookup "totalSupply" with
    | some (.uint maximum n) =>
      if maximum = uint128Max ∧ n ≤ maximum then some (Node.cell (uint128Cell n)) else none
    | _ => none) at here
  split at here
  · rename_i maximum n found
    split at here
    · rename_i fits
      obtain ⟨rfl, fits⟩ := fits
      exact ⟨n, fits, found, here⟩
    · contradiction
  · contradiction

/-- Replacing the source supply replaces its native slot. -/
theorem encode_amount (ok : encodeState state = some xs) {n : Nat} (fits : n ≤ uint128Max) :
    encodeState { state with
      cells := updateAssoc "totalSupply" (.uint uint128Max n) state.cells } =
        some (xs.set 6 (.cell (uint128Cell n))) := by
  have at_ : slots[6]? = some ("totalSupply", .amount) := rfl
  refine mapM_set ok ?_ ?_
  · rw [at_]
    simp [encodeSlot, lookup_update, fits]
  · intro j ne
    cases found : slots[j]? with
    | none => rfl
    | some slot =>
      obtain ⟨other, kind⟩ := slot
      have distinct : other ≠ "totalSupply" := by
        rintro rfl
        obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp found
        obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp at_
        have := names_nodup.getElem_inj (hi := by simpa using hj) (hj := by simpa using hi)
        exact ne (this.mp (by simp [ej, ei]))
      cases kind <;> simp [encodeSlot, lookup_update, distinct]

end OpenZeppelinPort.ConfidentialTokenNative
