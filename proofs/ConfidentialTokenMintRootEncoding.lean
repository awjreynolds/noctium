import proofs.ConfidentialTokenMintCompleteness
import proofs.ConfidentialTokenMintPlanEvaluation

namespace OpenZeppelinPort.ConfidentialTokenMintRootEncoding

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintMachineLaws
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintNativeGuards (GuardFacts)
open ConfidentialTokenMintPlanEvaluation (trace)
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintCompleteness (Matched)

def keyChild : LedgerValue → Option Node
  | .composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") fields =>
    record .jubjubKey fields
  | _ => none

def pendingChild : LedgerValue → Option Node
  | .composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext") fields =>
    record .pending fields
  | _ => none

def memoChild : LedgerValue → Option Node
  | .list xs => memoList xs
  | _ => none

def epochChild : LedgerValue → Option Node
  | .scalar (.uint maximum n) =>
    if maximum = 2 ^ 64 - 1 ∧ n ≤ maximum then some (.cell (.u64 n)) else none
  | _ => none

def pair (child : LedgerValue → Option Node) (item : Value × LedgerValue) :
    Option (List Nat × Node) := do
  let (k, value) := item
  let .bytes 32 bs := k | none
  guard (byteKey bs)
  return (bs, ← child value)

variable {state : LedgerState} {r : Root} {supply : Scalar} {ledger : Ledger}
    {name : String} {entries : List (Value × LedgerValue)} {pairs : Entries}
    {child : LedgerValue → Option Node} {w : Witness}
    {ms : Option (List (List Value))} {old : Option Nat}

theorem encode_map (found : state.trees.lookup name = some (.map entries)) :
    encodeMap state name child = some (.map pairs) ↔
      entries.mapM (pair child) = some pairs ∧ (pairs.map Prod.fst).Nodup := by
  unfold encodeMap
  rw [found]
  change (do
    let selected ← entries.mapM (pair child)
    guard (selected.map Prod.fst).Nodup
    return Node.map selected) = some (.map pairs) ↔ _
  cases h : entries.mapM (pair child) with
  | none => simp
  | some xs =>
    by_cases unique : (xs.map Prod.fst).Nodup
    · simp [guard, unique]
      rintro rfl
      exact unique
    · simp [guard, unique, show (failure : Option Unit) = none from rfl]
      rintro rfl
      exact unique

/-- Decomposition of the twelve source slots. Only four maps and the supply
cell participate in mutable account operations. Preserve every frozen slot. -/
structure Encoded (state : LedgerState) (r : Root) (supply : Scalar) : Prop where
  keys : encodeMap state "encryptionKeys" keyChild = some (.map r.keys)
  pending : encodeMap state "pending" pendingChild = some (.map r.pending)
  memos : encodeMap state "memos" memoChild = some (.map r.memos)
  epochs : encodeMap state "creditEpochs" epochChild = some (.map r.epochs)
  initialized : state.cells.lookup "initialized" = some (.bool Bool.true)
  supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val)
  supplyBound : supply.val ≤ uint128Max
  balances : ∃ bs, state.trees.lookup "balances" = some bs ∧ r.balances = .frozenTree bs
  tail : ∃ esc spent name symbol decimals,
    state.trees.lookup "escrow" = some esc ∧ state.trees.lookup "escrowSpendEpochs" = some spent ∧
    state.cells.lookup "name" = some name ∧ state.cells.lookup "symbol" = some symbol ∧
    state.cells.lookup "decimals" = some decimals ∧ r.tail = [.frozenTree esc, .frozenTree spent,
      .frozenCell name, .frozenCell symbol, .frozenCell decimals]

theorem field_exact (x : Scalar) : fieldCell x.val = field x := by
  have same : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [fieldCell, same]
  rfl

theorem amount_exact (x : Scalar) : uint128Cell x.val = amount x := by
  have same : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [uint128Cell, same]
  rfl

theorem Encoded.encode (h : Encoded state r supply) :
    ConfidentialTokenMintImpactMachine.encode state = some (r.ledger supply) := by
  obtain ⟨bs, balance, balances⟩ := h.balances
  obtain ⟨esc, spent, nm, sym, dec, escrow, spend, name, symbol, decimals, tail⟩ := h.tail
  unfold ConfidentialTokenMintImpactMachine.encode
  erw [h.keys, h.pending, h.memos, h.epochs]
  simp only [Root.ledger, balance, balances, escrow, spend, name, symbol, decimals, tail,
    h.initialized, h.supplyCell, guard, h.supplyBound, and_self, ↓reduceIte, amount_exact]
  rfl


private theorem is_map {node : Node} (ok : encodeMap state name child = some node) :
    ∃ es, node = .map es := by
  unfold encodeMap at ok
  split at ok <;> try contradiction
  obtain ⟨es, _, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp more
  exact ⟨es, (Option.some.inj result).symm⟩

/-- Extract each map and frozen slot from a successful encoding without
assuming any particular order of the source association lists. -/
theorem decompose
    (initialized : state.cells.lookup "initialized" = some (.bool Bool.true))
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (ok : encode state = some ledger) :
    ∃ r, ledger = r.ledger supply ∧ Encoded state r supply := by
  unfold encode at ok
  obtain ⟨keys, keyOk, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pending, pendingOk, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨memos, memosOk, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨epochs, epochsOk, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ks, rfl⟩ := is_map keyOk
  obtain ⟨ps, rfl⟩ := is_map pendingOk
  obtain ⟨ms, rfl⟩ := is_map memosOk
  obtain ⟨es, rfl⟩ := is_map epochsOk
  simp only [initialized, supplyCell] at ok
  obtain ⟨_, width, ok⟩ := Option.bind_eq_some_iff.mp ok
  have fits : supply.val ≤ uint128Max := by
    by_cases h : supply.val ≤ uint128Max
    · exact h
    · simp [guard, h] at width
  obtain ⟨bs, balance, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨esc, escrow, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨spent, spend, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨nm, name, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sym, symbol, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨dec, decimals, ok⟩ := Option.bind_eq_some_iff.mp ok
  let r : Root := ⟨ks, ps, ms, es, .frozenTree bs,
    [.frozenTree esc, .frozenTree spent, .frozenCell nm, .frozenCell sym, .frozenCell dec]⟩
  refine ⟨r, ?_, keyOk, pendingOk, memosOk, epochsOk, initialized, supplyCell, fits,
    ⟨bs, balance, rfl⟩, ⟨esc, spent, nm, sym, dec, escrow, spend, name, symbol, decimals, rfl⟩⟩
  cases ok
  rw [amount_exact supply]
  rfl


private theorem pair_source {k : Value} {v : LedgerValue} {bn : List Nat × Node}
    (encoded : pair child (k, v) = some bn) :
    k = .bytes 32 bn.1 ∧ child v = some bn.2 := by
  unfold pair at encoded
  dsimp only at encoded
  split at encoded <;> try contradiction
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨node, h, result⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  exact ⟨rfl, h⟩

theorem child_lookup (ok : entries.mapM (pair child) = some pairs) (addr : List Nat) :
    (entries.lookup (.bytes 32 addr)).mapM child = some (pairs.lookup addr) := by
  induction entries generalizing pairs with
  | nil =>
    cases ok
    rfl
  | cons item rest ih =>
    obtain ⟨k, v⟩ := item
    rw [List.mapM_cons] at ok
    obtain ⟨bn, packed, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, restOk, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    obtain ⟨rfl, encoded⟩ := pair_source packed
    rw [List.lookup_cons, List.lookup_cons]
    have eq : (Value.bytes 32 addr == Value.bytes 32 bn.1) = (addr == bn.1) := by rfl
    rw [eq]
    cases addr == bn.1
    · exact ih restOk
    · change some <$> child v = some (some bn.2)
      rw [encoded]
      rfl

private theorem mapM_length {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, selected, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    exact congrArg Nat.succ (ih selected)

private theorem memo_record {vs : List Value} {node : Node} (ok : record .memo vs = some node) :
    ∃ fields, node = .cell (.record .memo fields) ∧ fields.length = 3 := by
  unfold record at ok
  obtain ⟨_, count, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fields, encoded, result⟩ := Option.bind_eq_some_iff.mp more
  refine ⟨fields, (Option.some.inj result).symm, ?_⟩
  rw [mapM_length encoded]
  change guard (vs.length = 3) = (some _ : Option Unit) at count
  by_cases h : vs.length = 3
  · exact h
  · simp [guard, h] at count

theorem memo_shape {xs : List (List Value)} {node : Node} (ok : memoList xs = some node) :
    validMemoNode node = Bool.true ∧
    ∃ head tail, node = .array [head, tail, .cell (.u64 xs.length)] := by
  induction xs generalizing node with
  | nil =>
    cases ok
    exact ⟨rfl, .null, .null, rfl⟩
  | cons x xs ih =>
    rw [memoList] at ok
    obtain ⟨_, size, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head, fresh, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨tail, rest, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    obtain ⟨fields, rfl, len⟩ := memo_record fresh
    obtain ⟨_, _, _, rfl⟩ := ih rest
    refine ⟨?_, _, _, rfl⟩
    have room : xs.length + 1 < 2 ^ 64 := by
      by_cases h : xs.length + 1 < 2 ^ 64
      · exact h
      · simp [guard, h] at size
    simp [validMemoNode, len, ConfidentialTokenMintImpactPlan.RecordKind.fields, room]

private theorem scalar_exact (x : Scalar) : scalar x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem key_child (x y : Scalar) :
    keyChild (.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native x.val, .native y.val]) = some (.cell (.record .jubjubKey [x, y])) := by
  change record .jubjubKey [.native x.val, .native y.val] = _
  simp [record, ConfidentialTokenMintImpactPlan.RecordKind.fields, guard, scalar_exact, x.isLt, y.isLt]

private theorem pending_child (a b c d : Scalar) :
    pendingChild (.composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.native a.val, .native b.val, .native c.val, .native d.val]) =
        some (.cell (.record .pending [a, b, c, d])) := by
  change record .pending [.native a.val, .native b.val, .native c.val, .native d.val] = _
  simp [record, ConfidentialTokenMintImpactPlan.RecordKind.fields, guard, scalar_exact,
    a.isLt, b.isLt, c.isLt, d.isLt]

private theorem accounts (facts : GuardFacts w) (matched : Matched state w ms old)
    (encoded : Encoded state r supply) :
    r.keys.lookup (trace w.native).recipient = some (.cell (.record .jubjubKey (trace w.native).key)) ∧
    r.pending.lookup (trace w.native).recipient =
      some (.cell (.record .pending (trace w.native).previous)) := by
  obtain ⟨ks, foundKey, key⟩ := matched.account.records.registered
  obtain ⟨ps, foundPending, pending⟩ := matched.account.records.pending
  have keyLookup := child_lookup ((encode_map foundKey).mp encoded.keys).1
    (ConfidentialTokenMintNativeReads.recipient w.native)
  have pendingLookup := child_lookup ((encode_map foundPending).mp encoded.pending).1
    (ConfidentialTokenMintNativeReads.recipient w.native)
  rw [key, facts.keyX, facts.keyY, Option.mapM, key_child] at keyLookup
  rw [pending, facts.previous1X, facts.previous1Y, facts.previous2X, facts.previous2Y,
    Option.mapM, pending_child] at pendingLookup
  exact ⟨(Option.some.inj keyLookup).symm, (Option.some.inj pendingLookup).symm⟩

theorem trace_memos (matched : Matched state w ms old) :
    (trace w.native).memos = ms.isSome := by
  change decide (w.native "%input_memoListPresent" = one) = ms.isSome
  rw [matched.memoPresent]
  cases ms <;> rfl

theorem trace_epochs (matched : Matched state w ms old) :
    (trace w.native).epochs = old.isSome := by
  change decide (w.native "%input_epochPresent" = one) = old.isSome
  rw [matched.epochPresent]
  cases old <;> rfl


private theorem old_memo (matched : Matched state w ms old) (encoded : Encoded state r supply) :
    ∃ previous, memoList (ms.getD []) = some previous ∧
      r.memos.lookup (trace w.native).recipient =
        (if (trace w.native).memos then some previous else none) ∧
      ((trace w.native).memos = Bool.false → previous = emptyList) := by
  obtain ⟨rows, _, slot, _, memoRead, _⟩ := matched.account.history
  have looked := child_lookup ((encode_map slot).mp encoded.memos).1
    (ConfidentialTokenMintNativeReads.recipient w.native)
  rw [memoRead] at looked
  rw [trace_memos matched]
  cases ms with
  | none => exact ⟨emptyList, rfl, (Option.some.inj looked).symm, fun _ => rfl⟩
  | some xs =>
    change some <$> memoList xs = _ at looked
    cases found : memoList xs with
    | none => rw [found] at looked; contradiction
    | some node =>
      rw [found] at looked
      exact ⟨node, found, (Option.some.inj looked).symm, by simp⟩

private theorem old_epoch (matched : Matched state w ms old) (encoded : Encoded state r supply) :
    r.epochs.lookup (trace w.native).recipient =
        (if (trace w.native).epochs then some (.cell (.u64 (old.getD 0))) else none) ∧
      ((trace w.native).epochs = Bool.false → old.getD 0 = 0) := by
  obtain ⟨_, rows, _, slot, _, epochRead⟩ := matched.account.history
  have looked := child_lookup ((encode_map slot).mp encoded.epochs).1
    (ConfidentialTokenMintNativeReads.recipient w.native)
  rw [epochRead] at looked
  rw [trace_epochs matched]
  cases old with
  | none => exact ⟨(Option.some.inj looked).symm, fun _ => rfl⟩
  | some n =>
    change some <$> epochChild (.scalar (.uint (2 ^ 64 - 1) n)) = _ at looked
    rw [epochChild] at looked
    split at looked
    · exact ⟨(Option.some.inj looked).symm, by simp⟩
    · contradiction

/-- Obtain the actual encoded root and any old memo from the source state.
A missing list uses the canonical empty node. A present list must have
encoded successfully, even when the list itself has no entries. -/
theorem ready (facts : GuardFacts w) (matched : Matched state w ms old)
    (encoded : encode state = some ledger) :
    ∃ root previous, ledger = root.ledger (trace w.native).supply ∧
      memoList (ms.getD []) = some previous ∧ Encoded state root (trace w.native).supply ∧
      Ready root (trace w.native) previous (ms.getD []).length (old.getD 0) := by
  have initialized := matched.account.initialized
  rw [facts.initialized] at initialized
  obtain ⟨root, identity, slots⟩ := decompose initialized matched.supplyCell encoded
  obtain ⟨key, pending⟩ := accounts facts matched slots
  obtain ⟨previous, listOk, memos, emptyMemo⟩ := old_memo matched slots
  obtain ⟨epochs, emptyEpoch⟩ := old_epoch matched slots
  obtain ⟨valid, shape⟩ := memo_shape listOk
  refine ⟨root, previous, identity, listOk, slots, key, pending, memos, epochs,
    emptyMemo, emptyEpoch, valid, shape, ?_, ?_, ?_⟩
  · have room := matched.account.room
    omega
  · change (w.native "%input_epoch").val = _
    rw [← facts.epoch, matched.account.advanced]
  · change (w.native "%input_epoch").val < _
    rw [← facts.epoch]
    exact facts.width

end OpenZeppelinPort.ConfidentialTokenMintRootEncoding
