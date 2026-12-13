import proofs.ConfidentialTokenMintUpdates
import proofs.ConfidentialTokenMintRootEncoding

namespace OpenZeppelinPort.ConfidentialTokenMintPostEncoding

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply ConfidentialTokenMintUpdates
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintMachineLaws

/-- Filtering by one decoded key commutes with a successful partial encoding.
The order of every other entry is preserved, including its payload. -/
private theorem mapM_filter {α β : Type} (f : α → Option β)
    (p : α → _root_.Bool) (q : β → _root_.Bool)
    (agrees : ∀ x y, f x = some y → p x = q y)
    {xs : List α} {ys : List β} (success : xs.mapM f = some ys) :
    (xs.filter p).mapM f = some (ys.filter q) := by
  induction xs generalizing ys with
  | nil =>
    simp at success
    subst ys
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at success
    cases first : f x with
    | none => rw [first] at success; contradiction
    | some y =>
      cases more : xs.mapM f with
      | none => rw [first, more] at success; contradiction
      | some tail =>
        simp [first, more] at success
        subst ys
        rw [List.filter_cons, List.filter_cons, agrees x y first]
        split
        · simp [first, ih more]
        · exact ih more

private theorem unique_update {entries : Entries} (key : List Nat) (value : Node)
    (distinct : (entries.map Prod.fst).Nodup) :
    ((updateAssoc key value entries).map Prod.fst).Nodup := by
  rw [updateAssoc, List.map_cons, List.nodup_cons]
  refine ⟨?_, distinct.sublist (List.Sublist.map _ List.filter_sublist)⟩
  intro present
  obtain ⟨⟨k, v⟩, kept, rfl⟩ := List.mem_map.mp present
  simp [List.mem_filter] at kept

private theorem scalar_id (x : Scalar) : scalar x.val = x :=
  Fin.ext (scalar_no_wrap _ x.isLt)

private theorem pending_record (t : Trace) :
    record .pending [.native t.nextC1X.val, .native t.nextC1Y.val,
      .native t.nextC2X.val, .native t.nextC2Y.val] = some (.cell (.record .pending t.next)) := by
  simp [record, guard, ConfidentialTokenMintImpactPlan.RecordKind.fields,
    Trace.next, scalar_id]

private theorem memo_record (t : Trace) :
    record .memo [.native t.memoX.val, .native t.memoY.val, .native t.memoAmount.val] =
      some (.cell (.record .memo t.memo)) := by
  simp [record, guard, ConfidentialTokenMintImpactPlan.RecordKind.fields,
    Trace.memo, scalar_id]

open ConfidentialTokenMintRootEncoding

private theorem same_key (child : LedgerValue → Option Node) (addr : List Nat)
    (entryPair : Value × LedgerValue) (encodedPair : List Nat × Node)
    (ok : pair child entryPair = some encodedPair) :
    (!(entryPair.1 == .bytes 32 addr)) = (!(encodedPair.1 == addr)) := by
  obtain ⟨k, v⟩ := entryPair
  unfold pair at ok
  dsimp only at ok
  split at ok
  · rename_i bs
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rfl
  · contradiction

private theorem encode_update {state next : LedgerState} {name : String} {addr : List Nat}
    {value : LedgerValue} {node : Node} {entries : Entries} {child : LedgerValue → Option Node}
    (written : Updated state next name addr value)
    (valid : byteKey addr = Bool.true)
    (initial : encodeMap state name child = some (.map entries))
    (payload : child value = some node) :
    encodeMap next name child = some (.map (updateAssoc addr node entries)) := by
  obtain ⟨original, old, new⟩ := written
  obtain ⟨encoded, distinct⟩ := (encode_map old).mp initial
  refine (encode_map new).mpr ⟨?_, unique_update _ _ distinct⟩
  have kept := mapM_filter (pair child)
    (fun item => !(item.1 == .bytes 32 addr)) (fun item => !(item.1 == addr))
    (same_key child addr) encoded
  have fresh : pair child (.bytes 32 addr, value) = some (addr, node) := by
    simp [pair, guard, valid, payload]
  simp [updateAssoc, fresh, kept]

private theorem other_cell (name : String) (different : name ≠ "totalSupply")
    (value : Value) (cells : List (String × Value)) :
    (updateAssoc "totalSupply" value cells).lookup name = cells.lookup name := by
  simp only [updateAssoc, List.lookup_cons, beq_false_of_ne different]
  induction cells with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨key, v⟩ := item
    by_cases same : key = "totalSupply"
    · subst key
      simp [List.lookup_cons, beq_false_of_ne different, ih]
    · simp [List.lookup_cons, same, ih]

/-- Encode the source successor by commuting each ordered map update with
the checked key and child encoders. The previous memo node becomes the tail
of the new head. All unrelated ledger slots retain their entering values. -/
theorem post {state next : LedgerState} {r : Root} {t : Trace}
    {prior : List (List Value)} {oldMemo : Node} {oldEpoch : Nat}
    (before : Encoded state r t.supply)
    (valid : byteKey t.recipient = Bool.true)
    (memo : memoList prior = some oldMemo)
    (ready : Ready r t oldMemo prior.length oldEpoch)
    (bound : t.total.val ≤ uint128Max)
    (frame : MintAccountFrame t.recipient (supplyUpdatedState (mintInitial state) t.total.val) next)
    (written : Updated state next "pending" t.recipient
      (mintPendingCiphertext t.nextC1X.val t.nextC1Y.val t.nextC2X.val t.nextC2Y.val))
    (pushed : Updated state next "memos" t.recipient
      (.list ([.native t.memoX.val, .native t.memoY.val, .native t.memoAmount.val] :: prior)))
    (advanced : Updated state next "creditEpochs" t.recipient
      (.scalar (.uint (2 ^ 64 - 1) t.epoch))) :
    encode next = some ((r.after t oldMemo prior.length).ledger t.total) := by
  have trees : ∀ name, name ≠ "pending" → name ≠ "memos" → name ≠ "creditEpochs" →
      next.trees.lookup name = state.trees.lookup name := frame.otherTrees
  have cells : next.cells = updateAssoc "totalSupply" (.uint uint128Max t.total.val) state.cells :=
    congrArg LedgerState.cells frame.outsideTrees
  have frozen : ∀ name, name ≠ "totalSupply" → next.cells.lookup name = state.cells.lookup name :=
    fun name different => by rw [cells, other_cell name different]
  apply Encoded.encode
  constructor
  · change encodeMap next "encryptionKeys" keyChild = some (.map r.keys)
    have old := before.keys
    unfold encodeMap at old ⊢
    rw [trees _ (by decide) (by decide) (by decide)]
    exact old
  · exact encode_update written valid before.pending (pending_record t)
  · refine encode_update pushed valid before.memos ?_
    rw [memoChild, memoList]
    simp [guard, ready.room, memo_record, memo, Trace.consMemo]
  · refine encode_update advanced valid before.epochs ?_
    have width : t.epoch ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt ready.width
    simp [epochChild, width]
  · rw [frozen _ (by decide), before.initialized]
  · rw [cells]
    rfl
  · exact bound
  · rw [trees _ (by decide) (by decide) (by decide)]
    exact before.balances
  · rw [trees "escrow" (by decide) (by decide) (by decide),
      trees "escrowSpendEpochs" (by decide) (by decide) (by decide),
      frozen "name" (by decide), frozen "symbol" (by decide), frozen "decimals" (by decide)]
    exact before.tail

end OpenZeppelinPort.ConfidentialTokenMintPostEncoding
