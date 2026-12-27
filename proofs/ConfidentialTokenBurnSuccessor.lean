import proofs.ConfidentialTokenBurnSourceState
import proofs.ConfidentialTokenBurnFromMapUpdate
import Noctium.Verification.GenericStateEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceState

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)
open ConfidentialTokenBurnFrom.SourceEncoding (Roots Tree encodeState entries getMap getSupply present packed
  key epoch escrow encodeTree)
open ConfidentialTokenBurnFrom.DebitWitness (Amount)
open Settlement (Frame Accounts coordinates)

variable {state next : LedgerState} {s : Snapshot} {account : List Nat} {cost : Nat}
  {env outputs : EvalEnv} {ctx : EvalContext} {plan : ArtifactBytes.Bytes}

private theorem reencode {r : Roots} {newMap : Tree} {n : Amount}
    (encoded : encodeState state = some r)
    (trees : next.trees = updateAssoc "balances" (.map newMap) state.trees)
    (cells : next.cells = updateAssoc "totalSupply" (.uint uint128Max n.val) state.cells) :
    encodeState next = some { r with balances := .map newMap, supply := n } := by
  have keepMap (name : String) (diff : name ≠ "balances") :
      next.trees.lookup name = state.trees.lookup name := by
    rw [trees]
    exact GenericStateEncoding.updateEntry_lookup_other _ _ _ _ diff
  have keepCell (name : String) (diff : name ≠ "totalSupply") :
      next.cells.lookup name = state.cells.lookup name := by
    rw [cells]
    exact GenericStateEncoding.updateEntry_lookup_other _ _ _ _ diff
  have amount : getSupply (next.cells.lookup "totalSupply") = some n := by
    rw [cells, updateAssoc, List.lookup_cons_self]
    simp [getSupply,n.isLt]
  have updated : next.trees.lookup "balances" = some (.map newMap) := by
    rw [trees, updateAssoc, List.lookup_cons_self]
  unfold encodeState at encoded ⊢
  obtain ⟨_, init, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, keys, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, accounts, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, counters, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, pending, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, memos, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, credits, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, name, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, symbol, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, decimals, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  have maps (name : String) (f : ConfidentialTokenBurnFrom.SourceEncoding.Encoder)
      (diff : name ≠ "balances") : getMap next name f = getMap state name f := by
    unfold getMap
    rw [keepMap name diff]
  rw [keepCell "initialized" (by decide), maps "encryptionKeys" key (by decide),
    maps "escrow" (encodeTree escrow) (by decide),
    maps "escrowSpendEpochs" (encodeTree epoch) (by decide),
    keepMap "pending" (by decide), keepMap "memos" (by decide), keepMap "creditEpochs" (by decide),
    keepCell "name" (by decide), keepCell "symbol" (by decide), keepCell "decimals" (by decide)]
  simp only [init, keys, amount, accounts, counters, updated, pending, memos, credits,
    name, symbol, decimals, Option.bind_eq_bind, Option.bind_some]
  rfl

def canonical (p q : Nat × Nat) : Prop :=
  p.1 < Field.modulus ∧ p.2 < Field.modulus ∧ q.1 < Field.modulus ∧ q.2 < Field.modulus

private theorem record_ok {p q : Nat × Nat} (ok : canonical p q) :
    balance (spendableCiphertext p.1 p.2 q.1 q.2) =
      some (.cell (.record .spendable (coordinates p q))) := by
  obtain ⟨a,b,c,d⟩ := ok
  simp [balance, spendableCiphertext, record, ConfidentialTokenMintImpactPlan.RecordKind.fields,
    List.mapM_cons, a,b,c,d,guard,coordinates]

def remaining (s : Snapshot) (cost : Nat) : Amount :=
  ⟨s.roots.supply.val - cost, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.roots.supply.isLt⟩

def machine (s : Snapshot) (reads : List Cell) :=
  Settlement.start (frame s.roots) s.balances (scalar s.roots.supply.val) reads

private theorem canonical_of_prepared {t : Snapshot} {p q : Nat × Nat}
    (accepted : prepare next = some t)
    (written : spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2)) :
    canonical p q := by
  obtain ⟨_, src, root, mapped⟩ := prepared accepted
  unfold spendableAt at written
  rw [root] at written
  have atKey : src.lookup (.bytes 32 account) = _ := written
  obtain ⟨node, child, _⟩ := present mapped atKey
  have fields : record .spendable ([p.1,p.2,q.1,q.2].map Value.native) = some node := child
  obtain ⟨small, _⟩ := packed fields
  exact ⟨small _ (by simp), small _ (by simp), small _ (by simp), small _ (by simp)⟩

/-- The source writes a raw point pair. Encoding the entire successor
succeeds exactly when its four coordinates fit the native field. -/
theorem successor_iff {p q : Nat × Nat}
    (ok : prepare state = some s)
    (modulus : ctx.modulus = Field.modulus)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true)
    (valueInput : env.lookup "value" = some (.uint uint128Max cost))
    (enough : cost ≤ s.roots.supply.val)
    (written : spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2))
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    (∃ t, prepare next = some t ∧ frame t.roots = frame s.roots ∧
      t.balances = Settlement.replace s.balances account (coordinates p q) ∧
      t.roots.supply = remaining s cost) ↔ canonical p q := by
  constructor
  · rintro ⟨t, accepted, _⟩
    exact canonical_of_prepared accepted written
  · intro good
    obtain ⟨encoded, src, root, mapped⟩ := prepared ok
    have trees := burn_tree_update keyInput root written success
    have bound : s.roots.supply.val ≤ uint128Max := Nat.le_sub_one_of_lt s.roots.supply.isLt
    have old := (ConfidentialTokenBurnFrom.SourceEncoding.sound encoded).supply
    have cells := (burn_decreases_supply ctx env outputs state next _ _ modulus old valueInput
      bound (Nat.le_trans enough bound) success).2.2
    have encodedNext := reencode (n := remaining s cost) encoded trees cells
    have balances := ConfidentialTokenBurnFrom.MapUpdate.update mapped validKey (record_ok good)
    let updated := updateAssoc (.bytes 32 account) (spendableCiphertext p.1 p.2 q.1 q.2) src
    refine ⟨⟨{ s.roots with balances := .map updated, supply := remaining s cost },
      Settlement.replace s.balances account (coordinates p q)⟩, ?_, rfl, rfl, rfl⟩
    unfold prepare
    rw [encodedNext]
    simp only [Option.bind_eq_bind, Option.bind_some, balances]
    rfl

/-- Compare all twelve slots against an independently re-encoded successor.
The coordinate check is explicit because the abstract oracle returns naturals. -/
theorem source_successor {G : Type} (model : TransferJubjubModel ctx G)
    (planOk : ImpactBytes.check plan = Bool.true) (ok : prepare state = some s)
    (reads : List Cell) (modulus : ctx.modulus = Field.modulus)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true)
    (valueInput : env.lookup "value" = some (.uint uint128Max cost))
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ (p q : Nat × Nat) (v : Reads.Values),
      spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2) ∧
      (canonical p q ↔ ∃ t, prepare next = some t ∧
        ImpactBytes.execute plan ctx (Reads.inputs s.roots.supply.val cost account v p q)
          (machine s reads) = some (machine t (Reads.trace reads account v.keyFields v.balance ++
            [.scalar (NativeState.sized 16 (scalar s.roots.supply.val))]))) := by
  obtain ⟨_, _, key, a, b, p, q, _, enough, _, _, written, _, _, _, run⟩ :=
    source_executes model planOk ok reads modulus keyInput validKey valueInput success
  let v : Reads.Values := ⟨scalar key.1, scalar key.2, scalar a.1, scalar a.2,
    scalar b.1, scalar b.2⟩
  refine ⟨p, q, v, written, ?_⟩
  constructor
  · intro good
    obtain ⟨t, accepted, same, changed, debited⟩ :=
      (successor_iff (p := p) (q := q) ok modulus keyInput validKey valueInput enough written success).mpr good
    refine ⟨t, accepted, ?_⟩
    unfold machine
    rw [same, changed, debited]
    exact run
  · rintro ⟨t, accepted, _⟩
    exact canonical_of_prepared accepted written

end OpenZeppelinPort.ConfidentialTokenBurn.SourceState
