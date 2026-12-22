import proofs.ConfidentialTokenBurnFromSourceEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalRecords

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (RecordKind)
open ConfidentialTokenMintSupply (uint128Max)
open NativeEscrow (Entries)
open RecordInputs (Pair Record)
open SourceEncoding (Tree Encoder entries encodeState encodeTree getMap key escrow Roots)

private abbrev natives (xs : List Scalar) : List Value := xs.map fun x => .native x.val

def keyValue (p : Pair) : LedgerValue := .composite
  (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native p.1.val, .native p.2.val]

def escrowValue (r : Record) : LedgerValue := .composite
  (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
  (r.values.map fun x => .native x.val)

/-- Every source ledger value that a burnFrom call reads. -/
structure Found (state : LedgerState) (owner spender : List Nat) (r : Record)
    (supply : DebitWitness.Amount) : Prop where
  initialized : state.cells.lookup "initialized" = some (.bool Bool.true)
  supply : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val)
  keys : ∃ src : Tree, state.trees.lookup "encryptionKeys" = some (.map src) ∧
    src.lookup (.bytes 32 owner) = some (keyValue r.ownerKey) ∧
    src.lookup (.bytes 32 spender) = some (keyValue r.spenderKey)
  escrow : ∃ owners spenders : Tree, state.trees.lookup "escrow" = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = some (escrowValue r)

variable {state : LedgerState} {r : Roots} {owner spender : List Nat} {out : LedgerRecord.Read}

private theorem child {f : Encoder} {src : Tree} {dst : Entries} {node : Node} {addr : List Nat}
    (encoded : entries f src = some dst) (found : dst.lookup addr = some node) :
    ∃ x, src.lookup (.bytes 32 addr) = some x ∧ f x = some node := by
  have matched := SourceEncoding.lookup encoded addr
  rw [found] at matched
  cases h : src.lookup (.bytes 32 addr) with
  | none => rw [h] at matched; cases matched
  | some x =>
    obtain ⟨_, ok, same⟩ := SourceEncoding.present encoded h
    rw [found] at same
    cases same
    exact ⟨x, rfl, ok⟩

private def field (v : Value) : Option Scalar := do
  let .native n := v | none
  guard (n < Field.modulus)
  return scalar n

private theorem fields {vs : List Value} {xs : List Scalar} (ok : vs.mapM field = some xs) :
    vs = natives xs := by
  induction vs generalizing xs with
  | nil => cases ok; rfl
  | cons x rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have head : x = Value.native a.val := by
      cases x <;> try contradiction
      simp [field, guard] at ha
      split at ha <;> try contradiction
      cases ha
      rw [scalar_no_wrap _ (by assumption)]
    rw [natives, List.map_cons, head, ih ht]

private theorem unpack {kind : RecordKind} {vs : List Value} {xs : List Scalar}
    (ok : record kind vs = some (.cell (.record kind xs))) : vs = natives xs := by
  unfold record at ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, packed, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact fields packed

private theorem map_source {f : Encoder} {name : String} {dst : Entries}
    (ok : getMap state name f = some dst) :
    ∃ src, state.trees.lookup name = some (.map src) ∧ entries f src = some dst := by
  unfold getMap at ok
  obtain ⟨v, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  exact ⟨_, found, ok⟩

private theorem maps (encoded : encodeState state = some r) :
    getMap state "encryptionKeys" key = some r.keys ∧
    getMap state "escrow" (encodeTree escrow) = some r.accounts := by
  unfold encodeState at encoded
  obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, keys, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_, accounts, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  iterate 8
    obtain ⟨_, _, encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  exact ⟨keys, accounts⟩

private theorem key_source {v : LedgerValue} {p : Pair}
    (ok : key v = some (LedgerRecord.key p)) : v = keyValue p := by
  unfold key at ok
  split at ok <;> try contradiction
  rw [unpack ok]
  rfl

/-- A ledger that encodes and whose native records resolve holds the matching
source records. The encoder already rejected wrong types and oversized fields. -/
theorem recover (encoded : encodeState state = some r)
    (loaded : LedgerRecord.resolve r.ledger owner spender = some out) :
    Found state owner spender out.data r.supply := by
  have sound := SourceEncoding.sound encoded
  have m := LedgerRecord.resolve_iff.mp loaded
  obtain ⟨keysAt, accountsAt⟩ := maps encoded
  have keyRoot : r.keys = out.keys := Node.map.inj (Option.some.inj m.root)
  have accountRoot : r.accounts = out.accounts := Node.map.inj (Option.some.inj m.accountsAt)
  rw [keyRoot] at keysAt
  rw [accountRoot] at accountsAt
  obtain ⟨src, root, mapped⟩ := map_source keysAt
  obtain ⟨owners, outer, nested⟩ := map_source accountsAt
  refine ⟨sound.initialized, sound.supply, ⟨src, root, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, lookup, packed⟩ := child mapped m.ownerAt
    rw [lookup, key_source packed]
  · obtain ⟨x, lookup, packed⟩ := child mapped m.spenderAt
    rw [lookup, key_source packed]
  · obtain ⟨x, lookup, packed⟩ := child nested m.allowancesAt
    cases x <;> try contradiction
    rename_i spenders
    obtain ⟨y, inner, leaf⟩ := child (SourceEncoding.tree_iff.mp packed) m.stored
    refine ⟨owners, spenders, outer, lookup, ?_⟩
    unfold escrow at leaf
    split at leaf <;> try contradiction
    rw [inner, unpack leaf]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.TotalRecords
