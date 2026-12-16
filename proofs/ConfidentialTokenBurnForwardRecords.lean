import proofs.ConfidentialTokenBurnReconstruct

namespace OpenZeppelinPort.ConfidentialTokenBurn.ForwardRecords

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (RecordKind)
open ConfidentialTokenBurnFrom.SourceEncoding (Tree Encoder entries encodeState getMap key Roots)
open ConfidentialTokenBurnFrom.NativeEscrow (Entries)

structure Found (state : LedgerState) (addr : List Nat) (v : Reads.Values) : Prop where
  initialized : state.cells.lookup "initialized" = some (.bool Bool.true)
  keys : ∃ src, state.trees.lookup "encryptionKeys" = some (.map src) ∧
    src.lookup (.bytes 32 addr) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native v.kx.val, .native v.ky.val])
  balances : ∃ src, state.trees.lookup "balances" = some (.map src) ∧
    src.lookup (.bytes 32 addr) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
      [.native v.a.val, .native v.b.val, .native v.c.val, .native v.d.val])

variable {state : LedgerState} {s : SourceState.Snapshot} {addr : List Nat}
  {v : Reads.Values}

/-- Recover the exact child, even when other keys precede the selected key. -/
private theorem child {f : Encoder} {src : Tree} {dst : Entries} {node : Node}
    (encoded : entries f src = some dst) (found : dst.lookup addr = some node) :
    ∃ x, src.lookup (.bytes 32 addr) = some x ∧ f x = some node := by
  have matched := ConfidentialTokenBurnFrom.SourceEncoding.lookup encoded addr
  rw [found] at matched
  cases h : src.lookup (.bytes 32 addr) with
  | none => rw [h] at matched; cases matched
  | some x =>
    obtain ⟨_, ok, same⟩ := ConfidentialTokenBurnFrom.SourceEncoding.present encoded h
    rw [found] at same
    cases same
    exact ⟨x, rfl, ok⟩

private def field (v : Value) : Option Scalar := do
  let .native n := v | none
  guard (n < Field.modulus)
  return scalar n

private theorem fields {vs : List Value} {xs : List Scalar} (ok : vs.mapM field = some xs) :
    vs = xs.map (fun x => Value.native x.val) := by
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
    rw [List.map_cons, head, ih ht]

private theorem unpack {kind : RecordKind} {vs : List Value} {xs : List Scalar}
    (ok : record kind vs = some (.cell (.record kind xs))) :
    vs = xs.map (fun x => Value.native x.val) := by
  unfold record at ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, packed, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact fields packed

private theorem key_tree {r : Roots} (encoded : encodeState state = some r) :
    ∃ src, state.trees.lookup "encryptionKeys" = some (.map src) ∧
      entries key src = some r.keys := by
  unfold encodeState at encoded
  obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  obtain ⟨_,keys,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  iterate 10
    obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  cases encoded
  unfold getMap at keys
  obtain ⟨input, root, ok⟩ := Option.bind_eq_some_iff.mp keys
  cases input <;> try contradiction
  exact ⟨_,root,ok⟩

/-- Successful preparation checks record types and rejects oversized native
fields before scalar conversion. No separate canonical-coordinate premise
is needed for the two entering records. -/
theorem recover (prepared : SourceState.prepare state = some s)
    (loaded : LedgerWitness.readRecord s addr = some v) : Found state addr v := by
  obtain ⟨encoded, balances, root, mapped⟩ := SourceState.prepared prepared
  obtain ⟨keys, keyRoot, keyMap⟩ := key_tree encoded
  have ready := LedgerWitness.read_iff.mp loaded
  refine ⟨(ConfidentialTokenBurnFrom.SourceEncoding.sound encoded).initialized,
    ⟨keys, keyRoot, ?_⟩, ⟨balances, root, ?_⟩⟩
  · obtain ⟨x, lookup, packed⟩ := child keyMap ready.registered
    unfold key at packed
    split at packed <;> try contradiction
    rw [lookup, unpack packed]
    rfl
  · obtain ⟨x, lookup, packed⟩ := child mapped ready.stored
    unfold SourceState.balance at packed
    split at packed <;> try contradiction
    rw [lookup, unpack packed]
    rfl

end OpenZeppelinPort.ConfidentialTokenBurn.ForwardRecords
