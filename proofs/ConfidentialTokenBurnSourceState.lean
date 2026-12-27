import proofs.ConfidentialTokenBurnImpactBytes
import proofs.ConfidentialTokenBurnFromSourceEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurn.SourceState

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open ConfidentialTokenTransferLedger (spendableAt spendableCiphertext)
open ConfidentialTokenBurnFrom.SourceEncoding (Roots Encoder encodeState entries packed present)
open Settlement (Frame Accounts coordinates)

def balance : Encoder
  | .composite (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext") fields =>
    record .spendable fields
  | _ => none

/-- Use the same twelve source slots as delegated burn. Direct burn also
needs to inspect the spendable map, which delegated burn carries unchanged. -/
structure Snapshot where
  roots : Roots
  balances : Accounts

def prepare (state : LedgerState) : Option Snapshot := do
  let r ← encodeState state
  let .map src := r.balances | none
  let xs ← entries balance src
  return ⟨r,xs⟩

def frame (r : Roots) : Frame :=
  ⟨.map r.keys, .frozenTree r.pending, .frozenTree r.memos, .frozenTree r.credits,
    .cell (bitCell Bool.true), [.map r.accounts, .map r.epochs, .frozenCell r.name,
      .frozenCell r.symbol, .frozenCell r.decimals]⟩

variable {state next : LedgerState} {s : Snapshot} {account : List Nat} {cost : Nat}
  {env outputs : EvalEnv} {ctx : EvalContext} {plan : ArtifactBytes.Bytes}

theorem prepared (ok : prepare state = some s) :
    encodeState state = some s.roots ∧
    ∃ src, state.trees.lookup "balances" = some (.map src) ∧ entries balance src = some s.balances := by
  unfold prepare at ok
  obtain ⟨r, encoded, ok⟩ := Option.bind_eq_some_iff.mp ok
  have old := (ConfidentialTokenBurnFrom.SourceEncoding.sound encoded).balances
  cases h : r.balances <;> rw [h] at ok <;> try contradiction
  rw [h] at old
  obtain ⟨xs, held, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨encoded, _, old, held⟩

theorem lookup (ok : prepare state = some s) (p q : Nat × Nat)
    (stored : spendableAt state account = some (spendableCiphertext p.1 p.2 q.1 q.2)) :
    s.balances.lookup account = some (.cell (.record .spendable (coordinates p q))) := by
  obtain ⟨_, src, atMap, encoded⟩ := prepared ok
  unfold spendableAt at stored
  rw [atMap] at stored
  have atKey : src.lookup (.bytes 32 account) = _ := stored
  obtain ⟨node, child, found⟩ := present encoded atKey
  have fields : record .spendable ([p.1,p.2,q.1,q.2].map Value.native) = some node := child
  obtain ⟨_, rfl⟩ := packed fields
  exact found

/-- Derive the two entering maps and initial supply from the source state.
The decoded plan uses source result coordinates, not a proposed successor. -/
theorem source_executes {G : Type} (model : TransferJubjubModel ctx G)
    (planOk : ImpactBytes.check plan = Bool.true) (ok : prepare state = some s)
    (reads : List Cell) (modulus : ctx.modulus = Field.modulus)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true)
    (valueInput : env.lookup "value" = some (.uint uint128Max cost))
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ initial secret key old1 old2 p q,
      let supply := s.roots.supply.val
      let v : Reads.Values := ⟨scalar key.1, scalar key.2, scalar old1.1, scalar old1.2,
        scalar old2.1, scalar old2.2⟩
      cost ≤ initial ∧ cost ≤ supply ∧ ctx.jubjub.mulGenerator secret = .ok key ∧
      spendableAt state account = some (spendableCiphertext old1.1 old1.2 old2.1 old2.2) ∧
      spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2) ∧
      model.base.decrypt secret old1 old2 = model.base.encode initial ∧
      model.base.decrypt secret p q = model.base.encode (initial - cost) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - cost)) ∧
      ImpactBytes.execute plan ctx (Reads.inputs supply cost account v p q)
        (Settlement.start (frame s.roots) s.balances (scalar supply) reads) =
        some (Settlement.start (frame s.roots) (Settlement.replace s.balances account (coordinates p q))
          (scalar (supply - cost)) (Reads.trace reads account v.keyFields v.balance ++
            [.scalar (NativeState.sized 16 (scalar supply))])) := by
  have encoded := ConfidentialTokenBurnFrom.SourceEncoding.sound (prepared ok).1
  have reg : ConfidentialTokenBurnFrom.Registration.Encoded state
      (Reads.vector (frame s.roots) s.balances (scalar s.roots.supply.val)) s.roots.keys :=
    ⟨rfl, fun _ => rfl, encoded.registration.registered⟩
  have bound : s.roots.supply.val ≤ uint128Max := Nat.le_sub_one_of_lt s.roots.supply.isLt
  unfold ImpactBytes.execute
  rw [ImpactBytes.sound planOk]
  exact Reads.source_run model reads modulus keyInput validKey valueInput encoded.supply bound reg
    (lookup ok) success

#eval show IO Unit from do
  let owner := List.range 32
  let k := Value.bytes 32 owner
  let pk := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native 1, .native 2]
  let ct := spendableCiphertext 3 4 5 6
  let ledger := fun bs => { ({} : LedgerState) with
    trees := [("encryptionKeys", .map [(k, pk)]), ("balances", bs), ("pending", .map []),
      ("memos", .map []), ("creditEpochs", .map []), ("escrow", .map []),
      ("escrowSpendEpochs", .map [])]
    cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max 17),
      ("name", .opaqueString "test"), ("symbol", .opaqueString "T"), ("decimals", .uint 255 2)] }
  let some s := prepare (ledger (.map [(k, ct)])) | throw <| IO.userError "missing burn snapshot"
  let xs := Reads.vector (frame s.roots) s.balances (scalar s.roots.supply.val)
  unless xs.length == 12 && s.roots.supply.val == 17 do throw <| IO.userError "incorrect burn slots"
  let some (.cell (.record .spendable parts)) := s.balances.lookup owner
    | throw <| IO.userError "missing spendable record"
  unless parts.map Fin.val == [3,4,5,6] do throw <| IO.userError "changed spendable record"
  for bad in [ct, .map [(k,ct), (k,ct)], .map [(k,pk)], .map [(.bytes 32 [0],ct)],
      .map [(.bytes 32 (256 :: owner.tail),ct)],
      .map [(k,spendableCiphertext 3 4 Field.modulus 6)],
      .map [(k,ct), (.bytes 32 owner.reverse, pk)]] do
    if (prepare (ledger bad)).isSome then throw <| IO.userError "accepted malformed balance map"
  IO.println "Direct burn checked 12 source ledger slots and rejected 7 malformed balance maps"

end OpenZeppelinPort.ConfidentialTokenBurn.SourceState
