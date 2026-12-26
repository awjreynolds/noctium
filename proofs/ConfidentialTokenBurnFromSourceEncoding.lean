import proofs.ConfidentialTokenBurnFromSourceArguments

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceEncoding

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (RecordKind)
open ConfidentialTokenMintSupply (uint128Max)
open NativeEscrow (Entries)

abbrev Tree := List (Value × LedgerValue)
abbrev Encoder := LedgerValue → Option Node

def address : Value → Option (List Nat)
  | .bytes 32 bs => some bs
  | _ => none

private theorem address_eq {v : Value} {bs : List Nat} (ok : address v = some bs) :
    v = .bytes 32 bs := by
  unfold address at ok
  split at ok <;> try contradiction
  cases ok
  rfl

/-- Scan every key before accepting the map, including unused branches. -/
def entries (f : Encoder) : Tree → Option Entries
  | [] => some []
  | (addr,v) :: rest => do
    let k ← address addr
    guard (byteKey k)
    let node ← f v
    let tail ← entries f rest
    guard ((tail.lookup k).isNone)
    return (k,node) :: tail

def encodeTree (f : Encoder) : Encoder
  | .map xs => Node.map <$> entries f xs
  | _ => none

def key : Encoder
  | .composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") fields =>
    record .jubjubKey fields
  | _ => none

def escrow : Encoder
  | .composite (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry") fields =>
    record .escrow fields
  | _ => none

def epoch : Encoder
  | .scalar (.uint maximum n) =>
    if maximum = 2^64-1 ∧ n ≤ maximum then some (EpochInit.epochCell n) else none
  | _ => none

variable {f : Encoder} {src : Tree} {dst : Entries} {addr : List Nat}
  {value : LedgerValue} {node : Node}

theorem lookup (ok : entries f src = some dst) (addr : List Nat) :
    (src.lookup (.bytes 32 addr)).mapM f = some (dst.lookup addr) := by
  induction src generalizing dst with
  | nil => cases ok; rfl
  | cons item rest ih =>
    obtain ⟨k,v⟩ := item
    rw [entries] at ok
    obtain ⟨k', found, restOk⟩ := Option.bind_eq_some_iff.mp ok
    have eq := address_eq found
    subst k
    · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp restOk
      obtain ⟨out, child, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail, sub, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      rw [List.lookup_cons, List.lookup_cons]
      have same : (Value.bytes 32 addr == Value.bytes 32 k') = (addr == k') := rfl
      rw [same]
      cases addr == k'
      · exact ih sub
      · change some <$> f v = some (some out)
        rw [child]
        rfl

theorem present (ok : entries f src = some dst) (found : src.lookup (.bytes 32 addr) = some value) :
    ∃ n, f value = some n ∧ dst.lookup addr = some n := by
  have h := lookup ok addr
  rw [found] at h
  change some <$> f value = some (dst.lookup addr) at h
  cases hv : f value with
  | none => rw [hv] at h; contradiction
  | some n => rw [hv] at h; exact ⟨n,rfl,(Option.some.inj h).symm⟩

theorem tree_iff : encodeTree f (.map src) = some (.map dst) ↔ entries f src = some dst := by
  simp [encodeTree]

private def fieldValue (v : Value) : Option Scalar := do
  let .native n := v | none
  guard (n < Field.modulus)
  return scalar n

private theorem native_fields {ns : List Nat} {fields : List Scalar}
    (ok : (ns.map Value.native).mapM fieldValue = some fields) :
    (∀ n ∈ ns, n < Field.modulus) ∧ fields = ns.map scalar := by
  induction ns generalizing fields with
  | nil => cases ok; exact ⟨by simp,rfl⟩
  | cons n ns ih =>
    rw [List.map_cons, List.mapM_cons] at ok
    obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [fieldValue,guard] at ha
    split at ha <;> try contradiction
    cases ha
    obtain ⟨small,rfl⟩ := ih ht
    exact ⟨List.forall_mem_cons.mpr ⟨by assumption,small⟩,rfl⟩

theorem packed {kind : RecordKind} {ns : List Nat}
    (ok : record kind (ns.map Value.native) = some node) :
    (∀ n ∈ ns, n < Field.modulus) ∧ node = .cell (.record kind (ns.map scalar)) := by
  unfold record at ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fields, hf, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  change (ns.map Value.native).mapM fieldValue = some fields at hf
  obtain ⟨bounded,rfl⟩ := native_fields hf
  exact ⟨bounded,rfl⟩

variable {state : LedgerState} {xs : Ledger} {keys accounts : Entries}

theorem registration (root : xs[0]? = some (.map keys))
    (init : xs[5]? = some (.cell (bitCell Bool.true)))
    (found : state.trees.lookup "encryptionKeys" = some (.map src))
    (ok : entries key src = some keys) : Registration.Encoded state xs keys := by
  refine ⟨root, fun _ => init, ?_⟩
  intro id point source h stored
  rw [found] at h
  cases h
  obtain ⟨n, child, wire⟩ := present ok stored
  have encoded : record .jubjubKey ([point.1, point.2].map Value.native) = some n := child
  obtain ⟨canonical, rfl⟩ := packed encoded
  exact ⟨canonical _ (by simp),canonical _ (by simp),wire⟩

theorem escrow_path (found : state.trees.lookup "escrow" = some (.map src))
    (ok : entries (encodeTree escrow) src = some accounts) (owner spender : List Nat) :
    EscrowRead.EncodesPath state accounts owner spender := by
  rintro coords ⟨owners,spenders,root,outer,inner,_⟩
  rw [found] at root
  cases root
  obtain ⟨node, child, parent⟩ := present ok outer
  simp only [encodeTree] at child
  cases mapped : entries escrow spenders with
  | none => simp [mapped] at child
  | some pairs =>
    rw [mapped] at child
    cases child
    obtain ⟨leaf, result, stored⟩ := present mapped inner
    have encoded : record .escrow (coords.map Value.native) = some leaf := result
    obtain ⟨canonical,rfl⟩ := packed encoded
    exact ⟨canonical,pairs,parent,stored⟩

structure Roots where
  keys : Entries
  balances : LedgerValue
  pending : LedgerValue
  memos : LedgerValue
  credits : LedgerValue
  supply : DebitWitness.Amount
  accounts : Entries
  epochs : Entries
  name : Value
  symbol : Value
  decimals : Value

def Roots.ledger (r : Roots) : Ledger :=
  [.map r.keys, .frozenTree r.balances, .frozenTree r.pending, .frozenTree r.memos,
   .frozenTree r.credits, .cell (bitCell Bool.true),
   .cell (.scalar (NativeState.sized 16 (scalar r.supply.val))),
   .map r.accounts, .map r.epochs, .frozenCell r.name, .frozenCell r.symbol, .frozenCell r.decimals]

def getMap (state : LedgerState) (name : String) (f : Encoder) : Option Entries := do
  let .map src ← state.trees.lookup name | none
  entries f src

def getSupply : Option Value → Option DebitWitness.Amount
  | some (.uint maximum n) =>
    if maximum = uint128Max then
      if h : n < 2^128 then some ⟨n,h⟩ else none
    else none
  | _ => none

/-- Encode only the roots used by burnFrom. Carry every other slot unchanged. -/
def encodeState (state : LedgerState) : Option Roots := do
  guard (state.cells.lookup "initialized" = some (.bool Bool.true))
  let keys ← getMap state "encryptionKeys" key
  let supply ← getSupply (state.cells.lookup "totalSupply")
  let accounts ← getMap state "escrow" (encodeTree escrow)
  let epochs ← getMap state "escrowSpendEpochs" (encodeTree epoch)
  let balances ← state.trees.lookup "balances"
  let pending ← state.trees.lookup "pending"
  let memos ← state.trees.lookup "memos"
  let credits ← state.trees.lookup "creditEpochs"
  let name ← state.cells.lookup "name"
  let symbol ← state.cells.lookup "symbol"
  let decimals ← state.cells.lookup "decimals"
  return ⟨keys,balances,pending,memos,credits,supply,accounts,epochs,name,symbol,decimals⟩

private theorem map_source {name : String} (ok : getMap state name f = some dst) :
    ∃ input, state.trees.lookup name = some (.map input) ∧ entries f input = some dst := by
  unfold getMap at ok
  obtain ⟨v, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  exact ⟨_, found, ok⟩

private theorem supply_source {v : Option Value} {s : DebitWitness.Amount}
    (ok : getSupply v = some s) : v = some (.uint uint128Max s.val) := by
  unfold getSupply at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  congr 2

variable {r : Roots}

structure Encoded (state : LedgerState) (r : Roots) : Prop where
  initialized : state.cells.lookup "initialized" = some (.bool Bool.true)
  registration : Registration.Encoded state r.ledger r.keys
  escrow : ∀ owner spender, EscrowRead.EncodesPath state r.accounts owner spender
  supply : state.cells.lookup "totalSupply" = some (.uint uint128Max r.supply.val)
  nativeSupply : LedgerCounter.readSupply r.ledger = some r.supply
  counters : ∃ input, state.trees.lookup "escrowSpendEpochs" = some (.map input) ∧
    entries (encodeTree epoch) input = some r.epochs
  balances : state.trees.lookup "balances" = some r.balances
  pending : state.trees.lookup "pending" = some r.pending
  memos : state.trees.lookup "memos" = some r.memos
  credits : state.trees.lookup "creditEpochs" = some r.credits
  name : state.cells.lookup "name" = some r.name
  symbol : state.cells.lookup "symbol" = some r.symbol
  decimals : state.cells.lookup "decimals" = some r.decimals

theorem sound (ok : encodeState state = some r) : Encoded state r := by
  unfold encodeState at ok
  obtain ⟨_, init, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, keys, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, supply, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, accounts, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, epochs, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, balances, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, pending, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, memos, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, credits, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, name, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, symbol, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, decimals, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨_, found, mapped⟩ := map_source keys
  obtain ⟨_, outer, nested⟩ := map_source accounts
  refine ⟨?_, registration rfl rfl found mapped, escrow_path outer nested,
    supply_source supply, LedgerCounter.supply_iff.mpr rfl, map_source epochs,
    balances, pending, memos, credits, name, symbol, decimals⟩
  apply Classical.byContradiction
  intro bad
  simp [guard, bad, show (failure : Option Unit) = none from rfl] at init

def priorAt (state : LedgerState) (owner spender : List Nat) (prior : Option Nat) : Prop :=
  ∃ owners, state.trees.lookup "escrowSpendEpochs" = some (.map owners) ∧
    ((owners.lookup (.bytes 32 owner) = none ∧ prior = none) ∨
     ∃ spenders, owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
       spenders.lookup (.bytes 32 spender) =
         prior.map fun n => LedgerValue.scalar (.uint (2^64-1) n))

private theorem epoch_source {v : LedgerValue} {n : Nat}
    (ok : epoch v = some (EpochInit.epochCell n)) :
    v = .scalar (.uint (2^64-1) n) := by
  unfold epoch at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h
  simp only [EpochInit.epochCell, Option.some.injEq, Node.cell.injEq, Cell.u64.injEq] at ok
  rw [ok, h.1]

private theorem prior_source {prior : Option Nat} (ok : entries epoch src = some dst)
    (stored : dst.lookup addr = prior.map EpochInit.epochCell) :
    src.lookup (.bytes 32 addr) = prior.map fun n => LedgerValue.scalar (.uint (2^64-1) n) := by
  have h := lookup ok addr
  rw [stored] at h
  cases e : src.lookup (.bytes 32 addr) with
  | none => rw [e] at h; cases prior <;> first | rfl | cases h
  | some v =>
    rw [e] at h
    change some <$> epoch v = some (prior.map EpochInit.epochCell) at h
    cases hv : epoch v with
    | none => rw [hv] at h; contradiction
    | some out =>
      rw [hv] at h
      cases prior with
      | none => cases h
      | some n =>
        have eq : out = EpochInit.epochCell n := Option.some.inj (Option.some.inj h)
        subst out
        exact congrArg some (epoch_source hv)

theorem counter_source {owner spender : List Nat} {snap : LedgerCounter.Snapshot}
    (encoded : encodeState state = some r)
    (readAt : LedgerCounter.resolve r.ledger owner spender = some snap) :
    priorAt state owner spender snap.prior ∧ snap.next.val = snap.prior.getD 0 + 1 := by
  obtain ⟨owners, root, mapped⟩ := (sound encoded).counters
  obtain ⟨slot, outer, stored, next⟩ := LedgerCounter.resolve_iff.mp readAt
  refine ⟨⟨owners, root, ?_⟩, next⟩
  have same : r.epochs = snap.owners := Node.map.inj (Option.some.inj slot)
  rw [← same] at outer
  cases parent : owners.lookup (.bytes 32 owner) with
  | none =>
    have h := lookup mapped owner
    rw [parent, outer] at h
    cases prev : snap.previous with
    | none =>
      rw [prev] at stored
      left
      exact ⟨rfl, by cases e : snap.prior <;> rw [e] at stored <;> first | rfl | contradiction⟩
    | some xs => rw [prev] at h; cases h
  | some v =>
    obtain ⟨n, encodedParent, atOwner⟩ := present mapped parent
    cases v <;> try contradiction
    rename_i children
    rw [atOwner] at outer
    cases prev : snap.previous with
    | none => rw [prev] at outer; contradiction
    | some xs =>
      rw [prev] at outer stored
      have eq : n = .map xs := Option.some.inj outer
      subst n
      exact Or.inr ⟨children, rfl, prior_source (tree_iff.mp encodedParent) stored⟩

open ConfidentialTokenMintNativeMeaning (Witness)
open CompleteWitness (params readState prepare)

/-- The supply bound and requested counter refer to the source ledger.
The claim requires successful encoding, matching call bindings and
completed oracle preparation. It does not assume a source execution. -/
theorem source_iff {bytes : ArtifactBytes.Bytes} {ctx : EvalContext} {env : EvalEnv}
    {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
    {s : CompleteWitness.State} {out : CompleteWitness.Result}
    (checked : CurveCircuit.check bytes = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (base : Witness) (hash : Hash) :
    let a := params i owner req s
    let w := CompleteWitness.build a out base
    state.cells.lookup "totalSupply" = some (.uint uint128Max r.supply.val) ∧
    priorAt state owner s.d.caller s.epochData.prior ∧
    env.lookup "value" = some (.uint uint128Max i.amount.val) ∧
    env.lookup "spendEpoch" = some (.uint (2^64-1) req.val) ∧
    (FullCircuit.Satisfies ctx hash NativeProgram.expected w (CompleteWitness.streams a out base) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ r.supply.val ∧
      req.val = s.epochData.prior.getD 0 + 1) := by
  have roots := sound encoded
  have src := CompleteWitness.read_sound loaded
  have eq := Option.some.inj (roots.nativeSupply.symm.trans src.supply)
  have input := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings, List.forall_mem_cons] at input
  obtain ⟨_,_,_,_,_,_,_,epochAt,amountAt,_⟩ := input
  refine ⟨roots.supply, (counter_source encoded src.epochData).1, amountAt, epochAt, ?_⟩
  rw [eq]
  exact CompleteWitness.ledger_iff checked modulus loaded ok base hash

#eval show IO Unit from do
  let owner := List.range 32
  let spender := owner.reverse
  let k := Value.bytes 32 owner
  let sk := Value.bytes 32 spender
  let pk := LedgerValue.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
    [.native 1,.native 2]
  let account := fun (ns : List Nat) => LedgerValue.map [(sk,.composite
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry") (ns.map Value.native))]
  let ledger := fun ks es epochs supply => { ({} : LedgerState) with
    trees := [("encryptionKeys",.map ks), ("balances",.map []), ("pending",.map []),
      ("memos",.map []), ("creditEpochs",.map []), ("escrow",.map es),
      ("escrowSpendEpochs",.map epochs)]
    cells := [("initialized",.bool Bool.true), ("totalSupply",.uint uint128Max supply),
      ("name",.opaqueString "test"), ("symbol",.opaqueString "T"), ("decimals",.uint 255 2)] }
  let ks := [(k,pk),(sk,pk)]
  let es := [(k,account (List.range 11))]
  let epochMap := fun n => [(k,LedgerValue.map [(sk,.scalar (.uint (2^64-1) n))])]
  for (epochs, expected) in [([],some 1), ([(k,LedgerValue.map [])],some 1),
      (epochMap 5,some 6), (epochMap (2^64-1),none)] do
    let some roots := encodeState (ledger ks es epochs 9) | throw <| IO.userError "ledger encoding failed"
    unless roots.ledger.length == 12 && (LedgerRecord.resolve roots.ledger owner spender).isSome &&
        (LedgerCounter.readSupply roots.ledger).map Fin.val == some 9 &&
        (LedgerCounter.resolve roots.ledger owner spender).map (·.next.val) == expected do
      throw <| IO.userError "encoded burnFrom inputs differ"
  for bad in [ledger ((k,pk)::ks) es [] 9, ledger [(Value.bytes 32 [0],pk)] es [] 9,
      ledger ks [(k,account (List.range 10))] [] 9,
      ledger ks [(k,account (Field.modulus :: List.range 10))] [] 9,
      ledger ks es (epochMap (2^64)) 9, ledger ks es [] (2^128),
      ledger ks es [(k,.map [(sk,.scalar (.uint 255 1))])] 9,
      ledger ks es [(k,.map [(sk,.scalar (.uint (2^64-1) 1)),(sk,.scalar (.uint (2^64-1) 2))])] 9] do
    if (encodeState bad).isSome then throw <| IO.userError "accepted invalid ledger"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceEncoding
