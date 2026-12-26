import proofs.ConfidentialTokenBurnFromRecordCircuit

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.LedgerRecord

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open NativeEscrow (Entries)
open RecordInputs (Pair Record)

structure Read where
  keys : Entries
  accounts : Entries
  allowances : Entries
  data : Record

def readMap : Option Node → Option Entries
  | some (.map entries) => some entries
  | _ => none

def readKey : Option Node → Option Pair
  | some (.cell (.record .jubjubKey [x,y])) => some (x,y)
  | _ => none

def readEscrow (ownerKey spenderKey : Pair) : Option Node → Option Record
  | some (.cell (.record .escrow [a,b,c,d,e,f,g,h,j,k,m])) =>
    some ⟨ownerKey, spenderKey, (a,b), (c,d), (e,f), (g,h), (j,k), m⟩
  | _ => none

def resolve (xs : Ledger) (owner spender : List Nat) : Option Read := do
  let keys ← readMap xs[0]?
  let some (Node.cell (.scalar flag)) := xs[5]? | none
  guard (flag = NativeState.boolean Bool.true)
  let sk ← readKey (keys.lookup spender)
  let ok ← readKey (keys.lookup owner)
  let accounts ← readMap xs[7]?
  let allowances ← readMap (accounts.lookup owner)
  let data ← readEscrow ok sk (allowances.lookup spender)
  return ⟨keys, accounts, allowances, data⟩

def key (p : Pair) : Node := .cell (.record .jubjubKey [p.1,p.2])
def escrow (r : Record) : Node := .cell (.record .escrow r.values)

structure Matches (xs : Ledger) (owner spender : List Nat) (out : Read) : Prop where
  root : xs[0]? = some (.map out.keys)
  initialized : xs[5]? = some (.cell (bitCell Bool.true))
  spenderAt : out.keys.lookup spender = some (key out.data.spenderKey)
  ownerAt : out.keys.lookup owner = some (key out.data.ownerKey)
  accountsAt : xs[7]? = some (.map out.accounts)
  allowancesAt : out.accounts.lookup owner = some (.map out.allowances)
  stored : out.allowances.lookup spender = some (escrow out.data)

private theorem map_iff {n : Option Node} {m : Entries} :
    readMap n = some m ↔ n = some (.map m) := by
  constructor
  · unfold readMap
    split <;> simp_all
  · rintro rfl; rfl

private theorem key_iff {n : Option Node} {p : Pair} :
    readKey n = some p ↔ n = some (key p) := by
  constructor
  · unfold readKey
    split
    · intro h
      cases Option.some.inj h
      rfl
    · intro h; contradiction
  · rintro rfl; rfl

private theorem escrow_iff {n : Option Node} {r : Record} {ok sk : Pair} :
    readEscrow ok sk n = some r ↔
      r.ownerKey = ok ∧ r.spenderKey = sk ∧ n = some (escrow r) := by
  constructor
  · unfold readEscrow
    split
    · intro h
      cases Option.some.inj h
      exact ⟨rfl,rfl,rfl⟩
    · intro h; contradiction
  · rintro ⟨rfl,rfl,rfl⟩; rfl

variable {xs : Ledger} {owner spender : List Nat} {out : Read}

theorem resolve_iff : resolve xs owner spender = some out ↔ Matches xs owner spender out := by
  constructor
  · unfold resolve
    simp only [Option.bind_eq_some_iff, bind, pure]
    rintro ⟨keys, root, rest⟩
    split at rest
    next flag init =>
      simp only [guard, Option.bind_eq_some_iff, map_iff, key_iff, escrow_iff,
        Option.some.injEq] at rest
      split at rest
      next eq =>
        subst flag
        obtain ⟨_, _, sk, sp, ok, ow, accounts, a, allowances, b, data, ⟨rfl,rfl,c⟩, rfl⟩ := rest
        exact ⟨map_iff.mp root, init, sp, ow, a,b,c⟩
      next => simp at rest
    next => simp at rest
  · rintro ⟨root, init, sp, ow, a, b, c⟩
    unfold resolve
    rw [root]
    simp only [readMap, bind, Option.bind, init, bitCell, guard,
      show scalar 1 = one from rfl, ↓reduceIte, pure, sp, ow, a, b, c, readKey,
      key, readEscrow, escrow, RecordInputs.Record.values]

open ConfidentialTokenMintNativeMeaning (Witness)

/-- The public read wires contain exactly the two key records and all
eleven escrow fields obtained from the modeled pre-call ledger. -/
theorem wires {w : Witness} (resolved : resolve xs owner spender = some out)
    (bound : RecordInputs.Bound out.data w) :
    xs[0]? = some (.map out.keys) ∧ xs[5]? = some (.cell (bitCell Bool.true)) ∧
    out.keys.lookup owner = some (.cell (.record .jubjubKey
      [w.native Registration.ox, w.native Registration.oy])) ∧
    out.keys.lookup spender = some (.cell (.record .jubjubKey
      [w.native Registration.sx, w.native Registration.sy])) ∧
    xs[7]? = some (.map out.accounts) ∧ out.accounts.lookup owner = some (.map out.allowances) ∧
    out.allowances.lookup spender = some (.cell (.record .escrow (EscrowRead.oldFields w.native))) := by
  obtain ⟨root, init, sp, ow, a, b, c⟩ := resolve_iff.mp resolved
  obtain ⟨recordEq, ownerEq, spenderEq⟩ := RecordCircuit.stored_values bound
  rw [recordEq, ownerEq, spenderEq]
  exact ⟨root, init, ow, sp, a, b, c⟩

#eval show IO Unit from do
  let owner := List.range 32
  let spender := owner.reverse
  let ok := key (scalar 1, scalar 2)
  let sk := key (scalar 3, scalar 4)
  let keys := [(owner,ok),(spender,sk)]
  let fields := (List.range 11).map scalar
  let leaf := Node.cell (.record .escrow fields)
  let accounts := fun n => Node.map [(owner, .map [(spender,n)])]
  let mk := fun ks flag es => [Node.map ks,.null,.null,.null,.null,flag,.null,es]
  let flag := Node.cell (bitCell Bool.true)
  let good := mk keys flag (accounts leaf)
  let some result := resolve good owner spender | throw <| IO.userError "record read failed"
  unless result.data.values == fields && result.data.ownerKey == (one, scalar 2) &&
      result.data.spenderKey == (scalar 3,scalar 4) do throw <| IO.userError "wrong record order"
  for bad in [good.set 0 .null, good.set 5 (.cell (bitCell Bool.false)),
      good.set 5 (.cell (fieldCell 1)),
      good.set 7 .null,
      good.set 0 (.map [(spender,sk)]), good.set 0 (.map [(owner,ok)]),
      good.set 0 (.map [(owner,ok),(spender,.cell (.record .jubjubKey [one]))]),
      good.set 0 (.map [(owner,ok),(spender,.cell (.record .escrow [one,one]))]),
      good.set 7 (.map []), good.set 7 (.map [(owner,.map [])]),
      good.set 7 (accounts (.cell (.record .jubjubKey fields))),
      good.set 7 (accounts (.cell (.record .escrow (fields.take 10)))),
      good.set 7 (accounts (.cell (.record .escrow (fields ++ [one]))))] do
    if (resolve bad owner spender).isSome then throw <| IO.userError "invalid burnFrom read accepted"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.LedgerRecord
