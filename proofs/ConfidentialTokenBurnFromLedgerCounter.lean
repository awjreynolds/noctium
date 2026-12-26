import proofs.ConfidentialTokenBurnFromCounterSetup

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.LedgerCounter

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open NativeEscrow (Entries)
open EpochWitness (Epoch)

structure Snapshot where
  owners : Entries
  previous : Option Entries
  prior : Option Nat
  next : Epoch

def readParent : Option Node → Option (Option Entries)
  | none => some none
  | some (.map entries) => some (some entries)
  | _ => none

def readCounter : Option Node → Option (Option Nat)
  | none => some none
  | some (.cell (.u64 n)) => some (some n)
  | _ => none

/-- Read the actual slot, distinguish absence from a wrong node kind, and
reject the successor before narrowing to the circuit's 64-bit epoch. -/
def resolve (xs : Ledger) (owner spender : List Nat) : Option Snapshot := do
  let some (Node.map owners) := xs[8]? | none
  let previous ← readParent (owners.lookup owner)
  let prior ← readCounter ((previous.getD []).lookup spender)
  let n := prior.getD 0 + 1
  if h : n < 2^64 then
    return ⟨owners, previous, prior, ⟨n,h⟩⟩
  else none

structure Matches (xs : Ledger) (owner spender : List Nat) (snapshot : Snapshot) : Prop where
  root : xs[8]? = some (.map snapshot.owners)
  outer : snapshot.owners.lookup owner = snapshot.previous.map Node.map
  stored : (snapshot.previous.getD []).lookup spender = snapshot.prior.map EpochInit.epochCell
  next : snapshot.next.val = snapshot.prior.getD 0 + 1

private theorem parent_iff {node : Option Node} {value : Option Entries} :
    readParent node = some value ↔ node = value.map Node.map := by
  cases value <;> cases node with
  | none => simp [readParent]
  | some n => cases n <;> simp [readParent, eq_comm]

private theorem counter_iff {node : Option Node} {value : Option Nat} :
    readCounter node = some value ↔ node = value.map EpochInit.epochCell := by
  cases value <;> cases node with
  | none => simp [readCounter]
  | some n =>
    cases n <;> try simp [readCounter, EpochInit.epochCell]
    all_goals rename_i c; cases c <;> simp [eq_comm]

variable {xs : Ledger} {owner spender : List Nat} {snapshot : Snapshot}

theorem resolve_iff : resolve xs owner spender = some snapshot ↔ Matches xs owner spender snapshot := by
  constructor
  · unfold resolve
    split
    next owners h =>
      simp only [bind, Option.bind]
      split
      · intro h; contradiction
      · rename_i previous outer
        dsimp only
        split
        · intro h; contradiction
        · rename_i prior stored
          dsimp only
          split
          · intro eq
            cases Option.some.inj eq
            exact ⟨h, parent_iff.mp outer, counter_iff.mp stored, rfl⟩
          · intro h; contradiction
    next => intro h; contradiction
  · rintro ⟨root, outer, stored, next⟩
    unfold resolve
    rw [root]
    simp only [bind, Option.bind, parent_iff.mpr outer, counter_iff.mpr stored]
    have small := snapshot.next.isLt
    rw [next] at small
    rw [dite_eq_left small]
    exact congrArg some (by cases snapshot; simp_all [Fin.ext_iff])

open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open PrivateInputs (Inputs)
open CallerWitness (Digests)

/-- The observed counter, owner flag and spender flag all come from slot
eight. The requested counter remains an independent call input. -/
theorem checked {bytes : ArtifactBytes.Bytes} (checked : CounterSetup.check bytes = Bool.true)
    {i : Inputs} {ctx : EvalContext} {d : Digests} (ready : CallerWitness.Ready ctx i d)
    (valid : ValidDigest owner) (resolved : resolve xs owner d.caller = some snapshot)
    (s : DebitWitness.Amount) (req : Epoch) (base : Witness) (hash : Hash) :
    let p := CounterSetup.presence snapshot.previous d.caller
    let w := CounterSetup.build i s d req snapshot.next p owner base
    w.native EpochOwner.flag = bit snapshot.previous.isSome ∧
    w.native EpochInit.flag = bit snapshot.prior.isSome ∧
    ((∀ row ∈ FullCircuit.pick NativeProgram.expected CounterSetup.covered,
      Relation.Holds ctx hash w row) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val ∧ req.val = snapshot.prior.getD 0 + 1) := by
  have facts := resolve_iff.mp resolved
  let p := CounterSetup.presence snapshot.previous d.caller
  have b := CounterSetup.built i s d req snapshot.next p owner base
    (CounterSetup.check_sound checked).2.2.1
  obtain ⟨outer, inner⟩ := CounterSetup.flags facts.stored b
  refine ⟨outer, inner, ?_⟩
  have iffRows := CounterSetup.construct_iff checked ready s req snapshot.next p valid base hash
  dsimp only at iffRows
  rw [Fin.ext_iff, facts.next, eq_comm (a := snapshot.prior.getD 0 + 1)] at iffRows
  exact iffRows

#eval show IO Unit from do
  let owner := List.range 32
  let spender := owner.reverse
  let ledger := fun entries => List.replicate 8 Node.null ++ [Node.map entries]
  let stored := fun item => ledger [(owner, Node.map [(spender, item)])]
  let n := 2^64
  let cases : List (Ledger × Option Nat) :=
    [(ledger [], some 1), (ledger [(owner, .map [])], some 1),
     (ledger [(owner, .map [(owner, EpochInit.epochCell 8)])], some 1),
     (stored (EpochInit.epochCell 0), some 1), (stored (EpochInit.epochCell 7), some 8),
     (stored (EpochInit.epochCell (n-2)), some (n-1)),
     (stored (EpochInit.epochCell (n-1)), none), (stored (EpochInit.epochCell n), none),
     ([], none), (List.replicate 9 .null, none), (ledger [(owner, .null)], none),
     (stored (.cell (.u8 2)), none)]
  for (xs, expected) in cases do
    unless (resolve xs owner spender).map (fun s => s.next.val) == expected do
      throw <| IO.userError "wrong burnFrom counter resolution"

def readSupply (xs : Ledger) : Option DebitWitness.Amount := do
  let some (Node.cell (.scalar ⟨.bytes 16, v⟩)) := xs[6]? | none
  if h : v.val < 2^128 then return ⟨v.val,h⟩ else none

theorem supply_iff {s : DebitWitness.Amount} :
    readSupply xs = some s ↔
      xs[6]? = some (.cell (.scalar (NativeState.sized 16 (scalar s.val)))) := by
  constructor
  · unfold readSupply
    split
    next v h =>
      split
      · intro eq
        cases Option.some.inj eq
        have canon : scalar v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
        simpa only [NativeState.sized, canon] using h
      · intro h; contradiction
    next => intro h; contradiction
  · intro slot
    have small : s.val < Field.modulus := Nat.lt_trans s.isLt (by decide)
    have fits : (scalar s.val).val < 2^128 := by rw [scalar_no_wrap _ small]; exact s.isLt
    unfold readSupply NativeState.sized at *
    rw [slot]
    change (if h : (scalar s.val).val < 2^128 then
      (some ⟨(scalar s.val).val, h⟩ : Option DebitWitness.Amount) else none) = some s
    rw [dite_eq_left fits]
    exact congrArg some (Fin.ext (scalar_no_wrap _ small))

theorem ledger_inputs {i : Inputs} {d : Digests} {s : DebitWitness.Amount}
    (resolved : resolve xs owner d.caller = some snapshot) (supply : readSupply xs = some s)
    (req : Epoch) (base : Witness) :
    let p := CounterSetup.presence snapshot.previous d.caller
    let w := CounterSetup.build i s d req snapshot.next p owner base
    xs[6]? = some (.cell (.scalar (NativeState.sized 16 (w.native NativeSupply.current)))) ∧
    xs[8]? = some (.map snapshot.owners) ∧
    snapshot.owners.lookup owner = snapshot.previous.map Node.map ∧
    (snapshot.previous.getD []).lookup d.caller = snapshot.prior.map EpochInit.epochCell := by
  have facts := resolve_iff.mp resolved
  let p := CounterSetup.presence snapshot.previous d.caller
  have b := DebitWitness.built i s (CallerWitness.install d
    (EpochWitness.install req snapshot.next (CounterSetup.install p owner d base)))
  have val : (CounterSetup.build i s d req snapshot.next p owner base).native NativeSupply.current =
      scalar s.val := Fin.ext (b.supplyAt.trans (scalar_no_wrap _ (Nat.lt_trans s.isLt (by decide))).symm)
  refine ⟨?_, facts.root, facts.outer, facts.stored⟩
  rw [val]
  exact supply_iff.mp supply

#eval show IO Unit from do
  let ledger := fun item => List.replicate 6 Node.null ++ [item]
  let stored := fun n => ledger (.cell (.scalar (NativeState.sized 16 (scalar n))))
  for (xs, expected) in [(stored 0, some 0), (stored (2^128-1), some (2^128-1)),
      (stored (2^128), none), (ledger (.cell (.scalar (NativeState.boolean Bool.true))), none),
      (ledger (.cell (.u64 1)), none), ([], none)] do
    unless (readSupply xs).map Fin.val == expected do throw <| IO.userError "wrong burnFrom supply read"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.LedgerCounter
