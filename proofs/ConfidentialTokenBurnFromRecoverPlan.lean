import proofs.ConfidentialTokenBurnFromSourceEncoding

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.RecoverPlan

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open NativeEscrow (Entries start)
open SourceEncoding (Roots encodeState)

variable {state : LedgerState} {r : Roots} {xs : Ledger} {prior reads : List Cell}
  {last mid : Machine} {owner spender : List Nat} {w : Assignment}

private theorem split {xs ys : List Concrete} {m : Machine}
    (ran : (xs ++ ys).foldlM applyOp m = some last) :
    ∃ mid, xs.foldlM applyOp m = some mid ∧ ys.foldlM applyOp mid = some last := by
  rw [List.foldlM_append] at ran
  exact Option.bind_eq_some_iff.mp ran

/-- An encoded ledger holds only counter maps, or nothing, on the spend path. -/
theorem counter_shape (encoded : encodeState state = some r) (owner spender : List Nat) :
    ∃ (previous : Option Entries) (n : Option Nat), r.epochs.lookup owner = previous.map Node.map ∧
      (previous.getD []).lookup spender = n.map EpochInit.epochCell := by
  obtain ⟨input, _, mapped⟩ := (SourceEncoding.sound encoded).counters
  cases found : input.lookup (.bytes 32 owner) with
  | none =>
    have h := SourceEncoding.lookup mapped owner
    rw [found] at h
    exact ⟨none, none, (Option.some.inj h).symm, rfl⟩
  | some v =>
    obtain ⟨node, child, atOwner⟩ := SourceEncoding.present mapped found
    cases v <;> try contradiction
    rename_i children
    obtain ⟨entries, sub, rfl⟩ : ∃ es, SourceEncoding.entries SourceEncoding.epoch children =
        some es ∧ Node.map es = node := by
      simpa [SourceEncoding.encodeTree] using child
    cases leaf : children.lookup (.bytes 32 spender) with
    | none =>
      have h := SourceEncoding.lookup sub spender
      rw [leaf] at h
      exact ⟨some entries, none, atOwner, (Option.some.inj h).symm⟩
    | some c =>
      obtain ⟨_, value, stored⟩ := SourceEncoding.present sub leaf
      unfold SourceEncoding.epoch at value
      split at value <;> try contradiction
      split at value <;> try contradiction
      rename_i n _
      exact ⟨some entries, some n, atOwner, stored.trans value.symm⟩

/-- The checked read rejects every supply other than the stored one. -/
theorem supply_slot {stored before after : Scalar}
    (slot : xs[6]? = some (.cell (.scalar (NativeState.sized 16 stored))))
    (ran : ((NativeSupply.operations before after).map Concrete.scalar).foldlM applyOp
      (start xs reads) = some last) : stored = before := by
  have key : arrayKey (slotCell 6) = some 6 := by decide
  have get : getChild (.array xs) (slotCell 6) =
      some (.cell (.scalar (NativeState.sized 16 stored))) := by simp [getChild, key, slot]
  apply Classical.byContradiction
  intro bad
  have differ : NativeState.sized 16 stored ≠ NativeState.sized 16 before := fun eq =>
    bad (congrArg NativeState.Cell.value eq)
  change ([.scalar .dup, .scalar (.index 6 Bool.false),
    .scalar (.popeq (NativeState.sized 16 before)),
    .scalar (.push (NativeState.slotKey 6) Bool.false),
    .scalar (.push (NativeState.sized 16 after) Bool.true), .scalar (.insert 1)] :
    List Concrete).foldlM applyOp (start xs reads) = _ at ran
  simp [applyOp, expand, step, start, index, get, guard, differ,
    show (failure : Option Unit) = none from rfl] at ran

/-- The operations evaluated from a witness, before the ledger is consulted. -/
def operations (owner spender : List Nat) (w : Assignment) (outer inner : _root_.Bool) :=
  Arguments.ops owner spender w ++
    (Registration.ops owner spender (Registration.spenderValues w) (Registration.ownerValues w) ++
    (EscrowRead.ops owner spender (EscrowRead.oldFields w) ++
    (EpochOwner.prepare owner outer ++ (EpochInit.prepare owner spender inner ++
    (SpendEpoch.ops owner spender (w SpendEpoch.actual).val ++
    (NativeEscrow.escrowOps owner spender (NativeEscrow.resultFields w) ++
      (NativeSupply.operations (w NativeSupply.current) (w NativeSupply.result)).map
        Concrete.scalar))))))

/-- Everything the entering ledger must contain for the plan to finish. -/
structure Entered (r : Roots) (owner spender : List Nat) (w : Assignment)
    (outer inner : _root_.Bool) (allowances : Entries) (previous : Option Entries)
    (n : Option Nat) : Prop where
  spenderKey : r.keys.lookup spender =
    some (.cell (.record .jubjubKey (Registration.spenderValues w)))
  ownerKey : r.keys.lookup owner =
    some (.cell (.record .jubjubKey (Registration.ownerValues w)))
  account : r.accounts.lookup owner = some (.map allowances)
  allowance : allowances.lookup spender =
    some (.cell (.record .escrow (EscrowRead.oldFields w)))
  parent : r.epochs.lookup owner = previous.map Node.map
  child : (previous.getD []).lookup spender = n.map EpochInit.epochCell
  outer : previous.isSome = outer
  inner : n.isSome = inner
  fits : n.getD 0 + 1 < 2 ^ 64
  epoch : n.getD 0 + 1 = (w SpendEpoch.actual).val
  supply : scalar r.supply.val = w NativeSupply.current

/-- A finished plan leaves no choice about the entering ledger. Both guarded
branches must match the maps, and every checked read must equal its wire. -/
theorem entered {outer inner : _root_.Bool} (encoded : encodeState state = some r)
    (ran : (operations owner spender w outer inner).foldlM applyOp (start r.ledger prior) =
      some last) :
    ∃ allowances previous n, Entered r owner spender w outer inner allowances previous n := by
  unfold operations at ran
  obtain ⟨_, args, ran⟩ := split ran
  rw [Arguments.run] at args
  cases Option.some.inj args
  obtain ⟨_, reg, ran⟩ := split ran
  obtain ⟨_, spenderKey, ownerKey, rfl⟩ :=
    (Registration.run_iff (show r.ledger[0]? = some (.map r.keys) from rfl) ..).mp reg
  obtain ⟨_, got, ran⟩ := split ran
  have accounts : r.ledger[7]? = some (.map r.accounts) := rfl
  obtain ⟨⟨allowances, account, allowance⟩, rfl⟩ := (EscrowRead.run_iff accounts ..).mp got
  have epochs : r.ledger[8]? = some (.map r.epochs) := rfl
  obtain ⟨previous, n, parent, child⟩ := counter_shape encoded owner spender
  obtain ⟨_, first, ran⟩ := split ran
  have atOuter : previous.isSome = outer := by
    obtain ⟨_, probe, _⟩ := split first
    rw [EpochOwner.probe_run epochs, parent] at probe
    split at probe <;> try contradiction
    rename_i eq
    simpa using eq
  subst outer
  obtain ⟨ys, parents, ready, root1, owner1, frame1⟩ :=
    EpochOwner.prepared spender epochs parent _
  rw [ready] at first
  cases Option.some.inj first
  obtain ⟨_, second, ran⟩ := split ran
  have atInner : n.isSome = inner := by
    obtain ⟨_, probe, _⟩ := split second
    rw [EpochInit.probe_run root1 owner1, child] at probe
    split at probe <;> try contradiction
    rename_i eq
    simpa using eq
  subst inner
  obtain ⟨zs, parents2, entries, ready2, root2, owner2, value2, frame2⟩ :=
    EpochInit.prepared root1 owner1 child _
  rw [ready2] at second
  cases Option.some.inj second
  obtain ⟨_, bump, ran⟩ := split ran
  rw [SpendEpoch.run root2 owner2 value2] at bump
  split at bump <;> try contradiction
  rename_i counted
  cases Option.some.inj bump
  obtain ⟨_, written, ran⟩ := split ran
  have slots (i : Nat) (ne : i ≠ 8) : zs[i]? = r.ledger[i]? :=
    (frame2.slots i ne).trans (frame1.slots i ne)
  have root7 : (SpendEpoch.advance zs parents2 entries owner spender (n.getD 0 + 1))[7]? =
      some (.map r.accounts) := by
    rw [SpendEpoch.advance, List.getElem?_set_ne (by decide), slots 7 (by decide)]
    exact accounts
  rw [NativeEscrow.write_run root7 account] at written
  cases Option.some.inj written
  have supply := supply_slot (stored := scalar r.supply.val) (by
    rw [List.getElem?_set_ne (by decide), SpendEpoch.advance, List.getElem?_set_ne (by decide),
      slots 6 (by decide)]
    rfl) ran
  exact ⟨allowances, previous, n, spenderKey, ownerKey, account, allowance, parent, child, rfl, rfl,
    counted.1, counted.2, supply⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.RecoverPlan
