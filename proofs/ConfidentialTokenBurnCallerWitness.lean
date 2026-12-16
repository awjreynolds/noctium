import proofs.ConfidentialTokenBurnDebitWitness
import proofs.ConfidentialTokenBurnCaller
import proofs.ConfidentialTokenMintCreditCompleteness
import proofs.ConfidentialTokenMintSeedCompleteness

namespace OpenZeppelinPort.ConfidentialTokenBurn.CallerWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (high low)
open ConfidentialTokenMintSeedCompleteness (unpack)
open OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape (Inputs)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.FullCircuit (pick)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step Holds)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeEscrow (KeyAgreement)
open OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape (Assigned)
open OpenZeppelinPort.ConfidentialTokenBurn.NativeProgram (expected)
open OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness (Amount)
open OpenZeppelinPort.ConfidentialTokenBurn.NativeCaller (identityRows limbRows)

structure Ready (ctx : EvalContext) (i : Inputs) (address : List Nat) : Prop where
  identityHash : ctx.persistentHash32 (i.identity.toList.map UInt8.toNat) = .ok address
  validAddress : ValidDigest address

def names : List String :=
  ["%input__noctium_bytes32_accountId_high", "%input__noctium_bytes32_accountId_low31",
   "%v70", "%v71", "%v217", "%v218", "%v219", "%v220"]

def values (address : List Nat) : List (String × Scalar) :=
  [("%input__noctium_bytes32_accountId_high", scalar (high address)),
   ("%input__noctium_bytes32_accountId_low31", scalar (low address)),
   ("%v70", scalar (low address)), ("%v71", scalar (high address)),
   ("%v217", one), ("%v218", one), ("%v219", one), ("%v220", one)]

def install (address : List Nat) (base : Witness) : Witness :=
  {base with
    native := fun n => ((values address).lookup n).getD (base.native n)
    digest := fun n => if n = "%v69" then address else base.digest n}

def build (i : Inputs) (s : Amount) (address : List Nat) (base : Witness) :=
  OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.build i s (install address base)

variable {i : Inputs} {s : Amount} {address : List Nat} {base w : Witness}
  {ctx : EvalContext} {hash : Hash}

structure Bound (address : List Nat) (w : Witness) : Prop where
  wires : ∀ n v, (n, v) ∈ values address → w.native n = v
  digest : w.digest "%v69" = address

theorem built (i : Inputs) (s : Amount) (address : List Nat) (base : Witness)
    (disjoint : ∀ n ∈ names, n ∉ OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.nativeNames) :
    Bound address (build i s address base) := by
  refine ⟨?_, rfl⟩
  intro n v mem
  have inside : n ∈ names :=
    (show n ∈ (values address).map Prod.fst from
      List.mem_map.mpr ⟨(n, v), mem, rfl⟩)
  unfold build OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.build
  rw [OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.frame (disjoint n inside)]
  simp only [values, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.arithmetic,
      OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.current,
      OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.result,
      OpenZeppelinPort.ConfidentialTokenBurn.NativeOpening.negative,
      OpenZeppelinPort.ConfidentialTokenBurn.NativeOpening.remainder,
      install, values] <;> rfl

theorem constraints (a : Assigned i w) (b : Bound address w)
    (ready : Ready ctx i address) (hash : Hash) :
    ∀ r ∈ identityRows ++ limbRows, Holds ctx hash w r := by
  have wires : ∀ p ∈ values address, w.native p.1 = p.2 := fun p h => b.wires _ _ h
  simp only [values, List.forall_mem_cons, List.not_mem_nil, false_implies] at wires
  obtain ⟨accountHigh, accountLow, lowWire, highWire, highEq, lowEq,
    selected, finalEq, _⟩ := wires
  have limbs := unpack ready.validAddress
  simp only [identityRows, limbRows, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => trivial⟩
  · refine ⟨_, OpenZeppelinPort.ConfidentialTokenBurnFrom.PrivateTape.packed a.identity ctx hash,
      ready.identityHash.trans (congrArg Except.ok b.digest.symm),
      b.digest.symm ▸ ready.validAddress⟩
  · change ValidDigest (w.digest "%v69") ∧
      (w.native "%v70").val < 2 ^ 248 ∧ (w.native "%v71").val < 256 ∧
      w.digest "%v69" =
        ConfidentialTokenMintNativeMeaning.littleEndian (w.native "%v70").val 31 ++
          [(w.native "%v71").val]
    rw [b.digest, lowWire, highWire]
    exact ⟨ready.validAddress, limbs.1, limbs.2.1, limbs.2.2⟩
  · change w.native "%v217" = bit (decide
      (w.native "%input__noctium_bytes32_accountId_high" = w.native "%v71"))
    rw [highEq, accountHigh, highWire]
    simp [bit]
  · change w.native "%v218" = bit (decide
      (w.native "%input__noctium_bytes32_accountId_low31" = w.native "%v70"))
    rw [lowEq, accountLow, lowWire]
    simp [bit]
  · change (w.native "%v217" = zero ∨ w.native "%v217" = one) ∧
      w.native "%v219" =
        if w.native "%v217" = one then w.native "%v218" else zero
    rw [highEq, selected, lowEq]
    simp
  · change w.native "%v220" = bit (decide (w.native "%v219" = one))
    rw [finalEq, selected]
    simp [bit]
  · change w.native "%v220" ≠ zero
    rw [finalEq]
    exact Ne.symm zero_ne_one

def indices := [276, 277] ++ List.range' 422 5
def rows : List Step := identityRows ++ limbRows
def covered := OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.indices ++
  OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.indices ++ indices

abbrev Layout : Prop :=
  (∀ n ∈ names, n ∉ OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.nativeNames) ∧
    pick expected indices = rows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.check bytes && decide Layout

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (ready : Ready ctx i address) (s : Amount) (base : Witness) (hash : Hash) :
    let w := build i s address base
    Circuit.decodeBytes bytes = .ok expected ∧
    OpenZeppelinPort.ConfidentialTokenBurn.Circuit.privateNames.map w.native =
      OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.tape i ∧
    Bound address w ∧
    ((∀ row ∈ pick expected covered, Holds ctx hash w row) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨debitChecked, callerChecked⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨decoded, order, debitFits⟩ :=
    OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.construct_iff
      debitChecked i s (install address base) ctx hash
  have layout : Layout := of_decide_eq_true callerChecked
  have b := built i s address base layout.1
  have assigned : Assigned i (build i s address base) :=
    OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.assigned
      (OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.installed i
        (OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.arithmetic i s
          (install address base)))
  have callerRowsHold : ∀ row ∈ rows, Holds ctx hash (build i s address base) row :=
    constraints assigned b ready hash
  have pickAppend (left right : List Nat) :
      pick expected (left ++ right) = pick expected left ++ pick expected right := by
    simp [pick]
  have split : pick expected covered =
      pick expected (OpenZeppelinPort.ConfidentialTokenBurn.PrivateTape.indices ++
        OpenZeppelinPort.ConfidentialTokenBurn.DebitWitness.indices) ++ rows := by
    rw [covered, pickAppend, layout.2]
  refine ⟨decoded, order, b, ?_⟩
  rw [split, List.forall_mem_append]
  exact (and_iff_left callerRowsHold).trans debitFits

end OpenZeppelinPort.ConfidentialTokenBurn.CallerWitness
