import proofs.ConfidentialTokenBurnFromDebitWitness
import proofs.ConfidentialTokenMintCreditCompleteness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CallerWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest preimage)
open ConfidentialTokenMintSeedCompleteness (unpack)
open ConfidentialTokenMintCreditCompleteness (low high maskScalar)
open ConfidentialTokenMintNativeSeed (prepend_atom)
open PrivateInputs (Inputs)
open NativeDerivation (sh sl domain skTag identityRows secretRows)
open DebitWitness (Amount)

structure Digests where
  caller : List Nat
  opening : List Nat

structure Ready (ctx : EvalContext) (i : Inputs) (d : Digests) : Prop where
  identityHash : ctx.persistentHash32 (i.identity.toList.map UInt8.toNat) = .ok d.caller
  validCaller : ValidDigest d.caller
  openingHash : ctx.persistentHash32 (domain "ElGamal:secretToScalar" ++
    i.opening.toList.map UInt8.toNat) = .ok d.opening
  validOpening : ValidDigest d.opening

def values (d : Digests) : List (String × Scalar) :=
  [(sh, scalar (high d.caller)), (sl, scalar (low d.caller)),
   ("%v76", scalar (low d.caller)), ("%v77", scalar (high d.caller)),
   ("%v139", scalar (low d.opening)), ("%v140", scalar (high d.opening)),
   ("%v143", one), ("%v144", one), ("%v145", one), ("%v146", one)]

def install (d : Digests) (base : Witness) : Witness :=
  {base with
    native := fun n => ((values d).lookup n).getD (base.native n)
    exponent := fun n => if n = "%v141" then maskScalar d.opening else base.exponent n
    digest := fun n => if n = "%v75" then d.caller
      else if n = "%v138" then d.opening else base.digest n}

def build (i : Inputs) (s : Amount) (d : Digests) (base : Witness) :=
  DebitWitness.build i s (install d base)

variable {i : Inputs} {s : Amount} {base w : Witness} {ctx : EvalContext}
  {hash : Hash} {d : Digests}

structure Bound (d : Digests) (w : Witness) : Prop where
  wires : ∀ n v, (n,v) ∈ values d → w.native n = v
  caller : w.digest "%v75" = d.caller
  opening : w.digest "%v138" = d.opening
  exponent : w.exponent "%v141" = maskScalar d.opening

def names := [sh, sl, "%v76", "%v77", "%v139", "%v140", "%v143", "%v144", "%v145", "%v146"]

theorem built (i : Inputs) (s : Amount) (d : Digests) (base : Witness)
    (disjoint : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    Bound d (build i s d base) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro n v mem
  have inside : n ∈ names :=
    (show n ∈ (values d).map Prod.fst from List.mem_map.mpr ⟨(n,v),mem,rfl⟩)
  unfold build DebitWitness.build
  rw [PrivateInputs.frame (disjoint n inside)]
  simp only [values, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem constraints (a : PrivateTape.Assigned i w) (b : Bound d w)
    (ready : Ready ctx i d) (hash : Hash) :
    ∀ r ∈ identityRows ++ secretRows, Relation.Holds ctx hash w r := by
  have wires : ∀ p ∈ values d, w.native p.1 = p.2 := fun p h => b.wires _ _ h
  simp only [values, List.forall_mem_cons, List.not_mem_nil, false_implies] at wires
  obtain ⟨hi, lo, lo1, hi1, lo2, hi2, x, y, xy, ok, _⟩ := wires
  have idBytes := PrivateTape.packed a.identity ctx hash
  have secretBytes := PrivateTape.packed a.opening ctx hash
  have tag : preimage [.bytes32] [zero, skTag] = some (domain "ElGamal:secretToScalar") := by rfl
  simp only [identityRows, secretRows, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨⟨_, idBytes, ready.identityHash.trans (congrArg Except.ok b.caller.symm),
      b.caller.symm ▸ ready.validCaller⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨_, prepend_atom tag secretBytes, ready.openingHash.trans (congrArg Except.ok b.opening.symm),
      b.opening.symm ▸ ready.validOpening⟩, ?_, ?_, fun _ => trivial⟩
  · simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, b.caller, lo1, hi1]
    exact ⟨ready.validCaller, unpack ready.validCaller⟩
  · change w.native "%v143" = bit (decide (w.native sh = w.native "%v77"))
    rw [x, hi, hi1]
    simp [bit]
  · change w.native "%v144" = bit (decide (w.native sl = w.native "%v76"))
    rw [y, lo, lo1]
    simp [bit]
  · simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds,
      Operand.read, x, y, xy]
    simp
  · change w.native "%v146" = bit (decide (w.native "%v145" = one))
    rw [ok, xy]
    rfl
  · change w.native "%v146" ≠ zero
    rw [ok]
    exact Ne.symm zero_ne_one
  · simp only [Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, b.opening, lo2, hi2]
    exact ⟨ready.validOpening, unpack ready.validOpening⟩
  · change (w.exponent "%v141").val = (w.native "%v139").val % Jubjub.scalarOrder
    have bound := (ConfidentialTokenMintInputCompleteness.packed ready.validOpening).1
    rw [b.exponent, lo2, low, scalar_no_wrap _ (Nat.lt_trans bound (by decide))]
    rfl

def indices := [296,297] ++ List.range' 362 5 ++ List.range' 358 3
def covered := DebitWitness.covered ++ indices

abbrev Layout :=
  (∀ n ∈ names, n ∉ PrivateInputs.nativeNames) ∧
    FullCircuit.pick NativeProgram.expected indices = identityRows ++ secretRows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  DebitWitness.check bytes && decide Layout

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    DebitWitness.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(DebitWitness.check_sound part).1, part, of_decide_eq_true matchesRows⟩

/-- The caller digest and opening digest are outputs of separate oracle
calls on the specified private inputs. No full satisfying assignment is needed. -/
theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (ready : Ready ctx i d) (s : Amount) (base : Witness) (hash : Hash) :
    let w := build i s d base
    let streams := PrivateTape.streams i (DebitWitness.arithmetic i s (install d base))
    Streams.Bound streams w.native ∧ Bound d w ∧
    ((∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨_, previous, disjoint, matched⟩ := check_sound checked
  obtain ⟨inputs, iffDebit⟩ := DebitWitness.construct_iff previous i s (install d base) ctx hash
  have b := built i s d base disjoint
  have a : PrivateTape.Assigned i (build i s d base) :=
    PrivateTape.assigned (PrivateInputs.installed i (DebitWitness.arithmetic i s (install d base)))
  refine ⟨inputs, b, ?_⟩
  have split : FullCircuit.pick NativeProgram.expected covered =
      FullCircuit.pick NativeProgram.expected DebitWitness.covered ++ (identityRows ++ secretRows) := by
    rw [← matched, covered, FullCircuit.pick, List.filterMap_append]
    rfl
  rw [split]
  constructor
  · intro h
    exact iffDebit.mp fun r mem => h r (List.mem_append_left _ mem)
  · intro fits r mem
    exact (List.mem_append.mp mem).elim (iffDebit.mpr fits r) (constraints a b ready hash r)

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong burnFrom caller slice"
  unless covered.eraseDups.length == 400 do throw <| IO.userError "unexpected caller coverage"

def resolve (ctx : EvalContext) (i : Inputs) : Except String Digests := do
  let caller ← ctx.persistentHash32 (i.identity.toList.map UInt8.toNat)
  let opening ← ctx.persistentHash32 (domain "ElGamal:secretToScalar" ++ i.opening.toList.map UInt8.toNat)
  unless caller.length == 32 && caller.all (· < 256) &&
      opening.length == 32 && opening.all (· < 256) do throw "invalid burnFrom digest"
  return ⟨caller, opening⟩

theorem resolve_iff : resolve ctx i = .ok d ↔ Ready ctx i d := by
  obtain ⟨c,o⟩ := d
  cases a : ctx.persistentHash32 (i.identity.toList.map UInt8.toNat) with
  | error e =>
    constructor
    · simp [resolve, a, bind, Except.bind]
    · intro h; have := h.identityHash; rw [a] at this; contradiction
  | ok x =>
    cases b : ctx.persistentHash32 (domain "ElGamal:secretToScalar" ++ i.opening.toList.map UInt8.toNat) with
    | error e =>
      constructor
      · simp [resolve, a, b, bind, Except.bind]
      · intro h; have := h.openingHash; rw [b] at this; contradiction
    | ok y =>
      constructor
      · simp [resolve, a, b, bind, Except.bind, pure, Except.pure]
        split
        · rename_i valid
          intro h
          obtain ⟨rfl, rfl⟩ := Digests.mk.inj (Except.ok.inj h)
          exact ⟨a, valid.1.1, b, valid.1.2, valid.2⟩
        · intro h; contradiction
      · rintro ⟨h, hc, g, ho⟩
        rw [a] at h
        rw [b] at g
        simp only [Except.ok.injEq] at h g
        subst x y
        simp [resolve, a, b, bind, Except.bind, pure, Except.pure, ValidDigest] at *
        exact ⟨hc.1, hc.2, ho⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CallerWitness
