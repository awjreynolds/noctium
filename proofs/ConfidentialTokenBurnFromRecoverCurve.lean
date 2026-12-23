import proofs.ConfidentialTokenBurnFromRecoverRecord

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest preimage littleEndian)
open ConfidentialTokenMintCreditCompleteness (low high maskScalar)
open NativeOpening (wire)
open NativeDerivation (oh ol sh sl address)
open ConfidentialTokenBurnFrom.Relation (Holds)
open RecordInputs (point)
open Randomizers (Params)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {streams : InputStreams}
  {bytes : ArtifactBytes.Bytes}

/-- The arguments carried by a witness. Presence is supplied by the ledger run. -/
def args (w : Witness) (i : PrivateInputs.Inputs) (s : DebitWitness.Amount)
    (req : EpochWitness.Epoch) (p : CounterSetup.Presence) : Params :=
  ⟨i, s, digests w, req, req, p, address w oh ol, record w⟩

def hashes (w : Witness) : Randomizers.Hashes :=
  ⟨w.digest "%v221", w.digest "%v225", w.digest "%v229"⟩

variable {i : PrivateInputs.Inputs} {s : DebitWitness.Amount} {req : EpochWitness.Epoch}
  {p : CounterSetup.Presence}

theorem owner_valid (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (layout : NativeDerivation.Layout NativeProgram.expected) :
    ValidDigest (address w oh ol) ∧ w.native oh = scalar (high (address w oh ol)) ∧
      w.native ol = scalar (low (address w oh ol)) := by
  have rows := NativeRecord.selected sat layout.2.2.1
  simp only [NativeDerivation.binding, List.forall_mem_cons] at rows
  exact address_limbs rows.1 rows.2.1

private theorem random_bound {j : Nat} {tag : Scalar} {input : List Nat}
    (derived : NativeDerivation.Derived ctx w input j)
    (h : ∀ row ∈ NativeDerivation.deriveRows tag j, Holds ctx hash w row) :
    Randomizers.Bound w j (w.digest (wire j)) := by
  simp only [NativeDerivation.deriveRows, List.forall_mem_cons] at h
  obtain ⟨lo, hi⟩ := limbs (ctx := ctx) (hash := hash) h.2.1
  exact ⟨rfl, lo, hi, Fin.ext derived.2.2⟩

/-- The five source messages are the preimages of the witnessed digests. -/
theorem random_rows (layout : Randomizers.Layout)
    (nativeBytes : NativeBytes.Layout NativeProgram.expected)
    (derivation : NativeDerivation.Layout NativeProgram.expected)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (seed : i.randomness.toList.map UInt8.toNat = NativeBytes.seed.bytes w)
    (caller : (digests w).caller = address w sh sl) (epoch : EpochWitness.Bound req req w) :
    Randomizers.resolve ctx (args w i s req p) = .ok (hashes w) ∧
      Randomizers.Valid (hashes w) ∧ Randomizers.Bound w 221 (hashes w).spender ∧
      Randomizers.Bound w 225 (hashes w).owner ∧ Randomizers.Bound w 229 (hashes w).memo := by
  have rows := NativeRecord.selected sat layout.2
  rw [List.forall_mem_append, List.forall_mem_append] at rows
  obtain ⟨x, y, z⟩ := NativeDerivation.randomizers nativeBytes derivation sat
  have request : (w.native "%input_spendEpoch").val = req.val := by
    rw [show w.native "%input_spendEpoch" = _ from epoch.requestAt,
      scalar_no_wrap _ (Nat.lt_trans req.isLt (by decide))]
  have message (label : String) :
      Randomizers.message (args w i s req p) label = NativeDerivation.input w label := by
    simp only [Randomizers.message, NativeDerivation.input, args, seed, caller, request]
  refine ⟨?_, ⟨x.2.1, y.2.1, z.2.1⟩, random_bound x rows.1.1, random_bound y rows.1.2,
    random_bound z rows.2⟩
  simp only [Randomizers.resolve, message, x.1, y.1, z.1, bind, Except.bind, pure, Except.pure]
  rfl

def curve (w : Witness) : CurveWitness.Curve where
  oldShared := w.point "%v147"
  oldInverse := w.point "%v148"
  oldPlain := w.point "%v149"
  oldAmount := w.point "%v151"
  amount := w.point "%v157"
  spenderMask := w.point "%v233"
  spenderInverse := w.point "%v234"
  spenderFirst := w.point "%v235"
  spenderShared := w.point "%v236"
  spenderMasked := w.point "%v237"
  spenderNegative := w.point "%v238"
  spenderSecond := w.point "%v239"
  ownerMask := w.point "%v240"
  ownerInverse := w.point "%v241"
  ownerFirst := w.point "%v242"
  ownerShared := w.point "%v243"
  ownerMasked := w.point "%v244"
  ownerNegative := w.point "%v245"
  ownerSecond := w.point "%v246"
  ephemeral := w.point "%v247"
  shared := w.point "%v248"
  nextShared := w.point "%v257"
  nextInverse := w.point "%v258"
  nextPlain := w.point "%v259"
  nextAmount := w.point "%v261"

def memo (w : Witness) : CurveWitness.Memo := ⟨w.digest "%v251", w.digest "%v254"⟩

theorem point_scalars {x y : String} {q : Nat × Nat}
    (h : ((w.native x).val, (w.native y).val) = q) :
    w.native x = scalar q.1 ∧ w.native y = scalar q.2 := by
  subst q
  exact ⟨(canon _).symm, (canon _).symm⟩

private theorem opened {a b x y : String}
    (h : ∀ row ∈ [Relation.Step.pointTest a b x,
      .shared (.scalar (.testEq (.reference x) (.immediate one) y)),
      .shared (.scalar (.assert (.reference y)))], Holds ctx hash w row) :
    w.point a = w.point b ∧ w.native x = one ∧ w.native y = one := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨⟨_, _, flag⟩, test, pass, _⟩ := h
  obtain ⟨on, out⟩ := tested test pass
  change w.native x = one at on
  refine ⟨?_, on, out⟩
  apply Classical.byContradiction
  intro bad
  rw [on, decide_eq_false bad] at flag
  exact zero_ne_one flag.symm

structure Prior (ctx : EvalContext) (w : Witness) (i : PrivateInputs.Inputs)
    (s : DebitWitness.Amount) : Prop where
  debit : DebitWitness.Bound i s w
  caller : CallerWitness.Bound (digests w) w
  record : RecordInputs.Bound (record w) w
  spender : Randomizers.Bound w 221 (hashes w).spender
  owner : Randomizers.Bound w 225 (hashes w).owner
  memo : Randomizers.Bound w 229 (hashes w).memo

set_option maxHeartbeats 2000000 in
theorem curve_rows (layout : CurveCircuit.Layout)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (prior : Prior ctx w i s) :
    CurveWitness.Ready ctx (args w i s req p) (hashes w) (curve w) (memo w) ∧
      CurveWitness.Bound (args w i s req p) (curve w) (memo w) w := by
  have rows := NativeRecord.selected sat layout.2.1
  simp only [List.forall_mem_append] at rows
  obtain ⟨⟨⟨⟨ops, amounts⟩, compare⟩, coords⟩, messages⟩ := rows
  have rest : (w.native NativeEscrow.remainder).val =
      CurveWitness.remaining (args w i s req p) := by
    rw [prior.debit.balanceResult, scalar_no_wrap _
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.balance.isLt) (by decide))]
    rfl
  simp only [CurveCircuit.amounts, List.forall_mem_cons] at amounts
  obtain ⟨a0, a1, a2, _⟩ := amounts
  have k0 : w.exponent "%v150" = CurveWitness.exponent i.balance.val := by
    apply Fin.ext
    rw [← prior.debit.balanceAt]
    exact a0
  have k1 : w.exponent "%v156" = CurveWitness.exponent i.amount.val := by
    apply Fin.ext
    rw [← prior.debit.amountAt]
    exact a1
  have k2 : w.exponent "%v260" =
      CurveWitness.exponent (CurveWitness.remaining (args w i s req p)) := by
    apply Fin.ext
    rw [← rest]
    exact a2
  have pts := prior.record.pointsAt
  have x0 : w.exponent "%v224" = _ := prior.spender.scalarAt
  have x1 : w.exponent "%v228" = _ := prior.owner.scalarAt
  have x2 : w.exponent "%v232" = _ := prior.memo.scalarAt
  simp only [RecordInputs.points, List.forall_mem_cons] at pts
  simp only [CurveCircuit.operations, List.forall_mem_cons, Holds,
    ConfidentialTokenMintNativeMeaning.Holds, pts, k0, k1, k2, x0, x1, x2,
    prior.caller.exponent] at ops
  obtain ⟨⟨_,h0,v0⟩, ⟨_,h1,v1⟩, ⟨_,_,h2,v2⟩, ⟨h3,v3⟩, ⟨h4,v4⟩, ⟨h5,v5⟩, ⟨_,h6,v6⟩, ⟨_,_,h7,v7⟩,
    ⟨_,h8,v8⟩, ⟨_,_,h9,v9⟩, ⟨_,h10,v10⟩, ⟨_,_,h11,v11⟩, ⟨h12,v12⟩, ⟨_,h13,v13⟩,
    ⟨_,_,h14,v14⟩, ⟨_,h15,v15⟩, ⟨_,_,h16,v16⟩, ⟨_,h17,v17⟩, ⟨_,_,h18,v18⟩, ⟨h19,v19⟩,
    ⟨_,h20,v20⟩, ⟨_,h21,v21⟩, ⟨_,h22,v22⟩, ⟨_,_,h23,v23⟩, ⟨h24,v24⟩, _⟩ := ops
  have split : ∀ (h : CurveCircuit.comparisons = CurveCircuit.comparisons.take 3 ++
      CurveCircuit.comparisons.drop 3), CurveCircuit.comparisons = _ := fun h => h
  rw [split (by rfl), List.forall_mem_append] at compare
  obtain ⟨old, o1, o2⟩ := opened compare.1
  obtain ⟨next, n1, n2⟩ := opened compare.2
  simp only [CurveCircuit.coordinates, List.forall_mem_cons] at coords
  obtain ⟨⟨_, c0⟩, ⟨_, c1⟩, ⟨_, c2⟩, ⟨_, c3⟩, ⟨_, c4⟩, ⟨_, c5⟩, _⟩ := coords
  have pair := c0
  obtain ⟨x0, y0⟩ := point_scalars c0
  obtain ⟨x1, y1⟩ := point_scalars c1
  obtain ⟨x2, y2⟩ := point_scalars c2
  obtain ⟨x3, y3⟩ := point_scalars c3
  obtain ⟨x4, y4⟩ := point_scalars c4
  obtain ⟨x5, y5⟩ := point_scalars c5
  simp only [CurveCircuit.messages, NativeMemo.rows, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.forall_mem_cons] at messages
  obtain ⟨⟨b1, pre1, hash1, valid1⟩, l1, ⟨b2, pre2, hash2, valid2⟩, l2, sum, _⟩ := messages
  obtain ⟨lo1, hi1⟩ := limbs (ctx := ctx) (hash := hash) l1
  obtain ⟨lo2, hi2⟩ := limbs (ctx := ctx) (hash := hash) l2
  have shared : ConfidentialTokenMintNativeMemo.pointBytes (w.point "%v248") = b1 := by
    rw [← pair]
    simpa [ConfidentialTokenMintNativeMemo.pointBytes, preimage, Operand.read] using pre1
  have pre : preimage [.bytes32, .bytes32]
      [w.native "%v253", w.native "%v252", zero, NativeMemo.tag] =
        some (w.digest "%v251" ++ NativeMemo.domain) :=
    ConfidentialTokenMintNativeSeed.prepend_atom
      (ConfidentialTokenMintNativeMeaning.digest_roundtrip (ctx := ctx) (hash := hash) l1)
      (show preimage [.bytes32] [zero, NativeMemo.tag] = some NativeMemo.domain from rfl)
  have second := Option.some.inj (pre2.symm.trans pre)
  rw [← shared] at hash1
  rw [second] at hash2
  have masked : w.native "%v276" = scalar (CurveWitness.remaining (args w i s req p) +
      low (memo w).mask) := by
    have small := (ConfidentialTokenMintInputCompleteness.packed valid2).1
    change w.native "%v276" = scalar ((w.native NativeEscrow.remainder).val +
      (w.native "%v255").val) at sum
    rw [sum, rest, lo2, low, scalar_no_wrap _ (Nat.lt_trans small (by decide))]
    rfl
  refine ⟨⟨?_, ?_, ?_, valid1, valid2⟩, ⟨?_, ?_, k0, k1, k2, rfl, rfl⟩⟩
  · have last : ctx.jubjub.mulGenerator (CurveWitness.exponent
        (CurveWitness.remaining (args w i s req p))).val = .ok (w.point "%v261") := h24
    simp only [CurveWitness.compute, args, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, bind, Except.bind, pure, Except.pure]
    simp only [args] at last
    rw [last]
    rfl
  · simp only [CurveWitness.validate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      CurveWitness.valid_iff]
    refine ⟨?_, old, next⟩
    simp only [CurveWitness.points, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18,
      v19, v20, v21, v22, v23, v24, fun _ => trivial⟩
  · simp only [CurveWitness.memo, curve, hash1, hash2, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [CurveWitness.values, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨o1, o2, n1, n2, x0, y0, lo1, hi1, lo2, hi2, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5,
      masked, fun _ => trivial⟩
  · simp only [CurveWitness.points, List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover
