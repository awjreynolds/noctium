import proofs.ConfidentialTokenBurnFromSourceCalls

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourcePrepare

open Noctium Verification NativeRelation
open ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenMintBalanceConstruction (extend_append)
open ConfidentialTokenMintNativeMeaning (ValidPoint ValidDigest)
open ConfidentialTokenMintCreditCompleteness (maskScalar)
open CompleteWitness (prepare Result)
open CurveWitness (exponent Curve Memo)
open Randomizers (Params Hashes)
open RecordInputs (point)
open SourceReturns (pointAt)

variable {ctx : EvalContext} {env values : EvalEnv} {a : Params}

private def startSteps : List Step := [
  ⟨"$helper0", .bytes 32, .ref "fromAddress"⟩,
  ⟨"$helper1", .bytes 32, .ref "spenderId"⟩,
  ⟨"$helper2", .uint uint128Max, .ref "value"⟩,
  ⟨"$helper3", .jubjubPoint, .ref "ownerPk"⟩,
  ⟨"$helper4", .jubjubPoint, .ref "spenderC1"⟩,
  ⟨"$helper5", .jubjubPoint, .ref "spenderC2"⟩,
  ⟨"$helper6", .jubjubPoint, .ref "ownerC1"⟩,
  ⟨"$helper7", .jubjubPoint, .ref "ownerC2"⟩,
  ⟨"$helper8", .uint (2 ^ 64 - 1), .ref "spendEpoch"⟩,
  ⟨"$helper10", .bytes 32, .ref "$helper9"⟩,
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩,
  ⟨"$helper19", .uint (2 ^ 248 - 1), .ref "$helper18"⟩,
  ⟨"$helper20", .uint uint128Max, .cast (.uint uint128Max)
    (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))⟩,
  ⟨"$helper22", .bytes 32, .ref "$helper21"⟩,
  ⟨"$helper23", .uint uint128Max,
    .usub (n := uint128Max) (.ref "$helper20") (.ref "$helper2")⟩,
  ⟨"$helper24", .native, .cast .native (.ref "$helper2" : Expr (.uint uint128Max))⟩,
  ⟨"$helper25", .jubjubPoint, .jubjubMulGenerator (.jubjubScalarFromNative (.ref "$helper24"))⟩,
  ⟨"$helper26", .bytes 32, SourceSeed.epochExpr⟩]

private def finish : List Step := [
  ⟨"$helper39", .jubjubPoint, decryptExpr "$helper30" "$helper31"⟩,
  ⟨"$helper40", .jubjubPoint, encodingExpr "$helper23"⟩]

private def samePoints : Expr .bool :=
  .eq (.eq (.ref "$helper39" : Expr .jubjubPoint) (.ref "$helper40")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem start_shape : limitSteps.take 21 = startSteps := by
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem rest_shape : limitSteps = limitSteps.take 21 ++
    (SourceScalars.steps ++ (SourceCurve.steps ++ (SourceCurve.memo ++ finish))) ∧
    limitTail = samePoints := by
  constructor <;> with_unfolding_all rfl

private def openingSteps : List Step := [
  ⟨"$helper4", .jubjubPoint, .ref "spenderC1"⟩,
  ⟨"$helper5", .jubjubPoint, .ref "spenderC2"⟩,
  ⟨"$helper10", .bytes 32, .ref "$helper9"⟩,
  ⟨"$helper12", .bytes 32, .ref "$helper11"⟩,
  ⟨"$helper13", .bytes 32, .persistentHash32 (.ref "$helper10")⟩,
  ⟨"$helper14", .jubjubScalar, encryptionScalarExpr "$helper12"⟩,
  ⟨"$helper15", .jubjubPoint, .jubjubMulGenerator (.ref "$helper14")⟩,
  ⟨"$helper19", .uint (2 ^ 248 - 1), .ref "$helper18"⟩,
  ⟨"$helper20", .uint uint128Max, .cast (.uint uint128Max)
    (.ref "$helper19" : Expr (.uint (2 ^ 248 - 1)))⟩]

private def openingCheck : Expr .bool :=
  .eq (.eq (decryptExpr "$helper4" "$helper5") (encodingExpr "$helper20")) (.bool Bool.true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem opening_shape : burnFromEntry.circuit.constraints.drop 1 =
    wrapTrace openingSteps openingCheck :: burnFromEntry.circuit.constraints.drop 2 := by
  have source : burnFromEntry.circuit = burnFromEscrow := by
    unfold burnFromEntry
    with_unfolding_all rfl
  rw [source]
  unfold openingSteps openingCheck decryptExpr encodingExpr encryptionScalarExpr burnFromEscrow
  with_unfolding_all rfl

/-- The public and private inputs used by the circuit, without the oracle
results that the call must produce. -/
private structure Given (env : EvalEnv) (a : Params) : Prop where
  pk : pointAt env "ownerPk" (point a.record.ownerKey)
  s1 : pointAt env "spenderC1" (point a.record.s1)
  s2 : pointAt env "spenderC2" (point a.record.s2)
  o1 : pointAt env "ownerC1" (point a.record.o1)
  o2 : pointAt env "ownerC2" (point a.record.o2)
  value : env.lookup "value" = some (.uint uint128Max a.input.amount.val)
  opening : env.lookup "$helper11" =
    some (.bytes 32 (a.input.opening.toList.map UInt8.toNat))
  balance : env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) a.input.balance.val)

private theorem given (call : SourceArguments.check env a = Bool.true) : Given env a := by
  have args := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings, List.forall_mem_cons] at args
  obtain ⟨_, _, pk, s1, s2, o1, o2, _, value, _, opening, balance, _⟩ := args
  exact ⟨pk, s1, s2, o1, o2, value, opening, balance⟩

private theorem secret_scalar {e : EvalEnv} {name : String} {n : Nat}
    (ready : CallerWitness.Ready ctx a.input a.digests)
    (atInput : e.lookup name = some (.bytes 32 (a.input.opening.toList.map UInt8.toNat)))
    (run : (encryptionScalarExpr name).eval ctx e = .ok n) :
    n = (maskScalar a.digests.opening).val := by
  obtain ⟨_, hashed, _, same⟩ := SourceCalls.secret run atInput
  cases Except.ok.inj (hashed.symm.trans ready.openingHash)
  exact same

private structure Opened (ctx : EvalContext) (a : Params) (u ui v : Nat × Nat) :
    Prop where
  shared : ctx.jubjub.mul (point a.record.s1) (maskScalar a.digests.opening).val = .ok u
  inverse : ctx.jubjub.neg u = .ok ui
  plain : ctx.jubjub.add (point a.record.s2) ui = .ok v
  amount : ctx.jubjub.mulGenerator (exponent a.input.balance.val).val = .ok v
  valid : ValidPoint ctx u ∧ ValidPoint ctx ui ∧ ValidPoint ctx v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The second constraint opens the entering ciphertext to the supplied balance. -/
private theorem opened (modulus : ctx.modulus = Field.modulus)
    (ready : CallerWitness.Ready ctx a.input a.digests) (g : Given env a)
    (circuit : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ shared inverse plain, Opened ctx a shared inverse plain := by
  have checks := constraints_drop _ 1 (constraints_run circuit)
  rw [opening_shape] at checks
  have checked := (constraint_cons checks).1
  rw [eval_wrap] at checked
  obtain ⟨base, steps, checkEval⟩ := bind_ok checked
  unfold openingCheck at checkEval
  obtain ⟨plain, _, decrypted, encoded, rfl⟩ := point_eq_true (bool_eq_true checkEval)
  unfold openingSteps at steps
  obtain ⟨one, oneRead, steps⟩ := extendCons steps
  obtain ⟨two, twoRead, steps⟩ := extendCons steps
  obtain ⟨account, _, steps⟩ := extendCons steps
  obtain ⟨opening, openingRead, steps⟩ := extendCons steps
  obtain ⟨digest, _, steps⟩ := extendCons steps
  obtain ⟨scalar, derived, steps⟩ := extendCons steps
  obtain ⟨key, _, steps⟩ := extendCons steps
  obtain ⟨amount, amountRead, steps⟩ := extendCons steps
  obtain ⟨bounded, converted, steps⟩ := extendCons steps
  rw [extend] at steps
  cases steps
  obtain ⟨same, _⟩ := narrow (amount := amount) rfl converted
  subst bounded
  have oneEq := refPoint (q := point a.record.s1) oneRead g.s1
  have twoEq := refPoint (q := point a.record.s2) twoRead g.s2
  have amountEq : amount = a.input.balance.val :=
    (Value.uint.inj (Option.some.inj ((ref_wide_ok amountRead).symm.trans g.balance))).2
  have openingEq : opening = a.input.opening.toList.map UInt8.toNat :=
    (Value.bytes.inj (Option.some.inj ((bytes_read openingRead).1.symm.trans g.opening))).2
  subst one two amount opening
  have scalarEq := secret_scalar ready (by rfl) derived
  subst scalar
  obtain ⟨shared, inverse, mul, neg, add, vs, vi, vp⟩ :=
    SourceCalls.decrypt modulus (one := point a.record.s1) (two := point a.record.s2)
      decrypted (by rfl) (by rfl) (by rfl)
  obtain ⟨amount, _⟩ := SourceCalls.encode modulus (v := a.input.balance.val) encoded (by rfl)
  exact ⟨shared, inverse, plain, mul, neg, add, amount, vs, vi, vp⟩

private structure Start (ctx : EvalContext) (base : EvalEnv) (a : Params) (cost : Nat × Nat) :
    Prop where
  inputs : SourceScalars.Inputs base a
  pk : pointAt base "$helper3" (point a.record.ownerKey)
  s1 : pointAt base "$helper4" (point a.record.s1)
  s2 : pointAt base "$helper5" (point a.record.s2)
  o1 : pointAt base "$helper6" (point a.record.o1)
  o2 : pointAt base "$helper7" (point a.record.o2)
  secret : base.lookup "$helper14" = some (.jubjubScalar (maskScalar a.digests.opening).val)
  sk : pointAt base "$helper15" (point a.record.spenderKey)
  amount : pointAt base "$helper25" cost
  amountCall : ctx.jubjub.mulGenerator (exponent a.input.amount.val).val = .ok cost
  amountValid : ValidPoint ctx cost

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem started {base : EvalEnv} (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (call : SourceArguments.check env a = Bool.true)
    (run : extend ctx (limitSteps.take 21) env = .ok base) :
    ∃ cost, Start ctx base a cost := by
  have g := given call
  have inputs := SourceSeed.inputs call run
  rw [start_shape] at run
  unfold startSteps at run
  obtain ⟨owner, _, run⟩ := extendCons run
  obtain ⟨spender, _, run⟩ := extendCons run
  obtain ⟨value, valueRead, run⟩ := extendCons run
  obtain ⟨pk, pkRead, run⟩ := extendCons run
  obtain ⟨s1, s1Read, run⟩ := extendCons run
  obtain ⟨s2, s2Read, run⟩ := extendCons run
  obtain ⟨o1, o1Read, run⟩ := extendCons run
  obtain ⟨o2, o2Read, run⟩ := extendCons run
  obtain ⟨epoch, _, run⟩ := extendCons run
  obtain ⟨account, _, run⟩ := extendCons run
  obtain ⟨opening, openingRead, run⟩ := extendCons run
  obtain ⟨digest, _, run⟩ := extendCons run
  obtain ⟨scalar, derived, run⟩ := extendCons run
  obtain ⟨sk, skRun, run⟩ := extendCons run
  obtain ⟨wide, _, run⟩ := extendCons run
  obtain ⟨amount, _, run⟩ := extendCons run
  obtain ⟨seed, _, run⟩ := extendCons run
  obtain ⟨remaining, _, run⟩ := extendCons run
  obtain ⟨field, castRun, run⟩ := extendCons run
  obtain ⟨cost, costRun, run⟩ := extendCons run
  obtain ⟨epochBytes, _, run⟩ := extendCons run
  rw [extend] at run
  cases run
  have valueEq : value = a.input.amount.val :=
    (Value.uint.inj (Option.some.inj ((ref_ok valueRead).symm.trans g.value))).2
  have pkEq := refPoint (q := point a.record.ownerKey) pkRead g.pk
  have s1Eq := refPoint (q := point a.record.s1) s1Read g.s1
  have s2Eq := refPoint (q := point a.record.s2) s2Read g.s2
  have o1Eq := refPoint (q := point a.record.o1) o1Read g.o1
  have o2Eq := refPoint (q := point a.record.o2) o2Read g.o2
  have openingEq : opening = a.input.opening.toList.map UInt8.toNat :=
    (Value.bytes.inj (Option.some.inj ((bytes_read openingRead).1.symm.trans g.opening))).2
  subst value pk s1 s2 o1 o2 opening
  have scalarEq := secret_scalar ready.digests (by rfl) derived
  subst scalar
  obtain ⟨generated, _⟩ := SourceCalls.gen_checked modulus skRun (by rfl)
  cases Except.ok.inj (generated.symm.trans ready.record.key)
  have fieldEq := valueCast castRun (y := a.input.amount.val) (by rfl)
  subst field
  obtain ⟨called, valid⟩ := SourceCalls.encode_field modulus (v := a.input.amount.val)
    costRun (by rfl)
  exact ⟨cost, inputs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, called, valid⟩

private theorem validate_of {c : Curve}
    (valid : ∀ pair ∈ CurveWitness.points c, ValidPoint ctx pair.2)
    (old : c.oldPlain = c.oldAmount) (next : c.nextPlain = c.nextAmount) :
    CurveWitness.validate ctx c = Bool.true := by
  simpa only [CurveWitness.validate, Bool.and_eq_true, List.all_eq_true, CurveWitness.valid_iff,
    decide_eq_true_eq] using ⟨valid, old, next⟩

private theorem compute_of {h : Hashes} {c : Curve} (calls : CurveWitness.Calls ctx a h c) :
    CurveWitness.compute ctx a h = .ok c := by
  simp only [CurveWitness.compute, bind, Except.bind, pure, Except.pure, calls.oldShared,
    calls.oldInverse, calls.oldPlain, calls.oldAmount, calls.amount, calls.spenderMask,
    calls.spenderInverse, calls.spenderFirst, calls.spenderShared, calls.spenderMasked,
    calls.spenderNegative, calls.spenderSecond, calls.ownerMask, calls.ownerInverse,
    calls.ownerFirst, calls.ownerShared, calls.ownerMasked, calls.ownerNegative,
    calls.ownerSecond, calls.ephemeral, calls.shared, calls.nextShared, calls.nextInverse,
    calls.nextPlain, calls.nextAmount]

/-- Reassemble preparation from its hashes, curve calls and digest checks. -/
theorem prepare_of {h : Hashes} {c : Curve} {m : Memo}
    (hashes : Randomizers.resolve ctx a = .ok h) (valid : Randomizers.Valid h)
    (curve : CurveWitness.Ready ctx a h c m) : prepare ctx a = some ⟨h, c, m⟩ := by
  simp only [prepare, hashes, curve.computed, curve.hashed, Except.toOption, bind, Option.bind,
    CompleteWitness.digest_iff.mpr valid.spender, CompleteWitness.digest_iff.mpr valid.owner,
    CompleteWitness.digest_iff.mpr valid.memo, curve.validated,
    CompleteWitness.digest_iff.mpr curve.first, CompleteWitness.digest_iff.mpr curve.mask,
    Bool.and_self, ite_true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- A successful source circuit performs every hash and curve call that
witness preparation repeats, so preparation cannot fail on the same inputs. -/
theorem of_circuit (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a)
    (call : SourceArguments.check env a = Bool.true)
    (circuit : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ out, prepare ctx a = some out := by
  have g := given call
  obtain ⟨u, ui, plain, before⟩ := opened modulus ready.digests g circuit
  obtain ⟨amount, value, final, amountAt, valueAt, _, _, trace, leftAt, satisfied⟩ :=
    burnFrom_witness_limit ctx env values circuit
  have amountEq : amount = a.input.balance.val :=
    (Value.uint.inj (Option.some.inj (amountAt.symm.trans g.balance))).2
  have valueEq : value = a.input.amount.val :=
    (Value.uint.inj (Option.some.inj (valueAt.symm.trans g.value))).2
  subst amount value
  rw [rest_shape.1, extend_append] at trace
  obtain ⟨base, head, trace⟩ := bind_ok trace
  obtain ⟨cost, start⟩ := started modulus ready call head
  have leftBase : base.lookup "$helper23" =
      some (.uint uint128Max (CurveWitness.remaining a)) :=
    (unshadowed "$helper23" (by with_unfolding_all rfl) trace).symm.trans leftAt
  unfold SourceScalars.steps SourceCurve.steps SourceCurve.memo
    ConfidentialTokenEscrowMemo.memoSteps finish at trace
  simp only [List.cons_append, List.nil_append] at trace
  obtain ⟨sr, srRun, trace⟩ := extendCons trace
  obtain ⟨hs, hsHash, hsValid, srEq⟩ := SourceCalls.randomizer srRun start.inputs
  subst sr
  obtain ⟨or, orRun, trace⟩ := extendCons trace
  obtain ⟨ho, hoHash, hoValid, orEq⟩ := SourceCalls.randomizer (a := a) orRun
    ⟨start.inputs.seed, start.inputs.owner, start.inputs.spender, start.inputs.epoch⟩
  subst or
  obtain ⟨mr, mrRun, trace⟩ := extendCons trace
  obtain ⟨hm, hmHash, hmValid, mrEq⟩ := SourceCalls.randomizer (a := a) mrRun
    ⟨start.inputs.seed, start.inputs.owner, start.inputs.spender, start.inputs.epoch⟩
  subst mr
  obtain ⟨n1, n1Run, trace⟩ := extendCons trace
  obtain ⟨n2, n2Run, trace⟩ := extendCons trace
  obtain ⟨m1, m1Run, trace⟩ := extendCons trace
  obtain ⟨m2, m2Run, trace⟩ := extendCons trace
  obtain ⟨eph, ephRun, trace⟩ := extendCons trace
  obtain ⟨sh, shRun, trace⟩ := extendCons trace
  obtain ⟨d1, d1Run, trace⟩ := extendCons trace
  obtain ⟨pad, padRun, trace⟩ := extendCons trace
  obtain ⟨recovered, recoveredRun, trace⟩ := extendCons trace
  obtain ⟨expected, expectedRun, trace⟩ := extendCons trace
  rw [extend] at trace
  cases trace
  obtain ⟨sm, si, sm', si', sa, vsm, vsi, vn1⟩ :=
    SourceCalls.first modulus (q := point a.record.s1) (n := (maskScalar hs).val)
      n1Run start.s1 (by rfl)
  obtain ⟨ss, sd, sn, ss', sd', sn', sb, vss, vsd, vsn, vn2⟩ :=
    SourceCalls.second modulus (q := point a.record.s2) (c := cost)
      (k := point a.record.spenderKey) (n := (maskScalar hs).val)
      n2Run start.s2 start.amount start.sk (by rfl)
  obtain ⟨om, oi, om', oi', oa, vom, voi, vm1⟩ :=
    SourceCalls.first modulus (q := point a.record.o1) (n := (maskScalar ho).val)
      m1Run start.o1 (by rfl)
  obtain ⟨os, od, on, os', od', on', ob, vos, vod, von, vm2⟩ :=
    SourceCalls.second modulus (q := point a.record.o2) (c := cost)
      (k := point a.record.ownerKey) (n := (maskScalar ho).val)
      m2Run start.o2 start.amount start.pk (by rfl)
  obtain ⟨eph', veph⟩ := SourceCalls.gen_checked modulus (n := (maskScalar hm).val)
    ephRun (by rfl)
  obtain ⟨sh', vsh⟩ := SourceCalls.mul_checked modulus (q := point a.record.ownerKey)
    (n := (maskScalar hm).val) shRun start.pk (by rfl)
  obtain ⟨hash1, valid1⟩ := ConfidentialTokenEscrowMemo.shared_digest modulus vsh
    List.lookup_cons_self d1Run
  obtain ⟨d2, hash2, valid2, _⟩ := ConfidentialTokenEscrowMemo.mask_digest valid1
    List.lookup_cons_self padRun
  obtain ⟨ns, ni, ns', ni', np, vns, vni, vnp⟩ :=
    SourceCalls.decrypt modulus (one := n1) (two := n2)
      (secret := (maskScalar a.digests.opening).val) recoveredRun (by rfl) (by rfl) start.secret
  obtain ⟨na, vna⟩ := SourceCalls.encode modulus (v := CurveWitness.remaining a)
    expectedRun leftBase
  rw [rest_shape.2] at satisfied
  unfold samePoints at satisfied
  obtain ⟨x, y, hx, hy, same⟩ := point_eq_true (bool_eq_true satisfied)
  have xEq := refPoint (q := recovered) hx rfl
  have yEq := refPoint (q := expected) hy rfl
  subst x y expected
  let c : Curve := ⟨u, ui, plain, plain, cost, sm, si, n1, ss, sd, sn, n2, om, oi, m1, os, od, on,
    m2, eph, sh, ns, ni, recovered, recovered⟩
  have hashes : Randomizers.resolve ctx a = .ok ⟨hs, ho, hm⟩ := by
    simp only [Randomizers.resolve, hsHash, hoHash, hmHash, bind, Except.bind, pure, Except.pure]
  have calls : CurveWitness.Calls ctx a ⟨hs, ho, hm⟩ c :=
    ⟨before.shared, before.inverse, before.plain, before.amount, start.amountCall, sm', si', sa,
      ss', sd', sn', sb, om', oi', oa, os', od', on', ob, eph', sh', ns', ni', np, na⟩
  have memo : CurveWitness.memo ctx c = .ok ⟨d1, d2⟩ := by
    unfold CurveWitness.memo
    rw [hash1]
    change (do
      let v ← ctx.persistentHash32 (d1 ++ ConfidentialTokenEscrowMemo.domain)
      pure (CurveWitness.Memo.mk d1 v) : Except String CurveWitness.Memo) = .ok ⟨d1, d2⟩
    rw [hash2]
    rfl
  refine ⟨_, prepare_of hashes ⟨hsValid, hoValid, hmValid⟩
    ⟨compute_of calls, validate_of ?_ rfl rfl, memo, valid1, valid2⟩⟩
  simp only [c, CurveWitness.points, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨before.valid.1, before.valid.2.1, before.valid.2.2, before.valid.2.2, start.amountValid,
    vsm, vsi, vn1, vss, vsd, vsn, vn2, vom, voi, vm1, vos, vod, von, vm2, veph, vsh,
    vns, vni, vnp, vnp, fun _ => trivial⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourcePrepare
