import proofs.ConfidentialTokenBurnFromCompleteWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceArguments

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine (Ledger)
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintCreditCompleteness (low high)
open RecordInputs (Pair)
open Randomizers (Params)
open CompleteWitness (params readState prepare)
open NativeEscrow (KeyAgreement)

def pointValue (p : Pair) : Value := .jubjubPoint p.1.val p.2.val

def octets (bs : PrivateInputs.Octets) : Value := .bytes 32 (bs.toList.map UInt8.toNat)

/-- The call environment uses the elaborated witness names. The balance
arrives as UInt248 before the source circuit narrows it to UInt128. -/
def bindings (a : Params) : EvalEnv :=
  [("fromAddress", .bytes 32 a.owner), ("spenderId", .bytes 32 a.digests.caller),
   ("ownerPk", pointValue a.record.ownerKey), ("spenderC1", pointValue a.record.s1),
   ("spenderC2", pointValue a.record.s2), ("ownerC1", pointValue a.record.o1),
   ("ownerC2", pointValue a.record.o2), ("spendEpoch", .uint (2^64-1) a.req.val),
   ("value", .uint uint128Max a.input.amount.val),
   ("$helper9", octets a.input.identity), ("$helper11", octets a.input.opening),
   ("$helper18", .uint (2^248-1) a.input.balance.val), ("$helper21", octets a.input.randomness)]

def check (env : EvalEnv) (a : Params) : _root_.Bool :=
  (bindings a).all fun item => decide (env.lookup item.1 = some item.2)

variable {ctx : EvalContext} {env : EvalEnv} {a : Params} {w : Witness}

theorem check_iff : check env a = Bool.true ↔
    ∀ item ∈ bindings a, env.lookup item.1 = some item.2 := by
  simp only [check, List.all_eq_true, decide_eq_true_eq]

theorem self_check (a : Params) : check (bindings a) a = Bool.true := by
  rw [check_iff]
  simp only [bindings, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => trivial⟩

private theorem ref_point {n : String} {p : Pair} (modulus : ctx.modulus = Field.modulus)
    (lookup : env.lookup n = some (pointValue p)) (good : RecordInputs.Good ctx p) :
    evaluate ctx env (.ref n) = some (pointValue p) := by
  have success : ctx.jubjub.pointValid (p.1.val, p.2.val) = .ok () := good.2.2.2
  simp [evaluate, lookup, pointValue, validated, valid, modulus, p.1.isLt, p.2.isLt, success]
  rfl

private theorem ref_address {n : String} {bs : List Nat}
    (lookup : env.lookup n = some (.bytes 32 bs)) (good : ValidDigest bs) :
    evaluate ctx env (.ref n) = some (.bytes 32 bs) := by
  have allBytes : bs.all (· < 256) = Bool.true := List.all_eq_true.mpr fun b mem =>
    decide_eq_true (good.2 b mem)
  simp [evaluate, lookup, validated, valid, good.1, allBytes]

private theorem cast_epoch {req : EpochWitness.Epoch} (modulus : ctx.modulus = Field.modulus)
    (lookup : env.lookup "spendEpoch" = some (.uint (2^64-1) req.val)) :
    evaluate ctx env (.cast .native (.ref "spendEpoch")) = some (.native req.val) := by
  have cap : 2^64-1 ≤ ScalarPolicy.maxUint := by decide
  have fits : req.val ≤ 2^64-1 := Nat.le_sub_one_of_lt req.isLt
  have small : req.val < Field.modulus := Nat.lt_trans req.isLt (by decide)
  simp [evaluate, lookup, validated, valid, ImpactScalarPrimitives.cast,
    ImpactScalarPrimitives.canonical, ImpactScalarPrimitives.scalarNumber?,
    ImpactScalarPrimitives.nativeLiteral, modulus, cap, fits, small]
  rfl

theorem addresses (ready : Randomizers.Ready ctx a) (b : Randomizers.Assigned a w) :
    KeyAgreement w.native "fromAddress" a.owner ∧ KeyAgreement w.native "spenderId" a.digests.caller := by
  refine ⟨?_, (CallerBinding.agreement_iff b.caller ready.digests.validCaller
    ready.digests.validCaller).mpr rfl⟩
  rw [KeyAgreement, CallerBinding.high_eq ready.valid]
  exact ⟨b.setup _ (List.mem_cons_self ..), b.setup _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

private theorem coords {n : String} {p : Pair}
    (point : evaluate ctx env (.ref n) = some (pointValue p)) :
    evaluate ctx env (.coordinate 0 (.ref n)) = some (.native p.1.val) ∧
    evaluate ctx env (.coordinate 1 (.ref n)) = some (.native p.2.val) := by
  constructor <;> conv => lhs; unfold evaluate; rw [point]
  all_goals rfl

set_option maxHeartbeats 1000000 in
/-- Agreement needs the argument wires only, not the guarded setup wires. -/
theorem agreement_of {seen : EpochWitness.Epoch} (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (debit : DebitWitness.Bound a.input a.supply w)
    (record : RecordInputs.Bound a.record w) (requested : EpochWitness.Bound a.req seen w)
    (checked : check env a = Bool.true) :
    evaluate ctx env (.ref "fromAddress") = some (.bytes 32 a.owner) ∧
    evaluate ctx env (.ref "spenderId") = some (.bytes 32 a.digests.caller) ∧
    Arguments.Agrees ctx env w.native ∧
    env.lookup "value" = some (.uint uint128Max (w.native NativeSupply.debit).val) ∧
    env.lookup "$helper18" = some (.uint (2^248-1) (w.native NativeEscrow.balance).val) := by
  have given := check_iff.mp checked
  simp only [bindings, List.forall_mem_cons] at given
  obtain ⟨owner, spender, pk, s1, s2, o1, o2, epoch, amount, _, _, balance, _⟩ := given
  rw [debit.amountAt, debit.balanceAt]
  refine ⟨ref_address owner ready.valid, ref_address spender ready.digests.validCaller,
    ?_, amount, balance⟩
  have k := ref_point modulus pk ready.record.ownerKey
  have x := ref_point modulus s1 ready.record.s1
  have y := ref_point modulus s2 ready.record.s2
  have u := ref_point modulus o1 ready.record.o1
  have v := ref_point modulus o2 ready.record.o2
  have time := cast_epoch (req := a.req) modulus epoch
  have wires := record.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at wires
  have small : a.req.val < Field.modulus := Nat.lt_trans a.req.isLt (by decide)
  simp only [Arguments.Agrees, Arguments.arguments, Arguments.coordinates, Arguments.point,
    List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    String.reduceAppend, wires, requested.requestAt, scalar_no_wrap _ small, time]
  exact ⟨(coords k).1, (coords k).2, (coords x).1, (coords x).2, (coords y).1, (coords y).2,
    (coords u).1, (coords u).2, (coords v).1, (coords v).2, trivial, fun _ => trivial⟩

theorem agreement (modulus : ctx.modulus = Field.modulus) (ready : Randomizers.Ready ctx a)
    (b : Randomizers.Assigned a w) (checked : check env a = Bool.true) :
    evaluate ctx env (.ref "fromAddress") = some (.bytes 32 a.owner) ∧
    evaluate ctx env (.ref "spenderId") = some (.bytes 32 a.digests.caller) ∧
    Arguments.Agrees ctx env w.native ∧
    env.lookup "value" = some (.uint uint128Max (w.native NativeSupply.debit).val) ∧
    env.lookup "$helper18" = some (.uint (2^248-1) (w.native NativeEscrow.balance).val) :=
  agreement_of modulus ready b.debit b.record b.epoch checked

variable {xs : Ledger} {i : PrivateInputs.Inputs} {owner : List Nat}
  {s : CompleteWitness.State} {req : EpochWitness.Epoch} {r : CompleteWitness.Result}
  {bytes : ArtifactBytes.Bytes}

theorem assigned (checked : CurveCircuit.check bytes = Bool.true) (a : Params)
    (r : CompleteWitness.Result) (base : Witness) :
    Randomizers.Assigned a (CompleteWitness.build a r base) :=
  Randomizers.assigned (Randomizers.check_sound (CurveCircuit.check_sound checked).2.1).2.1 a
    (Randomizers.install r.hashes (CurveWitness.install a r.curve r.memo base))

theorem transcript (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (loaded : readState ctx xs i owner = some s)
    (ok : prepare ctx (params i owner req s) = some r)
    (call : check env (params i owner req s) = Bool.true)
    (funds : i.amount.val ≤ i.balance.val) (supply : i.amount.val ≤ s.supply.val)
    (epoch : req.val = s.epochData.prior.getD 0 + 1) (base : Witness) (hash : Hash) :
    let w := CompleteWitness.build (params i owner req s) r base
    evaluateOperations ctx env Arguments.schedule = some (Arguments.ops owner s.d.caller w.native) ∧
    (Arguments.ops owner s.d.caller w.native).flatMap concreteGroups =
      Arguments.fragment.groups w.native := by
  have src := CompleteWitness.read_sound loaded
  have ready : Randomizers.Ready ctx (params i owner req s) :=
    ⟨src.identity, src.valid, src.points⟩
  have b := assigned checked (params i owner req s) r base
  have sat := (CompleteWitness.ledger_iff checked modulus loaded ok base hash).mpr ⟨funds,supply,epoch⟩
  have layout := (NativeProgram.check_sound (CompleteWitness.program_check checked)).2.2.2.1.1.1
  obtain ⟨fromAt, spenderAt, argsAt, _⟩ := agreement modulus ready b call
  obtain ⟨ow, sp⟩ := addresses ready b
  exact ⟨Arguments.evaluate_args fromAt spenderAt argsAt,
    Arguments.groups (FullCircuit.derive layout sat).arguments ow sp⟩

theorem reject_shadow {item : String × Value} (mem : item ∈ bindings a)
    {wrong : Value} (bad : wrong ≠ item.2) :
    check ((item.1, wrong) :: env) a = Bool.false := by
  cases h : check ((item.1, wrong) :: env) a with
  | «false» => rfl
  | «true» =>
    have clash := check_iff.mp h item mem
    simp [List.lookup] at clash
    exact False.elim (bad clash)

#eval show IO Unit from do
  let z : PrivateInputs.Octets := Vector.replicate 32 0
  let p := (one,zero)
  let a : Params := ⟨⟨3,z,z,7,z⟩,9,⟨List.range 32,List.replicate 32 0⟩,1,1,
    .missingOwner, (List.range 32).reverse, ⟨p,p,p,p,p,p,p,zero⟩⟩
  let env := bindings a
  unless check env a && check (env ++ [("value",.native 0)]) a do
    throw <| IO.userError "wrong call lookup order"
  for (name, _) in env do
    if check ((name,.native 0) :: env) a || check (env.filter (·.1 != name)) a then
      throw <| IO.userError s!"accepted missing or shadowed {name}"
  for item in [("spendEpoch", Value.uint (2^64-1) 2), ("value", .uint uint128Max 4),
      ("$helper18", .uint uint128Max 7), ("ownerPk", .jubjubPoint 0 1),
      ("spenderId", .bytes 32 a.owner), ("$helper21", .bytes 32 (List.range 32))] do
    if check (item :: env) a then throw <| IO.userError s!"accepted wrong {item.1}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.SourceArguments
