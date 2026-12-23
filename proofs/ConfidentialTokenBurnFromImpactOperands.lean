import proofs.ConfidentialTokenBurnFromEpochHistory

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactOperands

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Term RecordKind)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintNativeMeaning (Witness)
open ConfidentialTokenMintSupply (uint128Max)
open CompleteWitness (params readState prepare build streams)
open SourceEncoding (Roots encodeState)
open NativeEscrow (KeyAgreement)
open Randomizers (Params)
open ConfidentialTokenMintCreditCompleteness (low)

def outputNames := ["result.nextSpenderC1X", "result.nextSpenderC1Y",
    "result.nextSpenderC2X", "result.nextSpenderC2Y",
    "result.nextOwnerC1X", "result.nextOwnerC1Y", "result.nextOwnerC2X", "result.nextOwnerC2Y",
    "result.ownerMemoEphemeralX", "result.ownerMemoEphemeralY", "result.ownerMemoAmount"]

def result (a : Params) (out : CompleteWitness.Result) : List Scalar :=
  let c := out.curve
  [scalar c.spenderFirst.1, scalar c.spenderFirst.2, scalar c.spenderSecond.1, scalar c.spenderSecond.2,
   scalar c.ownerFirst.1, scalar c.ownerFirst.2, scalar c.ownerSecond.1, scalar c.ownerSecond.2,
   scalar c.ephemeral.1, scalar c.ephemeral.2, scalar (CurveWitness.remaining a + low out.memo.mask)]

def nativeBindings (names : List String) (vs : List Scalar) : EvalEnv :=
  names.zip (vs.map fun v => Value.native v.val)

/-- Compare all eleven write operands against actual source returns.
A missing or differently tagged result fails before field conversion. -/
def matchesResults (outputs : EvalEnv) (a : Params) (out : CompleteWitness.Result) : _root_.Bool :=
  (nativeBindings outputNames (result a out)).all fun p => decide (outputs.lookup p.1 = some p.2)

theorem matches_iff {outputs : EvalEnv} {a : Params} {out : CompleteWitness.Result} :
    matchesResults outputs a out = Bool.true ↔
    ∀ p ∈ nativeBindings outputNames (result a out), outputs.lookup p.1 = some p.2 := by
  simp only [matchesResults,List.all_eq_true,decide_eq_true_eq]

def reads (s : CompleteWitness.State) : EvalEnv :=
  let d := s.record.data
  [("isInitialized", .bool Bool.true), ("ownerRegistered", .bool Bool.true),
   ("spenderRegistered", .bool Bool.true), ("ownerEscrowPresent", .bool Bool.true),
   ("escrowPresent", .bool Bool.true),
   ("spendEpochOwnerPresent", .bool s.epochData.previous.isSome),
   ("spendEpochPresent", .bool s.epochData.prior.isSome),
   ("actualSpendEpoch", .uint (2^64-1) s.epochData.next.val),
   ("currentSupply", .uint uint128Max s.supply.val),
   ("storedSpenderKey_x", .native d.spenderKey.1.val),
   ("storedSpenderKey_y", .native d.spenderKey.2.val),
   ("storedOwnerKey_x", .native d.ownerKey.1.val),
   ("storedOwnerKey_y", .native d.ownerKey.2.val)] ++
    nativeBindings EscrowRead.names d.values

/-- Reads come from the checked snapshot. Only the source call bindings
and actual returned values supply the remaining operands. -/
def environment (a : Params) (s : CompleteWitness.State) (outputs : EvalEnv) :=
  SourceArguments.bindings a ++ reads s ++ outputs

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

theorem result_wires (checked : CurveCircuit.check bytes = Bool.true)
    (a : Params) (out : CompleteWitness.Result) (base : Witness) :
    NativeEscrow.resultFields (build a out base).native = result a out := by
  let w := build a out base
  have b : CurveWitness.Bound a out.curve out.memo w :=
    CurveWitness.built a out.hashes out.curve out.memo base (CurveCircuit.check_sound checked).2.2.1
  have fieldsAt := b.fields
  simp only [CurveWitness.values, List.forall_mem_cons] at fieldsAt
  change [w.native "%v266", w.native "%v267", w.native "%v268", w.native "%v269", w.native "%v270", w.native "%v271", w.native "%v272", w.native "%v273", w.native "%v274", w.native "%v275", w.native "%v276"] = _
  simp only [fieldsAt,result]

private theorem read_fields {names : List String} {values : List Scalar}
    (modulus : ctx.modulus = Field.modulus) (len : names.length = values.length)
    (bound : ∀ item ∈ nativeBindings names values, env.lookup item.1 = some item.2) :
    (names.map Term.ref).mapM (fun term => do
      let .native n ← evaluate ctx env term | none
      return scalar n) = some values := by
  induction names generalizing values with
  | nil => cases values <;> simp_all
  | cons n ns ih =>
    cases values with
    | nil => simp at len
    | cons v vs =>
      have atHead : env.lookup n = some (.native v.val) := bound _ (List.mem_cons_self ..)
      have tail : ∀ item ∈ nativeBindings ns vs, env.lookup item.1 = some item.2 :=
        fun item h => bound item (List.mem_cons_of_mem _ h)
      have canonical : scalar v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      rw [List.map_cons,List.mapM_cons]
      simp only [ih (Nat.succ.inj len) tail]
      simp [evaluate,atHead,validated,valid,ImpactScalarPrimitives.canonical,
        modulus,v.isLt,canonical]

private theorem record_fields {kind : RecordKind} {names : List String} {values : List Scalar}
    (modulus : ctx.modulus = Field.modulus) (size : names.length = kind.fields.length)
    (len : names.length = values.length)
    (bound : ∀ item ∈ nativeBindings names values, env.lookup item.1 = some item.2) :
    fields ctx env kind (names.map Term.ref) = some values := by
  unfold fields
  simp only [List.length_map, size, beq_self_eq_true, guard, ite_true, pure_bind]
  exact read_fields modulus len bound

theorem call_check (a : Params) (s : CompleteWitness.State) (outputs : EvalEnv) :
    SourceArguments.check (environment a s outputs) a = Bool.true := by
  rw [SourceArguments.check_iff]
  simp only [SourceArguments.bindings, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => trivial⟩

theorem old_record (modulus : ctx.modulus = Field.modulus) (a : Params)
    (s : CompleteWitness.State) (outputs : EvalEnv) :
    fields ctx (environment a s outputs) .escrow (EscrowRead.names.map Term.ref) =
      some s.record.data.values := by
  refine record_fields modulus rfl rfl ?_
  change ∀ item ∈ [("oldEscrow_spenderCtC1X",Value.native s.record.data.s1.1.val),
      ("oldEscrow_spenderCtC1Y",Value.native s.record.data.s1.2.val),
      ("oldEscrow_spenderCtC2X",Value.native s.record.data.s2.1.val),
      ("oldEscrow_spenderCtC2Y",Value.native s.record.data.s2.2.val),
      ("oldEscrow_ownerCtC1X",Value.native s.record.data.o1.1.val),
      ("oldEscrow_ownerCtC1Y",Value.native s.record.data.o1.2.val),
      ("oldEscrow_ownerCtC2X",Value.native s.record.data.o2.1.val),
      ("oldEscrow_ownerCtC2Y",Value.native s.record.data.o2.2.val),
      ("oldEscrow_ownerMemoEphemeralX",Value.native s.record.data.memo.1.val),
      ("oldEscrow_ownerMemoEphemeralY",Value.native s.record.data.memo.2.val),
      ("oldEscrow_ownerMemoAmount",Value.native s.record.data.masked.val)],
      (environment a s outputs).lookup item.1 = some item.2
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => trivial⟩

theorem new_record {a : Params} (modulus : ctx.modulus = Field.modulus)
    (matched : matchesResults outputs a out = Bool.true) (s : CompleteWitness.State) :
    fields ctx (environment a s outputs) .escrow NativeEscrow.outputs = some (result a out) := by
  change fields ctx _ .escrow (outputNames.map Term.ref) = _
  refine record_fields modulus rfl rfl ?_
  have bound := matches_iff.mp matched
  intro item mem
  have listed : item.1 ∈ outputNames := by
    have h := List.of_mem_zip mem
    exact h.1
  rw [← bound item mem]
  generalize item.1 = n at *
  simp only [outputNames,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem boolean {n : String} {b : _root_.Bool}
    (atName : env.lookup n = some (.bool b)) :
    evaluate ctx env (.ref n) = some (.bool b) := by
  simp [evaluate,atName,validated,valid,ImpactScalarPrimitives.canonical]

private theorem epoch_read {n : EpochWitness.Epoch}
    (modulus : ctx.modulus = Field.modulus)
    (atName : env.lookup "actualSpendEpoch" = some (.uint (2^64-1) n.val)) :
    evaluate ctx env (.ref "actualSpendEpoch") = some (.uint (2^64-1) n.val) := by
  have cap : 2^64-1 ≤ ScalarPolicy.maxUint := by decide
  have fits : n.val ≤ 2^64-1 := Nat.le_sub_one_of_lt n.isLt
  have small : n.val < Field.modulus := Nat.lt_trans n.isLt (by decide)
  simp [evaluate,atName,validated,valid,ImpactScalarPrimitives.canonical,modulus,cap,fits,small]

structure Operands (ctx : EvalContext) (e : EvalEnv) (s : CompleteWitness.State)
    (w : Assignment) : Prop where
  initialized : evaluate ctx e (.cast .native (.ref "isInitialized")) = some (.native 1)
  ownerRegistered : evaluate ctx e (.ref "ownerRegistered") = some (.bool Bool.true)
  spenderRegistered : evaluate ctx e (.ref "spenderRegistered") = some (.bool Bool.true)
  account : evaluate ctx e (.ref "ownerEscrowPresent") = some (.bool Bool.true)
  allowance : evaluate ctx e (.ref "escrowPresent") = some (.bool Bool.true)
  old : fields ctx e .escrow (EscrowRead.names.map Term.ref) = some (EscrowRead.oldFields w)
  parent : evaluate ctx e (.ref "spendEpochOwnerPresent") = some (.bool s.epochData.previous.isSome)
  child : evaluate ctx e (.ref "spendEpochPresent") = some (.bool s.epochData.prior.isSome)
  actual : evaluate ctx e (.ref "actualSpendEpoch") = some (.uint (2^64-1) (w SpendEpoch.actual).val)
  written : fields ctx e .escrow NativeEscrow.outputs = some (NativeEscrow.resultFields w)
  spenderKey : fields ctx e .jubjubKey (Registration.coords "storedSpenderKey") =
    some [w Registration.sx,w Registration.sy]
  ownerKey : fields ctx e .jubjubKey (Registration.coords "storedOwnerKey") =
    some [w Registration.ox,w Registration.oy]
  supply : e.lookup "currentSupply" = some (.uint uint128Max (w NativeSupply.current).val)
  amount : e.lookup "value" = some (.uint uint128Max (w NativeSupply.debit).val)

/-- Any witness bound to the snapshot supplies every operand. Its guarded
setup wires are not needed. -/
theorem construct_of {a : Params} {w : Witness} (modulus : ctx.modulus = Field.modulus)
    (record : RecordInputs.Bound s.record.data w)
    (epoch : EpochWitness.Bound a.req s.epochData.next w)
    (supply : (w.native NativeSupply.current).val = s.supply.val)
    (amount : (w.native NativeSupply.debit).val = a.input.amount.val)
    (results : NativeEscrow.resultFields w.native = result a out)
    (matched : matchesResults outputs a out = Bool.true) :
    Operands ctx (environment a s outputs) s w.native := by
  have wires := RecordCircuit.stored_values record
  refine ⟨?_,boolean rfl,boolean rfl,boolean rfl,boolean rfl,?_,boolean rfl,boolean rfl,
    ?_,?_,?_,?_,?_,?_⟩
  · have h : evaluate ctx (environment a s outputs) (.ref "isInitialized") =
        some (.bool Bool.true) := boolean rfl
    conv => lhs; unfold evaluate; rw [h]
    rw [modulus]
    rfl
  · rw [wires.1]
    exact old_record modulus a s outputs
  · rw [epoch.actualAt,scalar_no_wrap _ (Nat.lt_trans s.epochData.next.isLt (by decide))]
    exact epoch_read (n := s.epochData.next) modulus rfl
  · rw [results]
    exact new_record modulus matched s
  · rw [wires.2.2]
    change fields _ _ _ (["storedSpenderKey_x","storedSpenderKey_y"].map Term.ref) = _
    refine record_fields modulus rfl rfl ?_
    intro item mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · obtain rfl := List.mem_singleton.mp mem; rfl
  · rw [wires.2.1]
    change fields _ _ _ (["storedOwnerKey_x","storedOwnerKey_y"].map Term.ref) = _
    refine record_fields modulus rfl rfl ?_
    intro item mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · obtain rfl := List.mem_singleton.mp mem; rfl
  · rw [supply]; rfl
  · rw [amount]; rfl

theorem construct (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (matched : matchesResults outputs (params i owner req s) out = Bool.true)
    (base : Witness) :
    let a := params i owner req s
    Operands ctx (environment a s outputs) s (build a out base).native := by
  intro a
  have b := SourceArguments.assigned checked a out base
  exact construct_of modulus b.record b.epoch b.debit.supplyAt b.debit.amountAt
    (result_wires checked a out base) matched

#eval show IO Unit from do
  let p := (one,zero)
  let z : PrivateInputs.Octets := Vector.replicate 32 0
  let a : Params := ⟨⟨3,z,z,7,z⟩,9,⟨List.range 32,List.replicate 32 0⟩,1,1,
    .missingOwner, (List.range 32).reverse, ⟨p,p,p,p,p,p,p,zero⟩⟩
  let c : CurveWitness.Curve := ⟨(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50)⟩
  let zeroBytes := List.replicate 32 0
  let out : CompleteWitness.Result := ⟨⟨zeroBytes,zeroBytes,zeroBytes⟩,c,⟨zeroBytes,zeroBytes⟩⟩
  let actual := nativeBindings outputNames (result a out)
  unless actual.length == 11 && matchesResults actual a out do
    throw <| IO.userError "missing burnFrom result"
  for (n,_) in actual do
    for bad in [actual.filter (·.1 != n), (n,Value.native 99) :: actual, (n,Value.native Field.modulus) :: actual,
        (n,Value.uint uint128Max 0) :: actual] do
      if matchesResults bad a out then throw <| IO.userError s!"accepted wrong return {n}"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactOperands
