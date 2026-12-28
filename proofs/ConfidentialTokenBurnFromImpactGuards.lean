import proofs.ConfidentialTokenBurnFromImpactBytes

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactGuards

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
open ImpactOperands (environment)
open ImpactBytes (guards pair presence)
open ImpactScalarPrimitives (equal scalarType?)
variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {r : Roots} {i : PrivateInputs.Inputs} {owner : List Nat} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

private theorem flag {n : String} (found : env.lookup n = some (.bool Bool.true)) :
    evaluate ctx env (presence n) = some (.bool Bool.true) := by
  simp [presence,evaluate,found,validated,valid,ImpactScalarPrimitives.canonical,equal,scalarType?,guard]
  rfl

private theorem native_eq {n : String} {t : Term} {v : Scalar}
    (modulus : ctx.modulus = Field.modulus) (found : env.lookup n = some (.native v.val))
    (rhs : evaluate ctx env t = some (.native v.val)) :
    evaluate ctx env (.eq (.ref n) t) = some (.bool Bool.true) := by
  simp [evaluate,found,rhs,validated,valid,ImpactScalarPrimitives.canonical,equal,scalarType?,guard,modulus,v.isLt]
  rfl

private theorem native_ref {n m : String} {v : Scalar}
    (modulus : ctx.modulus = Field.modulus) (left : env.lookup n = some (.native v.val))
    (right : env.lookup m = some (.native v.val)) :
    evaluate ctx env (.eq (.ref n) (.ref m)) = some (.bool Bool.true) := by
  apply native_eq modulus left
  simp [evaluate,right,validated,valid,ImpactScalarPrimitives.canonical,modulus,v.isLt]

private theorem coords {x y p : String} {v : RecordInputs.Pair}
    (modulus : ctx.modulus = Field.modulus) (good : RecordInputs.Good ctx v)
    (left : env.lookup x = some (.native v.1.val)) (right : env.lookup y = some (.native v.2.val))
    (found : env.lookup p = some (SourceArguments.pointValue v)) :
    ∀ g ∈ pair x y p, evaluate ctx env g = some (.bool Bool.true) := by
  have success : ctx.jubjub.pointValid (v.1.val,v.2.val) = .ok () := good.2.2.2
  have pointAt : evaluate ctx env (.ref p) = some (.jubjubPoint v.1.val v.2.val) := by
    simp [evaluate,found,SourceArguments.pointValue,validated,valid,modulus,v.1.isLt,v.2.isLt,success]
    rfl
  simp only [pair,List.forall_mem_cons,List.not_mem_nil,false_implies]
  refine ⟨native_eq modulus left ?_, native_eq modulus right ?_, fun _ => trivial⟩
  all_goals
    conv => lhs; unfold evaluate; rw [pointAt]
    rfl

private theorem counter_guard {n : EpochWitness.Epoch}
    (modulus : ctx.modulus = Field.modulus)
    (actual : env.lookup "actualSpendEpoch" = some (.uint (2^64-1) n.val))
    (requested : env.lookup "spendEpoch" = some (.uint (2^64-1) n.val)) :
    evaluate ctx env (.eq (.ref "actualSpendEpoch") (.ref "spendEpoch")) =
      some (.bool Bool.true) := by
  have cap : 2^64-1 ≤ ScalarPolicy.maxUint := by decide
  have fits : n.val ≤ 2^64-1 := Nat.le_sub_one_of_lt n.isLt
  have small : n.val < Field.modulus := Nat.lt_trans n.isLt (by decide)
  simp [evaluate,actual,requested,validated,valid,ImpactScalarPrimitives.canonical,modulus,cap,fits,small,equal,scalarType?,guard]
  rfl

theorem passed (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : encodeState state = some r) (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next))
    (out : CompleteWitness.Result) (base : Witness) :
    let e := environment (params i owner req s) s outputs
    ∀ g ∈ guards, evaluate ctx e g = some (.bool Bool.true) := by
  intro e
  have src := CompleteWitness.read_sound loaded
  obtain ⟨_,x,y⟩ := SourceRun.input_record checked encoded loaded call run out base
  have bound := (SourceArguments.assigned checked (params i owner req s) out base).record
  have keys := (RecordCircuit.stored_values bound).2.2
  simp only [List.cons.injEq] at keys
  rw [keys.1] at x
  rw [keys.2.1] at y
  have nextAt := (LedgerCounter.resolve_iff.mp src.epochData).next
  have requested := (EpochSuccess.source_counter encoded loaded call run).1
  have actual : e.lookup "actualSpendEpoch" = some (.uint (2^64-1) req.val) := by
    rw [requested, ← nextAt]
    rfl
  simp only [guards, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨flag rfl,flag rfl,flag rfl,?_,?_,fun _ => trivial⟩,
    coords modulus src.points.ownerKey rfl rfl rfl⟩,⟨flag rfl,flag rfl,fun _ => trivial⟩⟩,
    coords modulus src.points.s1 rfl rfl rfl⟩,coords modulus src.points.s2 rfl rfl rfl⟩,
    coords modulus src.points.o1 rfl rfl rfl⟩,coords modulus src.points.o2 rfl rfl rfl⟩,
    counter_guard (n := req) modulus actual rfl,fun _ => trivial⟩
  · exact native_ref (v := s.record.data.spenderKey.1) modulus rfl x
  · exact native_ref (v := s.record.data.spenderKey.2) modulus rfl y

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ImpactGuards
