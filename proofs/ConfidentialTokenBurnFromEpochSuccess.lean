import proofs.ConfidentialTokenBurnFromEpochInitialization
import proofs.ConfidentialTokenBurnFromSourceRun

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochSuccess

open Noctium ConfidentialTokenMintSupply MintTrace EpochTrace EpochInitialization

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {owner spender : List Nat} {request n : Nat} {mid finish : Frame}

private theorem current {parents children : Tree} {value : Nat}
    (outer : parents.lookup (.bytes 32 owner) = some (.map children))
    (inner : children.lookup (.bytes 32 spender) = some (counterValue n))
    (ok : (mint_semantics_helper% counterValueAt) ctx (.map parents)
      [.bytes 32 owner,.bytes 32 spender] = .ok value) : value = n := by
  have lookup : (mint_semantics_helper% treeLookup) (.map parents)
      [.bytes 32 owner,.bytes 32 spender] = some (.scalar (.uint maximum n)) := by
    change (parents.lookup (.bytes 32 owner)).bind (fun v =>
      (mint_semantics_helper% treeLookup) v [.bytes 32 spender]) = _
    rw [outer]
    change (children.lookup (.bytes 32 spender)).bind some = _
    rw [inner]; rfl
  conv at ok => lhs; whnf
  rw [lookup] at ok
  cases flag : (mint_semantics_helper% canonical) ctx (.uint maximum) n <;>
    simp only [Value.as, beq_self_eq_true, ite_true, flag, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false] at ok <;> cases ok
  rfl

theorem incremented (input : Inputs env owner spender request)
    (initial : Stored state owner spender (some n))
    (ok : step ctx (env,state) (bump,29) = .ok finish) :
    n + 1 ≤ maximum ∧ finish.1 = env ∧ Stored finish.2 owner spender (some (n+1)) ∧
      finish.2.trees.lookup name = overwrite (state.trees.lookup name) owner spender (n+1) := by
  obtain ⟨parents,children,root,outer,inner⟩ := initial
  rw [bump_step] at ok
  simp only [bump,runEffectWithEnv,root] at ok
  obtain ⟨path, evaluated, rest⟩ := bind_ok ok
  rw [escrow_path_eval input.fromAt input.spenderAt evaluated] at rest
  obtain ⟨v, readAt, rest⟩ := bind_ok rest
  have eq := current (n := n) outer inner readAt
  subst v
  obtain ⟨amount, amountAt, rest⟩ := bind_ok rest
  have one : amount = 1 := by
    simp only [Expr.eval] at amountAt
    split at amountAt <;> cases amountAt
    rfl
  subst amount
  obtain ⟨updated, changeAt, rest⟩ := bind_ok rest
  change (do
    if n > maximum - 1 then throw "Counter addition overflow"
    pure (n + 1)) = (Except.ok updated : Except String Nat) at changeAt
  split at changeAt
  · cases changeAt
  · cases changeAt
    split at rest <;> try contradiction
    rename_i changed written
    cases rest
    have eq := write_eq (n := n+1) (spender := spender) outer written
    obtain ⟨xs,ys,rfl,parentAt,childAt⟩ := written_escrow written
    refine ⟨by unfold maximum at *; omega,rfl,⟨xs,ys,List.lookup_cons_self,parentAt,childAt⟩,?_⟩
    rw [root]
    exact congrArg some eq

theorem fetched (input : Inputs env owner spender request)
    (initial : Stored state owner spender (some n))
    (ok : step ctx (env,state) (fetch,30) = .ok finish) :
    finish = (("actualSpendEpoch",.uint maximum n) :: env,state) := by
  obtain ⟨parents,children,root,outer,inner⟩ := initial
  rw [fetch_step] at ok
  simp only [fetch,runEffectWithEnv,root] at ok
  obtain ⟨path, evaluated, rest⟩ := bind_ok ok
  rw [escrow_path_eval input.fromAt input.spenderAt evaluated] at rest
  obtain ⟨v, readAt, rest⟩ := bind_ok rest
  have eq := current (n := n) outer inner readAt
  subst v
  exact (Except.ok.inj rest).symm

private theorem epochMatches {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {actual expected : Nat} {next : Frame}
    (given : env.lookup "spendEpoch" = some (.uint maximum expected))
    (ok : runEffectWithEnv ctx compareEpoch
      (("actualSpendEpoch", .uint maximum actual) :: env) state = .ok next) :
    actual = expected ∧ next = (("actualSpendEpoch", .uint maximum actual) :: env, state) := by
  let frame := ("actualSpendEpoch", Value.uint maximum actual) :: env
  have named : frame.lookup "spendEpoch" = some (.uint maximum expected) := given
  have actualNamed : frame.lookup "actualSpendEpoch" = some (.uint maximum actual) := rfl
  have same (a b : Nat) : (mint_semantics_helper% sameValue) (.uint maximum) a b =
      (a == b) := rfl
  change runEffectWithEnv ctx compareEpoch frame state = .ok next at ok
  cases a : (mint_semantics_helper% canonical) ctx (.uint maximum) actual <;>
    cases b : (mint_semantics_helper% canonical) ctx (.uint maximum) expected <;>
    simp only [runEffectWithEnv, compareEpoch, Expr.eval, named, actualNamed, Value.as,
      same, beq_self_eq_true, ite_true, a, b, _root_.Bool.not_true, _root_.Bool.not_false,
      _root_.Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  all_goals
    try cases ok; done
  split at ok
  · cases ok
  · rename_i matchOk
    cases ok
    exact ⟨by simpa using matchOk, rfl⟩

theorem ordered_advance {prior : Option Nat}
    (input : Inputs env owner spender request)
    (initial : SourceEncoding.priorAt state owner spender prior)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    request = prior.getD 0 + 1 ∧ request ≤ maximum ∧ Stored next owner spender (some request) ∧
      next.trees.lookup name = overwrite (state.trees.lookup name) owner spender request := by
  obtain ⟨⟨e,s⟩,finish,inputs,kept,steps,finalRoot⟩ := extract input run
  obtain ⟨owners,root,initial⟩ := initial
  unfold segment at steps
  obtain ⟨_,testOwner,steps⟩ := cons steps
  obtain ⟨⟨e1,s1⟩,makeOwner,steps⟩ := cons steps
  obtain ⟨input1,state1,order1⟩ := parent inputs (kept.trans root) initial testOwner makeOwner
  obtain ⟨_,testSpender,steps⟩ := cons steps
  obtain ⟨⟨e2,s2⟩,makeSpender,steps⟩ := cons steps
  obtain ⟨input2,state2,order2⟩ := child input1 state1 testSpender makeSpender
  obtain ⟨⟨e3,s3⟩,addOne,steps⟩ := cons steps
  obtain ⟨bound,equal,state3,order3⟩ := incremented input2 state2 addOne
  change e3 = e2 at equal
  subst e3
  obtain ⟨afterRead,readAt,steps⟩ := cons steps
  have eq := fetched input2 state3 readAt
  subst afterRead
  obtain ⟨last,checkAt,doneRun⟩ := cons steps
  cases doneRun
  rw [compareEpoch_step] at checkAt
  obtain ⟨agrees,rfl⟩ := epochMatches input2.requested checkAt
  subst request
  obtain ⟨parents,children,atRoot,outer,inner⟩ := state3
  refine ⟨rfl,bound,⟨parents,children,finalRoot.trans atRoot,outer,inner⟩,?_⟩
  exact finalRoot.trans (order3.trans ((order2 _).trans ((order1 _).trans
    (congrArg (fun root => overwrite root owner spender _) kept))))

theorem advance {prior : Option Nat}
    (input : Inputs env owner spender request)
    (initial : SourceEncoding.priorAt state owner spender prior)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    request = prior.getD 0 + 1 ∧ request ≤ maximum ∧ Stored next owner spender (some request) := by
  obtain ⟨eq,bound,stored,_⟩ := ordered_advance input initial run
  exact ⟨eq,bound,stored⟩

theorem stale {prior : Option Nat} (input : Inputs env owner spender request)
    (initial : SourceEncoding.priorAt state owner spender prior)
    (bad : request ≠ prior.getD 0 + 1 ∨ prior.getD 0 = maximum) :
    ¬ ∃ out successor, burnFromEntry.run ctx env state = .ok (out,successor) := by
  rintro ⟨_,_,run⟩
  obtain ⟨eq,bound,_⟩ := advance input initial run
  rcases bad with wrong | full
  · exact wrong eq
  · omega

open Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness)
open CompleteWitness (params readState prepare build streams)

variable {r : SourceEncoding.Roots} {i : PrivateInputs.Inputs} {req : EpochWitness.Epoch}
  {s : CompleteWitness.State} {out : CompleteWitness.Result} {bytes : ArtifactBytes.Bytes}

theorem source_counter (encoded : SourceEncoding.encodeState state = some r)
    (loaded : readState ctx r.ledger i owner = some s)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    req.val = s.epochData.prior.getD 0 + 1 ∧
      Stored next owner s.d.caller (some req.val) := by
  have src := CompleteWitness.read_sound loaded
  have prior := (SourceEncoding.counter_source encoded src.epochData).1
  have given := SourceArguments.check_iff.mp call
  simp only [SourceArguments.bindings,List.forall_mem_cons] at given
  obtain ⟨ownerAt,spenderAt,_,_,_,_,_,epochAt,_⟩ := given
  have input : Inputs env owner s.d.caller req.val := ⟨ownerAt,spenderAt,epochAt⟩
  obtain ⟨eq,_,stored⟩ := advance input prior run
  exact ⟨eq,stored⟩

/-- No affordability or counter premises. The checked encoding, input
agreement and oracle preparation are still explicit. -/
theorem source_complete (checked : CurveCircuit.check bytes = Bool.true)
    (modulus : ctx.modulus = Field.modulus)
    (encoded : SourceEncoding.encodeState state = some r)
    (loaded : readState ctx r.ledger i owner = some s)
    (ok : prepare ctx (params i owner req s) = some out)
    (call : SourceArguments.check env (params i owner req s) = Bool.true)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) (base : Witness) (hash : Hash) :
    let a := params i owner req s
    let w := build a out base
    FullCircuit.Satisfies ctx hash NativeProgram.expected w (streams a out base) ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (w.native NativeSupply.result).val) ∧
    Stored next owner s.d.caller (some (w.native SpendEpoch.actual).val) ∧
    outputs.lookup "caller" = some (.bytes 32 s.d.caller) := by
  obtain ⟨eq,stored⟩ := source_counter encoded loaded call run
  obtain ⟨sat,supply,caller⟩ := SourceRun.circuit_iff checked modulus encoded loaded ok call run base hash
  have src := CompleteWitness.read_sound loaded
  have observed := (LedgerCounter.resolve_iff.mp src.epochData).next
  have actual : EpochWitness.Bound req s.epochData.next (build (params i owner req s) out base) :=
    (SourceArguments.assigned checked (params i owner req s) out base).epoch
  refine ⟨sat.mpr eq,supply,?_,caller⟩
  rw [actual.actualAt, scalar_no_wrap _ (Nat.lt_trans s.epochData.next.isLt (by decide)), observed, ← eq]
  exact stored

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochSuccess
