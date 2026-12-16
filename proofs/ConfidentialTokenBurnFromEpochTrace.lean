import proofs.ConfidentialTokenBurnFromLedger
import proofs.ConfidentialTokenBurnFromFrame

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochTrace

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame

abbrev Frame := EvalEnv × LedgerState
abbrev Items := List (Effect × Nat)
abbrev Tree := List (Value × LedgerValue)
abbrev maximum := 2^64-1
def name := "escrowSpendEpochs"
def parentPath (line col : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean",line,col⟩
    (.ref "fromAddress"))]

def ownerTest : Effect := .memberPath name "spendEpochOwnerPresent" (parentPath 987 30)
def create : Effect := .emptyMapPath name (parentPath 989 32)
def spenderTest : Effect := .memberPath name "spendEpochPresent" (escrowPath 992 30 53)
def resetEpoch : Effect := .counterReset name (escrowPath 994 31 54)
def bump : Effect := .counterAdjust name (escrowPath 997 33 56) Bool.false (.uint (2^32-1) 1)
def fetch : Effect := .counterRead name "actualSpendEpoch" (escrowPath 998 28 51)
def compareEpoch : Effect :=
  .require (.eq (.ref "actualSpendEpoch" : Expr (.uint maximum)) (.ref "spendEpoch"))

def segment : Items := [(ownerTest,25),(create,26),(spenderTest,27),(resetEpoch,28),
  (bump,29),(fetch,30),(compareEpoch,31)]

def before := burnFromEntry.effects.zipIdx.take 25
def after := burnFromEntry.effects.zipIdx.drop 32

set_option maxRecDepth 8192 in
theorem shape : burnFromEntry.effects.zipIdx = before ++ (segment ++ after) := by
  with_unfolding_all rfl

def step (ctx : EvalContext) (frame : Frame) (item : Effect × Nat) :=
  (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) frame.1 frame.2
    item.1 (callerGuard burnFromEntry item.2)

theorem cons {ctx : EvalContext} {start finish : Frame} {item : Effect × Nat} {rest : Items}
    (ok : forIn (item :: rest) start (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish) :
    ∃ mid, step ctx start item = .ok mid ∧
      forIn rest mid (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish := by
  rw [List.forIn_cons] at ok
  obtain ⟨_, act, more⟩ := bind_ok ok
  unfold callerStep at act
  obtain ⟨⟨_,_⟩, run, yielded⟩ := bind_ok act
  cases yielded
  exact ⟨_, run, more⟩

structure Inputs (env : EvalEnv) (owner spender : List Nat) (request : Nat) : Prop where
  fromAt : env.lookup "fromAddress" = some (.bytes 32 owner)
  spenderAt : env.lookup "spenderId" = some (.bytes 32 spender)
  requested : env.lookup "spendEpoch" = some (.uint maximum request)

variable {ctx : EvalContext} {env outputs : EvalEnv} {state next : LedgerState}
  {owner spender : List Nat} {request : Nat}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem extract (input : Inputs env owner spender request)
    (run : burnFromEntry.run ctx env state = .ok (outputs,next)) :
    ∃ start finish : Frame,
      Inputs start.1 owner spender request ∧
      start.2.trees.lookup name = state.trees.lookup name ∧
      forIn segment start (callerStep burnFromEntry (mintEffectContext ctx)) = .ok finish ∧
      next.trees.lookup name = finish.2.trees.lookup name := by
  obtain ⟨values,circuit⟩ := circuit_success run
  obtain ⟨finalEnv, effects⟩ := burnFrom_effects ctx env values outputs state next circuit run
  obtain ⟨_,_,_,aligned,guarded,_⟩ := burnFrom_operations
  have full := entry_loop _ _ _ _ _ _ aligned guarded effects
  rw [shape] at full
  obtain ⟨start,first,tail⟩ := cut_loop _ _ _ _ _ _ full
  obtain ⟨finish,mid,last⟩ := cut_loop _ _ _ _ _ _ tail
  have keep (n : String) {v : Value} (given : env.lookup n = some v)
      (safe : before.all (fun j => keepsBinding n j.1 && supportedGuard j.1
        (callerGuard burnFromEntry j.2)) = Bool.true) : start.1.lookup n = some v :=
    loop_keeps _ _ n v _ _ _ safe
      ((input_unshadowed ctx _ _ _ n circuit (by simp [given])).trans given) first
  exact ⟨start,finish,⟨keep _ input.fromAt (by with_unfolding_all rfl),
    keep _ input.spenderAt (by with_unfolding_all rfl),
    keep _ input.requested (by with_unfolding_all rfl)⟩,
    loop_keeps_tree _ _ name _ _ _ (by with_unfolding_all rfl) first, mid,
    loop_keeps_tree _ _ name _ _ _ (by with_unfolding_all rfl) last⟩

theorem ownerTest_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    step ctx (env,state) (ownerTest,25) =
      runEffectWithEnv (mintEffectContext ctx) ownerTest env state := by
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) env state ownerTest none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [ownerTest, runEffectWithEnv, bind_pure_comp]
  rfl

theorem create_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (present : _root_.Bool) :
    step ctx ((("spendEpochOwnerPresent",Value.bool present) :: env),state) (create,26) =
      if present then .ok ((("spendEpochOwnerPresent",Value.bool present) :: env), state) else
      runEffectWithEnv (mintEffectContext ctx) create (("spendEpochOwnerPresent",Value.bool present) :: env) state := by
  cases present
  case «true» => with_unfolding_all rfl
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) (("spendEpochOwnerPresent",Value.bool Bool.false) :: env) state create none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [create, runEffectWithEnv, bind_pure_comp, Bool.false_eq_true, ite_false]
  rfl

theorem spenderTest_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    step ctx (env,state) (spenderTest,27) =
      runEffectWithEnv (mintEffectContext ctx) spenderTest env state := by
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) env state spenderTest none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [spenderTest, runEffectWithEnv, bind_pure_comp]
  rfl

theorem resetEpoch_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (present : _root_.Bool) :
    step ctx ((("spendEpochPresent",Value.bool present) :: env),state) (resetEpoch,28) =
      if present then .ok ((("spendEpochPresent",Value.bool present) :: env), state) else
      runEffectWithEnv (mintEffectContext ctx) resetEpoch (("spendEpochPresent",Value.bool present) :: env) state := by
  cases present
  case «true» => with_unfolding_all rfl
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) (("spendEpochPresent",Value.bool Bool.false) :: env) state resetEpoch none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [resetEpoch, runEffectWithEnv, bind_pure_comp, Bool.false_eq_true, ite_false]
  rfl

theorem bump_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    step ctx (env,state) (bump,29) =
      runEffectWithEnv (mintEffectContext ctx) bump env state := by
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) env state bump none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [bump, runEffectWithEnv, bind_pure_comp]
  rfl

theorem fetch_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    step ctx (env,state) (fetch,30) =
      runEffectWithEnv (mintEffectContext ctx) fetch env state := by
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) env state fetch none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [fetch, runEffectWithEnv, bind_pure_comp]
  rfl

theorem compareEpoch_step (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    step ctx (env,state) (compareEpoch,31) =
      runEffectWithEnv (mintEffectContext ctx) compareEpoch env state := by
  refine Eq.trans (b := (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx) env state compareEpoch none) ?_ ?_
  · with_unfolding_all rfl
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [compareEpoch, runEffectWithEnv, bind_pure_comp]
  rfl

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochTrace
