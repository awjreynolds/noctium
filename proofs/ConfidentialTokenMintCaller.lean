import examples.openzeppelin.ConfidentialTokenComposition
import proofs.ConfidentialTokenMintInputCompleteness
import proofs.ConfidentialTokenMintBalanceConstruction

namespace OpenZeppelinPort.ConfidentialTokenMintCaller

open Noctium Noctium.Verification
open ConfidentialTokenMintSupply (mintEntry uint128Max)
open ConfidentialTokenMintNativeMeaning (ValidDigest)
open ConfidentialTokenMintInputCompleteness (packed)

def callerEntry : Entrypoint := TokenMinter.entrypoints[0]'(by decide)

/-- Entrypoint.run replaces caller-provided V1 and V2 paged bindings with the
bindings declared by this entry before executing effects. -/
def callerEffectContext (ctx : EvalContext) : EvalContext :=
  {ctx with pagedBindings := callerEntry.pagedBindings, pagedBindingsV2 := callerEntry.pagedBindingsV2}

private theorem caller_entry_no_paged_bindings : callerEntry.pagedBindings = [] := by
  with_unfolding_all rfl

private theorem caller_entry_no_paged_bindings_v2 : callerEntry.pagedBindingsV2 = [] := by
  with_unfolding_all rfl

def mintSelector : List Nat :=
  [135,100,207,96,25,29,17,160,49,163,217,96,185,52,240,70,
   198,104,99,141,22,135,34,98,240,118,29,85,157,251,105,106]

def routeRead : Effect := .readCell "route" "target" (.bytes 32)

def incrementCount : Effect :=
  .counterAdjust "issuanceCount" [] Bool.false (.uint (2 ^ 32 - 1) 1)

def commitment : Expr .native :=
  .disclose ⟨"examples/openzeppelin/ConfidentialTokenComposition.lean", 21, 7⟩
    (.letE "_noctium_call_0_0" (.ref "opening" : Expr .native)
      (.letE "_noctium_call_1_0" (.ref "recipient" : Expr (.bytes 32))
        (.letE "_noctium_call_2_0" (.ref "value" : Expr (.uint uint128Max))
          (.transientHash [.ref "_noctium_call_0_0",
             .bytesField (length := 32) (.ref "_noctium_call_1_0") 0,
             .bytesField (length := 32) (.ref "_noctium_call_1_0") 1,
             .cast .native (.ref "_noctium_call_2_0" : Expr (.uint uint128Max))]))))

def claimEffect : Effect :=
  .claimContractCall (.ref "target") (.bytes32Literal mintSelector) commitment

theorem actual_effects :
    callerEntry.name = "claimMint" ∧
    callerEntry.effects = [routeRead, claimEffect, incrementCount] ∧
    callerEntry.effectGuards = [none, none, none] ∧
    callerEntry.returns = [] ∧
    callerEntry.circuit.inputs.map (fun input => (input.name, input.ty, input.visibility)) =
      [("opening", .native, .private), ("recipient", .bytes 32, .private),
       ("value", .uint uint128Max, .private)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Request where
  opening : Nat
  recipient : List Nat
  value : Nat
  deriving DecidableEq, Repr

def Request.env (req : Request) : EvalEnv :=
  [("opening", .native req.opening), ("recipient", .bytes 32 req.recipient),
    ("value", .uint uint128Max req.value)]

def Request.preimage (req : Request) : List Nat :=
  [req.opening, req.recipient[31]?.getD 0,
    NativeRelationJson.littleEndianValue (req.recipient.take 31), req.value]

structure Claim where
  target : List Nat
  selector : List Nat
  commitment : Nat
  deriving DecidableEq, Repr

def evaluateClaim (ctx : EvalContext) (env : EvalEnv) : Effect → Except String Claim
  | .claimContractCall target selector digest => do
    return ⟨← target.eval ctx env, ← selector.eval ctx env, ← digest.eval ctx env⟩
  | _ => .error "expected a contract call claim"

def initial (state : LedgerState) : LedgerState :=
  {state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}

/-- The source evaluator refuses cross-contract claims. A composition check
provides the one missing step, a pure judgment on the evaluated claim. Only
the successful return exposes a caller state. No external action occurs. -/
def run (ctx : EvalContext) (submit : Claim → Except String Unit)
    (req : Request) (state : LedgerState) : Except String (Claim × LedgerState) := do
  match Disclosure.entrypoint callerEntry with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let outputs ← callerEntry.circuit.run ctx req.env
  let effectCtx := callerEffectContext ctx
  let ([first, middle, last], [none, none, none]) :=
    (callerEntry.effects, callerEntry.effectGuards) | throw "unexpected caller schedule"
  let (bindings, current) ← runEffectWithEnv effectCtx first (outputs ++ req.env) (initial state)
  let claim ← evaluateClaim effectCtx bindings middle
  submit claim
  let (finalEnv, next) ← runEffectWithEnv effectCtx last bindings current
  let _ ← Entrypoint.evalReturns effectCtx callerEntry finalEnv
  return (claim, next)

def countCell (n : Nat) := LedgerValue.scalar (.uint (2 ^ 64 - 1) n)

def successor (state : LedgerState) (n : Nat) : LedgerState :=
  {initial state with trees := updateAssoc "issuanceCount" (countCell (n + 1)) state.trees}

variable {ctx : EvalContext} {req : Request} {state next : LedgerState}
    {claim : Claim} {submit : Claim → Except String Unit} {n : Nat}

theorem source_refuses_claim (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    runEffectWithEnv ctx claimEffect env state =
      .error "reference evaluator does not execute cross-contract claims" := by
  rfl

theorem reference_rejects (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (result : EvalEnv × LedgerState) : callerEntry.run ctx env state ≠ .ok result := by
  intro ok
  unfold Entrypoint.run at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨outputs, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨frame, effects, _⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  change runEffectsWithGuardsAndEnv (callerEffectContext ctx) callerEntry.effects
    callerEntry.effectGuards (outputs ++ env) (initial state) = .ok frame at effects
  rw [actual_effects.2.1, actual_effects.2.2.1] at effects
  simp only [runEffectsWithGuardsAndEnv] at effects
  change runEffectsWithEnv (callerEffectContext ctx)
      [routeRead, claimEffect, incrementCount] (outputs ++ env) (initial state) =
    .ok frame at effects
  unfold runEffectsWithEnv at effects
  rw [List.foldlM_cons] at effects
  obtain ⟨_, _, tail⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok effects
  rw [List.foldlM_cons] at tail
  obtain ⟨_, claimOk, _⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok tail
  rw [source_refuses_claim] at claimOk
  contradiction

theorem selector_exact : mintSelector = EntryPointHash.hash mintEntry.name := by
  rw [show mintEntry.name = "mint" from rfl]
  decide +kernel

theorem run_steps (ctx : EvalContext) (submit : Claim → Except String Unit)
    (req : Request) (state : LedgerState) :
    run ctx submit req state = (do
      let outputs ← callerEntry.circuit.run ctx req.env
      let (bindings, current) ← runEffectWithEnv (callerEffectContext ctx) routeRead
        (outputs ++ req.env) (initial state)
      let called ← evaluateClaim (callerEffectContext ctx) bindings claimEffect
      submit called
      let (_, after) ← runEffectWithEnv (callerEffectContext ctx) incrementCount bindings current
      return (called, after)) := by
  with_unfolding_all rfl

private theorem read_frame {env bindings : EvalEnv}
    (ok : runEffectWithEnv ctx routeRead env state = .ok (bindings, next)) :
    next = state := by
  simp only [routeRead, runEffectWithEnv] at ok
  repeat' first | split at ok | contradiction
  cases ok
  rfl

private theorem counter_shape {root : LedgerValue}
    (valid : (mint_semantics_helper% counterValueAt) ctx root [] = .ok n) :
    root = countCell n := by
  conv at valid => lhs; whnf
  split at valid <;> try contradiction
  next raw atRoot =>
    change some root = some (.scalar raw) at atRoot
    cases atRoot
    cases raw <;> try contradiction
    next maximum count =>
      simp only [Value.as, beq_iff_eq] at valid
      by_cases eq : 2 ^ 64 - 1 = maximum
      · simp only [ite_eq_left eq] at valid
        split at valid <;> try contradiction
        cases valid
        rw [← eq]
        rfl
      · simp only [ite_eq_right eq] at valid
        contradiction

private theorem counter_exact {env bindings : EvalEnv}
    (ok : runEffectWithEnv ctx incrementCount env state = .ok (bindings, next)) :
    ∃ count, state.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧
      next = {state with trees := updateAssoc "issuanceCount" (countCell (count + 1)) state.trees} := by
  simp only [incrementCount, runEffectWithEnv] at ok
  obtain ⟨path, peval, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  have empty : path = [] := by
    change Except.ok [] = Except.ok path at peval
    exact (Except.ok.inj peval).symm
  subst path
  split at ok <;> try contradiction
  next root found =>
    obtain ⟨current, valid, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
    obtain ⟨amount, computed, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
    obtain ⟨value, increased, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
    rw [Expr.eval] at computed
    split at computed <;> try contradiction
    cases computed
    change (do
      if current > (2 ^ 64 - 1) - 1 then throw "Counter addition overflow"
      pure (current + 1) : Except String Nat) = .ok value at increased
    dsimp only at increased
    split at increased <;> try contradiction
    next fits =>
      cases increased
      rw [counter_shape valid] at found
      cases ok
      exact ⟨current, found, by omega, rfl⟩

theorem run_success (ok : run ctx submit req state = .ok (claim, next)) :
    submit claim = .ok () ∧
    ∃ count, state.trees.lookup "issuanceCount" = some (countCell count) ∧
      count < 2 ^ 64 - 1 ∧ next = successor state count ∧
      next.trees.lookup "issuanceCount" = some (countCell (count + 1)) := by
  rw [run_steps] at ok
  obtain ⟨_, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨bindings, current⟩, routeOk, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨_, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨⟩, submitted, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨_, after⟩, incOk, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  cases ok
  have frame := read_frame routeOk
  subst current
  obtain ⟨count, found, room, update⟩ := counter_exact incOk
  exact ⟨submitted, count, found, room, update, by rw [update]; rfl⟩

theorem overflow_rejects
    (full : state.trees.lookup "issuanceCount" = some (countCell (2 ^ 64 - 1))) :
    run ctx submit req state ≠ .ok (claim, next) := by
  intro ok
  obtain ⟨_, count, stored, room, _⟩ := run_success ok
  rw [full] at stored
  cases stored
  omega

open ConfidentialTokenMintBalanceConstruction (valid_digest eval_bytes_ref source_low31)
open ConfidentialTokenMintNativeMeaning (littleEndian)
open NativeRelationJson (littleEndianValue)

structure Valid (ctx : EvalContext) (req : Request) (target : List Nat) (digest : Nat) : Prop where
  modulus : ctx.modulus = Field.modulus
  opening : req.opening < Field.modulus
  recipient : ValidDigest req.recipient
  value : req.value ≤ uint128Max
  destination : ValidDigest target
  hashed : ctx.transientHash req.preimage = .ok digest
  digestRange : digest < Field.modulus

private theorem valid_effect_context (v : Valid ctx req target digest) :
    Valid (callerEffectContext ctx) req target digest := by
  refine ⟨v.modulus, v.opening, v.recipient, v.value, v.destination, ?_, v.digestRange⟩
  exact v.hashed

variable {target : List Nat} {digest : Nat}

theorem circuit_ok (v : Valid ctx req target digest) :
    callerEntry.circuit.run ctx req.env = .ok [] := by
  have validated : callerEntry.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [v.modulus]
    with_unfolding_all rfl
  have amt : req.value < Field.modulus := Nat.lt_of_le_of_lt v.value (by decide)
  have inputs : callerEntry.circuit.inputs =
      [⟨"opening", .native, .private, callerEntry.circuit.inputs[0]'(by decide) |>.span⟩,
       ⟨"recipient", .bytes 32, .private, callerEntry.circuit.inputs[1]'(by decide) |>.span⟩,
       ⟨"value", .uint uint128Max, .private, callerEntry.circuit.inputs[2]'(by decide) |>.span⟩] := rfl
  unfold Circuit.run
  rw [validated, inputs]
  have unique : uniqueNames (req.env.map Prod.fst) = Bool.true := rfl
  have a : req.env.lookup "opening" = some (.native req.opening) := rfl
  have b : req.env.lookup "recipient" = some (.bytes 32 req.recipient) := rfl
  have c : req.env.lookup "value" = some (.uint uint128Max req.value) := rfl
  simp only [unique, List.forIn_cons, List.forIn_nil, a, b, c, Value.as, canonical_eq,
    v.modulus, v.opening, v.value, amt, valid_digest v.recipient,
    show uint128Max ≤ ScalarPolicy.maxUint by decide, Bind.bind, Except.bind, Pure.pure,
    Except.pure, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_eq_true,
    decide_true, ↓reduceIte]
  rfl

private theorem chunks {bs : List Nat} (v : ValidDigest bs) :
    (mint_semantics_helper% bytesFieldChunk) 32 0 bs = bs[31]?.getD 0 ∧
    (mint_semantics_helper% bytesFieldChunk) 32 1 bs = littleEndianValue (bs.take 31) := by
  obtain ⟨bound, _, packedEq⟩ := packed v
  have size : (littleEndian (littleEndianValue (bs.take 31)) 31).length = 31 := by rfl
  constructor
  · have drop : bs.drop 31 = [bs[31]?.getD 0] :=
      (congrArg (List.drop 31) packedEq.symm).trans (List.drop_left' size)
    change (Id.run do
      let mut result := 0
      for (value, index) in (bs.drop 31 |>.take 1).zipIdx do
        result := result + value * 256 ^ index
      return result) = _
    rw [drop]
    change 0 + bs[31]?.getD 0 * 1 = _
    simp
  · exact source_low31 _ _ bound
      ((congrArg (List.take 31) packedEq.symm).trans (List.take_left' size))

private theorem eval_opening {env : EvalEnv} {name : String} (v : Valid ctx req target digest)
    (found : env.lookup name = some (.native req.opening)) :
    (Expr.ref name : Expr .native).eval ctx env = .ok req.opening := by
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, v.modulus, v.opening]
  rfl

private theorem eval_amount {env : EvalEnv} {name : String} (v : Valid ctx req target digest)
    (found : env.lookup name = some (.uint uint128Max req.value)) :
    (Expr.ref name : Expr (.uint uint128Max)).eval ctx env = .ok req.value := by
  have amt : req.value < Field.modulus := Nat.lt_of_le_of_lt v.value (by decide)
  simp [Expr.eval.eq_65, found, Value.as, canonical_eq, v.modulus, amt, v.value,
    show uint128Max ≤ ScalarPolicy.maxUint by decide]
  rfl

private theorem hash_evaluated {env : EvalEnv} (v : Valid ctx req target digest)
    (opening : env.lookup "_noctium_call_0_0" = some (.native req.opening))
    (receiver : env.lookup "_noctium_call_1_0" = some (.bytes 32 req.recipient))
    (amount : env.lookup "_noctium_call_2_0" = some (.uint uint128Max req.value)) :
    (Expr.transientHash [.ref "_noctium_call_0_0",
      .bytesField (length := 32) (.ref "_noctium_call_1_0") 0,
      .bytesField (length := 32) (.ref "_noctium_call_1_0") 1,
      .cast .native (.ref "_noctium_call_2_0" : Expr (.uint uint128Max))]).eval ctx env =
      .ok digest := by
  have amt : req.value < Field.modulus := Nat.lt_of_le_of_lt v.value (by decide)
  have cast : (Expr.cast .native (.ref "_noctium_call_2_0" : Expr (.uint uint128Max))).eval
      ctx env = .ok req.value := by
    rw [Expr.eval.eq_72]
    simp only [Ty.isBytes, Ty.isJubjub, Ty.isForeign, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, eval_amount v amount]
    change (if req.value < ctx.modulus then Except.ok req.value
      else .error "noncanonical scalar conversion") = _
    rw [v.modulus, ite_eq_left amt]
  have high : req.recipient[31]?.getD 0 < Field.modulus :=
    Nat.lt_trans (packed v.recipient).2.1 (by decide)
  have low : littleEndianValue (req.recipient.take 31) < Field.modulus :=
    Nat.lt_trans (packed v.recipient).1 (by decide)
  have hashed := v.hashed
  unfold Request.preimage at hashed
  simp [Expr.eval, cast, eval_opening v opening,
    eval_bytes_ref (ctx := ctx) receiver v.recipient, (chunks v.recipient).1,
    (chunks v.recipient).2, v.modulus, high, low, hashed,
    Nat.not_le_of_gt v.opening, Nat.not_le_of_gt high, Nat.not_le_of_gt low,
    Nat.not_le_of_gt amt, Nat.not_le_of_gt v.digestRange,
    transientHashInputLimit, Types.maxCryptoOperands, List.forIn_cons,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

def bindings (req : Request) (target : List Nat) : EvalEnv :=
  ("target", .bytes 32 target) :: req.env

private theorem selector_eval (ctx : EvalContext) (base : EvalEnv) :
    (Expr.bytes32Literal mintSelector).eval ctx base = .ok mintSelector := by
  rw [Expr.eval]
  rfl

private theorem let_ok {env : EvalEnv} {ty : Ty} {name : String}
    {e : Expr ty} {b : Expr .native} {a : ty.Denote}
    (first : e.eval ctx env = .ok a)
    (rest : b.eval ctx ((name, Value.pack ty a) :: env) = .ok digest) :
    (Expr.letE name e b).eval ctx env = .ok digest := by
  rw [Expr.eval.eq_73, first]
  exact rest

private theorem commitment_ok (v : Valid ctx req target digest) :
    commitment.eval ctx (bindings req target) = .ok digest := by
  let base := bindings req target
  let step₁ := ("_noctium_call_0_0", Value.native req.opening) :: base
  let step₂ := ("_noctium_call_1_0", Value.bytes 32 req.recipient) :: step₁
  let step₃ := ("_noctium_call_2_0", Value.uint uint128Max req.value) :: step₂
  have opening := eval_opening (env := base) (name := "opening") v rfl
  have receiver := eval_bytes_ref (ctx := ctx) (env := step₁) (name := "recipient")
    rfl v.recipient
  have amount := eval_amount (env := step₂) (name := "value") v rfl
  have hashed := hash_evaluated (env := step₃) v rfl rfl rfl
  change commitment.eval ctx base = _
  unfold commitment
  rw [disclose_evaluation]
  refine let_ok opening ?_
  refine let_ok receiver ?_
  exact let_ok amount hashed

theorem claim_prepared (v : Valid ctx req target digest) :
    evaluateClaim ctx (bindings req target) claimEffect = .ok ⟨target, mintSelector, digest⟩ := by
  have targetOk : (Expr.ref "target" : Expr (.bytes 32)).eval ctx (bindings req target) = .ok target :=
    eval_bytes_ref rfl v.destination
  simp only [claimEffect, evaluateClaim, targetOk, selector_eval, commitment_ok v,
    Bind.bind, Except.bind]
  rfl

theorem read_route (v : Valid ctx req target digest)
    (route : state.cells.lookup "route" = some (.bytes 32 target)) :
    runEffectWithEnv (callerEffectContext ctx) routeRead req.env (initial state) =
      .ok (bindings req target, initial state) := by
  have stored : (initial state).cells.lookup "route" = some (.bytes 32 target) := route
  have emptyBindings : (callerEffectContext ctx).pagedBindings = [] := by
    simp [callerEffectContext, caller_entry_no_paged_bindings]
  have emptyBindingsV2 : (callerEffectContext ctx).pagedBindingsV2 = [] := by
    simp [callerEffectContext, caller_entry_no_paged_bindings_v2]
  simp only [routeRead, runEffectWithEnv, stored, emptyBindings, emptyBindingsV2, Value.as,
    beq_self_eq_true, Bool.true_and, canonical_eq, valid_digest v.destination,
    ↓reduceIte]
  simp [bindings]
  change Except.ok (("target", .bytes 32 target) :: req.env, initial state) =
    Except.ok (bindings req target, initial state)
  rfl

theorem prepared_steps (v : Valid ctx req target digest)
    (route : state.cells.lookup "route" = some (.bytes 32 target)) :
    run ctx submit req state = (do
      submit ⟨target, mintSelector, digest⟩
      let (_, after) ← runEffectWithEnv (callerEffectContext ctx) incrementCount
        (bindings req target) (initial state)
      return (⟨target, mintSelector, digest⟩, after)) := by
  rw [run_steps]
  simp only [circuit_ok v, List.nil_append, read_route v route,
    claim_prepared (valid_effect_context v), Bind.bind, Except.bind]

theorem rejection {message : String} (v : Valid ctx req target digest)
    (route : state.cells.lookup "route" = some (.bytes 32 target))
    (rejected : submit ⟨target, mintSelector, digest⟩ = .error message) :
    run ctx submit req state = .error message := by
  rw [prepared_steps v route, rejected]
  rfl

theorem issued (v : Valid ctx req target digest)
    (route : state.cells.lookup "route" = some (.bytes 32 target))
    (accepted : submit ⟨target, mintSelector, digest⟩ = .ok ())
    (count : state.trees.lookup "issuanceCount" = some (countCell n))
    (room : n < 2 ^ 64 - 1) :
    run ctx submit req state = .ok (⟨target, mintSelector, digest⟩, successor state n) := by
  have small : n < ctx.modulus := by rw [v.modulus]; exact Nat.lt_trans room (by decide)
  have one : 1 < ctx.modulus := by rw [v.modulus]; decide
  have increased := runEffectWithEnv_counterAdjust_top_increment (callerEffectContext ctx)
    (bindings req target)
    (initial state) "issuanceCount" n count small room one
  rw [prepared_steps v route, accepted]
  unfold incrementCount
  rw [increased]
  rfl

theorem success_claim (v : Valid ctx req target digest)
    (route : state.cells.lookup "route" = some (.bytes 32 target))
    (ok : run ctx submit req state = .ok (claim, next)) :
    claim = ⟨target, mintSelector, digest⟩ := by
  rw [prepared_steps v route] at ok
  obtain ⟨⟨⟩, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := ConfidentialTokenMintSupply.MintTrace.bind_ok ok
  cases ok
  rfl

end OpenZeppelinPort.ConfidentialTokenMintCaller
