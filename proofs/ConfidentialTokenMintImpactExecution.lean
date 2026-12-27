import proofs.ConfidentialTokenMintImpactPlan
import proofs.ConfidentialTokenMintNativeSupply
import Noctium.Verification.ImpactScalarPrimitives

/-! Evaluation of the complete mint Impact schedule in an environment containing
the call, reads and circuit results. Inactive operations emit no instructions.
This layer instantiates operands. Ledger traversal and circuit constraints lie
outside the evaluator. -/
namespace OpenZeppelinPort.ConfidentialTokenMintImpactExecution

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintImpactPlan ConfidentialTokenMintSupply
open ConfidentialTokenMintNativeSupply (supplyOps)

def valid (ctx : EvalContext) : Value → _root_.Bool
  | .bytes 32 bs => bs.length == 32 && bs.all (· < 256)
  | .jubjubPoint x y => x < ctx.modulus && y < ctx.modulus && (ctx.jubjub.pointValid (x, y)).isOk
  | v => ImpactScalarPrimitives.canonical ctx.modulus v

def validated (ctx : EvalContext) (v : Value) : Option Value :=
  if valid ctx v then some v else none

/-- Evaluate the typed mint fragment, including lexical shadowing and eager
selection of same-typed branches. All non-scalar selects in mint use Bytes32. -/
def evaluate (ctx : EvalContext) (env : EvalEnv) : Term → Option Value
  | .ref name => (env.lookup name).bind (validated ctx)
  | .field n => ImpactScalarPrimitives.nativeLiteral ctx.modulus n
  | .bool b => some (.bool b)
  | .uint maximum n => ImpactScalarPrimitives.uintLiteral ctx.modulus maximum n
  | .bytes32 bs => validated ctx (.bytes 32 bs)
  | .coordinate idx point => do
    let .jubjubPoint x y ← evaluate ctx env point | none
    match idx with
    | 0 => some (.native x)
    | 1 => some (.native y)
    | _ => none
  | .cast ty child => do
    ImpactScalarPrimitives.cast ctx.modulus ty (← evaluate ctx env child)
  | .uadd maximum left right => do
    ImpactScalarPrimitives.unsignedBinary ctx.modulus maximum .add
      (← evaluate ctx env left) (← evaluate ctx env right)
  | .usub maximum left right => do
    ImpactScalarPrimitives.unsignedBinary ctx.modulus maximum .sub
      (← evaluate ctx env left) (← evaluate ctx env right)
  | .eq left right => do
    ImpactScalarPrimitives.equal ctx.modulus (← evaluate ctx env left) (← evaluate ctx env right)
  | .bind name value body => do
    let v ← evaluate ctx env value
    evaluate ctx ((name, v) :: env) body
  | .select condition yes no => do
    let .bool active ← evaluate ctx env condition | none
    let a ← evaluate ctx env yes
    let b ← evaluate ctx env no
    match a, b with
    | .bytes 32 _, .bytes 32 _ => some (if active then a else b)
    | _, _ => ImpactScalarPrimitives.select ctx.modulus (.bool active) a b

/-- Use the existing scalar instruction where applicable. Extra cases retain
path depth, byte keys, counter alignment, schema and record field order. -/
inductive Concrete where
  | scalar (op : NativeState.Op)
  | indexPath (slot : Nat) (pushPath : _root_.Bool) (keys : List (List Nat))
  | pushBytes (storage : _root_.Bool) (bytes : List Nat)
  | popeqBytes (bytes : List Nat)
  | pushU64 (storage : _root_.Bool) (n : Nat)
  | popeqU64 (n : Nat)
  | pushFields (storage : _root_.Bool) (kind : RecordKind) (fields : List Scalar)
  | popeqFields (kind : RecordKind) (fields : List Scalar)
  | addImmediate (amount : Nat)
  | newMap
  | listReset (slot : Nat) (keys : List (List Nat))
  | listPushFront (slot : Nat) (keys : List (List Nat)) (kind : RecordKind) (fields : List Scalar)
  deriving DecidableEq, Repr

def aligned (storage : Option _root_.Bool) (alignment : Alignment)
    (v : Value) : Option Concrete :=
  let alignedCell := fun (c : NativeState.Cell) => Concrete.scalar (match storage with
    | none => .popeq c
    | some flag => .push c flag)
  match alignment, v with
  | .field, .native n => some (alignedCell (NativeState.field (scalar n)))
  | .bit, .bool b => some (alignedCell (NativeState.boolean b))
  | .bytes width, .native n =>
    let held := NativeState.sized width (scalar n)
    if held.Fits then some (alignedCell held) else none
  | .bytes32, .bytes 32 bs => some (match storage with
      | none => .popeqBytes bs
      | some flag => .pushBytes flag bs)
  | .u64, .uint maximum n =>
    if maximum = 2 ^ 64 - 1 then some (match storage with
      | none => .popeqU64 n
      | some flag => .pushU64 flag n)
    else none
  | _, _ => none

example : aligned none (.bytes 1) (.native 255) =
    some (.scalar (.popeq (NativeState.sized 1 (scalar 255)))) := by decide
example : aligned none (.bytes 1) (.native 256) = none := by decide
example : aligned (some Bool.true) (.bytes 16) (.native (2 ^ 128)) = none := by decide

def key (ctx : EvalContext) (env : EvalEnv) (term : Term) : Option (List Nat) := do
  let .bytes 32 bs ← evaluate ctx env term | none
  return bs

def fields (ctx : EvalContext) (env : EvalEnv) (kind : RecordKind)
    (args : List Term) : Option (List Scalar) := do
  guard (args.length == kind.fields.length)
  args.mapM fun term => do
    let .native n ← evaluate ctx env term | none
    return scalar n

def instantiate (ctx : EvalContext) (env : EvalEnv) : Operation → Option Concrete
  | .dup => some (.scalar .dup)
  | .index slot path => some (.scalar (.index slot path))
  | .indexPath slot path keys => return .indexPath slot path (← keys.mapM (key ctx env))
  | .push storage alignment term => (evaluate ctx env term).bind (aligned (some storage) alignment)
  | .popeq alignment term => (evaluate ctx env term).bind (aligned none alignment)
  | .pushFields storage kind args => return .pushFields storage kind (← fields ctx env kind args)
  | .popeqFields kind args => return .popeqFields kind (← fields ctx env kind args)
  | .member => some (.scalar .member)
  | .newMap => some .newMap
  | .insert depth => some (.scalar (.insert depth))
  | .addImmediate amount => some (.addImmediate amount)
  | .listReset slot keys => return .listReset slot (← keys.mapM (key ctx env))
  | .listPushFront slot keys kind args =>
    return .listPushFront slot (← keys.mapM (key ctx env)) kind (← fields ctx env kind args)

def evaluateScheduled (ctx : EvalContext) (env : EvalEnv) (item : Scheduled) :
    Option (List Concrete) := do
  if let some term := item.guard then
    let .bool active ← evaluate ctx env term | none
    if !active then return []
  return [← instantiate ctx env item.operation]

def evaluateOperations (ctx : EvalContext) (env : EvalEnv) :
    List Scheduled → Option (List Concrete)
  | [] => some []
  | item :: rest => return (← evaluateScheduled ctx env item) ++ (← evaluateOperations ctx env rest)

def guardsPass (ctx : EvalContext) (env : EvalEnv) (plan : Plan) : _root_.Bool :=
  plan.guards.all fun term => decide (evaluate ctx env term = some (.bool Bool.true))

def evaluatePlan (ctx : EvalContext) (env : EvalEnv) (plan : Plan) : Option (List Concrete) := do
  guard (ctx.modulus == Field.modulus)
  guard (guardsPass ctx env plan)
  evaluateOperations ctx env plan.operations

theorem evaluateOperations_append (ctx : EvalContext) (env : EvalEnv)
    (first second : List Scheduled) :
    evaluateOperations ctx env (first ++ second) = (do
      let a ← evaluateOperations ctx env first
      let b ← evaluateOperations ctx env second
      return a ++ b) := by
  induction first with
  | nil => simp [evaluateOperations]
  | cons item rest ih =>
    simp only [List.cons_append, evaluateOperations, ih]
    cases evaluateScheduled ctx env item <;>
      cases evaluateOperations ctx env rest <;>
      cases evaluateOperations ctx env second <;> simp

theorem validUInt (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (maximum n : Nat) (supported : maximum ≤ ScalarPolicy.maxUint) (bounded : n ≤ maximum) :
    ImpactScalarPrimitives.canonical ctx.modulus (.uint maximum n) = Bool.true := by
  have fits := Nat.lt_of_le_of_lt (Nat.le_trans bounded supported) ScalarPolicy.maxUint_lt_native
  simp [ImpactScalarPrimitives.canonical, modulus, supported, bounded, fits]

theorem readUInt (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus)
    (name : String) (n : Nat) (observed : env.lookup name = some (.uint uint128Max n))
    (bounded : n ≤ uint128Max) :
    evaluate ctx env (.ref name) = some (.uint uint128Max n) := by
  simp [evaluate, observed, validated, valid,
    validUInt ctx modulus _ _ uint128_model_bounds.1 bounded]

theorem asNative (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (n : Nat) (bounded : n ≤ uint128Max) :
    ImpactScalarPrimitives.cast ctx.modulus .native (.uint uint128Max n) = some (.native n) := by
  have fits : n < ctx.modulus := modulus.symm ▸ Nat.lt_of_le_of_lt bounded uint128_model_bounds.2.2
  simp [ImpactScalarPrimitives.cast, validUInt ctx modulus _ _ uint128_model_bounds.1 bounded,
    ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.nativeLiteral, fits, guard]

def addition : Term :=
  .uadd (2 * uint128Max) (.ref "oldSupply") (.ref "value")

theorem evaluate_addition (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (old value : Nat)
    (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max) :
    evaluate ctx env (.cast (.uint uint128Max) addition) =
      if old + value ≤ uint128Max then some (.uint uint128Max (old + value)) else none := by
  have wide := uint128_model_bounds.2.1
  have positive : 0 < ctx.modulus := by rw [modulus]; decide
  have bound : old + value ≤ 2 * uint128Max := by omega
  have fits : old + value < ctx.modulus := by
    rw [modulus]
    exact Nat.lt_of_le_of_lt (Nat.le_trans bound wide) ScalarPolicy.maxUint_lt_native
  have sum : evaluate ctx env addition = some (.uint (2 * uint128Max) (old + value)) := by
    unfold addition
    rw [evaluate, readUInt ctx env modulus _ _ supply ho, readUInt ctx env modulus _ _ amount hv]
    simp [ImpactScalarPrimitives.unsignedBinary, positive,
      validUInt ctx modulus _ _ uint128_model_bounds.1 ho,
      validUInt ctx modulus _ _ uint128_model_bounds.1 hv, ← Nat.two_mul,
      wide, bound, fits, guard]
  rw [evaluate, sum]
  simp [ImpactScalarPrimitives.cast, validUInt ctx modulus _ _ wide bound,
    ImpactScalarPrimitives.scalarNumber?, ImpactScalarPrimitives.uintLiteral,
    uint128_model_bounds.1, fits, guard]

theorem unguarded (ctx : EvalContext) (env : EvalEnv) (op : Operation) :
    evaluateScheduled ctx env ⟨none, op⟩ =
      (instantiate ctx env op).map List.singleton := by
  cases h : instantiate ctx env op <;> simp [evaluateScheduled, h] <;> rfl

theorem supply_fits (n : Nat) (bounded : n ≤ uint128Max) :
    (NativeState.sized 16 (scalar n)).Fits := by
  have small : n < Field.modulus := Nat.lt_of_le_of_lt bounded uint128_model_bounds.2.2
  refine ⟨by decide, by decide, ?_⟩
  change (scalar n).val < 256 ^ 16
  rw [scalar_no_wrap n small]
  unfold uint128Max at bounded
  omega

/-- Instantiating the exact six decoded supply operations performs the wide
addition followed by checked narrowing. Overflow yields no operation stream. -/
theorem evaluate_suffix (ctx : EvalContext) (env : EvalEnv)
    (modulus : ctx.modulus = Field.modulus) (old value : Nat)
    (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max) :
    evaluateOperations ctx env supplySuffix =
      if old + value ≤ uint128Max then
        some ((supplyOps (scalar old) (scalar (old + value))).map Concrete.scalar)
      else none := by
  have slot : evaluate ctx env (.field 6) = some (.native 6) := by
    rw [evaluate, modulus]
    rfl
  have before : evaluate ctx env (.cast .native (.ref "oldSupply")) = some (.native old) := by
    rw [evaluate, readUInt ctx env modulus _ _ supply ho]
    exact asNative ctx modulus _ ho
  have afterSum := evaluate_addition ctx env modulus old value supply amount ho hv
  change evaluateOperations ctx env [
    ⟨none, .dup⟩, ⟨none, .index 6 Bool.false⟩,
    ⟨none, .popeq (.bytes 16) (.cast .native (.ref "oldSupply"))⟩,
    ⟨none, .push Bool.false (.bytes 1) (.field 6)⟩,
    ⟨none, .push Bool.true (.bytes 16)
      (.cast .native (.cast (.uint uint128Max) addition))⟩,
    ⟨none, .insert 1⟩] = _
  simp only [evaluateOperations, unguarded, instantiate, before, slot]
  rw [evaluate, afterSum]
  by_cases fits : old + value ≤ uint128Max
  · have key : (NativeState.sized 1 (scalar 6)).Fits := by decide
    simp [fits, asNative ctx modulus _ fits, aligned, supplyOps, List.singleton, supply_fits, ho,
      key, NativeState.slotKey]
  · simp [fits]

/-- Relate a complete accepted artifact to the same concrete supply suffix
after all nine guards and every active operation in the preceding 54 rows.
The prefix itself is evaluated from this plan and this environment. -/
theorem checked_evaluation {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok plan)
    (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus)
    (old value : Nat)
    (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max) :
    evaluatePlan ctx env plan =
      if guardsPass ctx env plan && decide (old + value ≤ uint128Max) then
        (evaluateOperations ctx env (plan.operations.take 54)).map fun ops =>
          ops ++ (supplyOps (scalar old) (scalar (old + value))).map Concrete.scalar
      else none := by
  have tail := (checked_schedule checked decoded).2.1
  have splitOps := List.take_append_drop 54 plan.operations
  rw [tail] at splitOps
  unfold evaluatePlan
  conv => lhs; rw [← splitOps, evaluateOperations_append,
    evaluate_suffix ctx env modulus old value supply amount ho hv]
  cases guardsPass ctx env plan <;> by_cases fits : old + value ≤ uint128Max <;>
    cases evaluateOperations ctx env (plan.operations.take 54) <;> simp [modulus, guard, fits]

/-- A successful complete instantiation certifies every guard, rules out
supply overflow and fixes the suffix regardless of which activity guards fired. -/
theorem checked_suffix {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok plan)
    (ctx : EvalContext) (env : EvalEnv) (modulus : ctx.modulus = Field.modulus)
    (old value : Nat)
    (supply : env.lookup "oldSupply" = some (.uint uint128Max old))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (ho : old ≤ uint128Max) (hv : value ≤ uint128Max)
    {ops : List Concrete} (success : evaluatePlan ctx env plan = some ops) :
    (∀ term ∈ plan.guards, evaluate ctx env term = some (.bool Bool.true)) ∧
    old + value ≤ uint128Max ∧
    ∃ first, evaluateOperations ctx env (plan.operations.take 54) = some first ∧
      ops = first ++ (supplyOps (scalar old) (scalar (old + value))).map Concrete.scalar := by
  rw [checked_evaluation checked decoded ctx env modulus old value supply amount ho hv] at success
  split at success
  · rename_i passed
    simp [guardsPass] at passed
    obtain ⟨first, evaluated, rfl⟩ := Option.map_eq_some_iff.mp success
    exact ⟨passed.1, passed.2, first, evaluated, rfl⟩
  · contradiction


namespace Controls

/-- Exercise operand decoding with the affine identity as the sole admitted
point. No curve arithmetic or hash computation is needed for these checks. -/
private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected mint hash"
  jubjub := {pointValid := fun p =>
    if p = (0, 1) then .ok () else .error "unexpected mint point"}
}

private def account := List.range 32
private def u64 (n : Nat) := Value.uint (2 ^ 64 - 1) n

private def inputs (memos epochs : _root_.Bool) : EvalEnv :=
  [("recipient", .bytes 32 account), ("recipientPk", .jubjubPoint 0 1),
   ("previousC1X", .native 2), ("previousC1Y", .native 3),
   ("previousC2X", .native 4), ("previousC2Y", .native 5),
   ("epoch", u64 1), ("isInitialized", .bool Bool.true), ("registered", .bool Bool.true),
   ("recipientKey_x", .native 0), ("recipientKey_y", .native 1),
   ("previousPending_c1x", .native 2), ("previousPending_c1y", .native 3),
   ("previousPending_c2x", .native 4), ("previousPending_c2y", .native 5),
   ("memoListPresent", .bool memos), ("epochPresent", .bool epochs),
   ("actualEpoch", u64 1), ("result.memoX", .native 7), ("result.memoY", .native 8),
   ("result.memoAmount", .native 9), ("result.nextC1X", .native 10),
   ("result.nextC1Y", .native 11), ("result.nextC2X", .native 12), ("result.nextC2Y", .native 13),
   ("oldSupply", .uint uint128Max 14), ("value", .uint uint128Max 15)]

private def memberOps (slot : Nat) (present : _root_.Bool) : List Concrete :=
  [.scalar .dup, .indexPath slot Bool.false [], .pushBytes Bool.false account, .scalar .member,
   .scalar (.popeq (NativeState.boolean present))]

private def trace (memos epochs : _root_.Bool) : List Concrete :=
  [0, 1, 2, 3, 4, 5, 1].flatMap (fun n =>
    [Concrete.scalar (.push (NativeState.field (scalar n)) Bool.false),
     .scalar (.popeq (NativeState.field (scalar n)))]) ++
  [.scalar .dup, .scalar (.index 5 Bool.false), .scalar (.popeq (NativeState.boolean Bool.true))] ++
  memberOps 0 Bool.true ++
  [.scalar .dup, .indexPath 0 Bool.false [account], .popeqFields .jubjubKey [zero, one],
   .scalar .dup, .indexPath 2 Bool.false [account], .popeqFields .pending ([2, 3, 4, 5].map scalar)] ++
  memberOps 3 memos ++ (if memos then [] else [.listReset 3 [account]]) ++
  memberOps 4 epochs ++ (if epochs then [] else
    [.indexPath 4 Bool.true [], .pushBytes Bool.false account, .pushU64 Bool.true 0, .scalar (.insert 2)]) ++
  [.indexPath 4 Bool.true [account], .addImmediate 1, .scalar (.insert 2), .scalar .dup,
   .indexPath 4 Bool.false [account], .popeqU64 1,
   .listPushFront 3 [account] .memo ([7, 8, 9].map scalar), .indexPath 2 Bool.true [],
   .pushBytes Bool.false account, .pushFields Bool.true .pending ([10, 11, 12, 13].map scalar),
   .scalar (.insert 2)] ++
  (supplyOps (scalar 14) (scalar 29)).map Concrete.scalar

def exercise (plan : Plan) : IO Unit := do
  for memos in [Bool.true, Bool.false] do
    for epochs in [Bool.true, Bool.false] do
      unless evaluatePlan context (inputs memos epochs) plan = some (trace memos epochs) do
        throw (IO.userError s!"unexpected mint operations, memos={memos} epochs={epochs}")
  let invalid : EvalEnv := [
    ("isInitialized", .bool Bool.false), ("registered", .bool Bool.false),
    ("recipientKey_x", .native 1), ("recipientKey_y", .native 0),
    ("previousPending_c1x", .native 0), ("previousPending_c1y", .native 0),
    ("previousPending_c2x", .native 0), ("previousPending_c2y", .native 0),
    ("actualEpoch", u64 2), ("epoch", .uint uint128Max 1), ("memoListPresent", .native 0),
    ("epochPresent", .native 1), ("recipient", .bytes 32 [1]),
    ("recipient", .bytes 32 (List.replicate 32 256)), ("recipientPk", .jubjubPoint 0 2),
    ("result.memoX", .native Field.modulus), ("result.nextC2Y", .bool Bool.false),
    ("value", .uint uint128Max uint128Max), ("oldSupply", .uint uint128Max (uint128Max + 1))]
  for binding in invalid do
    if (evaluatePlan context (binding :: inputs Bool.false Bool.false) plan).isSome then
      throw (IO.userError s!"mint accepted invalid {binding.1}")

end Controls

def run (impactPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile impactPath).data.toList
  let plan ← IO.ofExcept ((ArtifactBytes.parse bytes).bind decode)
  unless check bytes do throw (IO.userError "mint execution requires the complete plan")
  Controls.exercise plan

end OpenZeppelinPort.ConfidentialTokenMintImpactExecution
