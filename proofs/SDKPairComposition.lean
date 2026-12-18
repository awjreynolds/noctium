import proofs.SDKPairArgumentsOperation

/-! A source claim inspection boundary. The reference evaluator rejects
cross-contract execution. Evaluate its caller circuit, read and three claim
operands, then compare the full transient hash input to a successful callee. -/
namespace Noctium.SDKPairComposition

open SDKPairArgumentsVerification

abbrev Opening := Fin Field.modulus

structure Forward where
  opening : Opening
  request : Pair
  expected : Fin 256

def Forward.env (f : Forward) : EvalEnv :=
  [("opening", .native f.opening.val), ("requestAmount", .uint 255 f.request.amount.val),
   ("requestOkay", .bool f.request.okay), ("expected", .uint 255 f.expected.val)]

def Forward.fields (f : Forward) : List Nat :=
  [f.opening.val, f.request.amount.val, f.request.okay.toNat, f.expected.val]

def caller := TypedWitness.PairCaller.entrypoints[0]

def routeState (route : List Nat) : LedgerState :=
  {cells := [("route", .bytes 32 route)]}

def routed (f : Forward) (route : List Nat) : EvalEnv :=
  ("target", .bytes 32 route) :: f.env

def Address (route : List Nat) : Prop :=
  route.length = 32 ∧ ∀ byte ∈ route, byte ≤ 255

theorem caller_layout :
    TypedWitness.PairCaller.name = "TypedWitness.PairCaller" ∧
    caller.name = "forward" ∧ caller.effectGuards = [none, none] ∧
    caller.effects.length = 2 ∧ caller.returns = [] ∧
    caller.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("opening", .native, .«private»), ("requestAmount", .uint 255, .«private»),
       ("requestOkay", .bool, .«private»), ("expected", .uint 255, .«private»)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem byte (x : Fin 256) : x.val ≤ 255 := Nat.le_of_lt_succ x.isLt
private theorem below (x : Fin 256) : x.val < Field.modulus :=
  Nat.lt_trans x.isLt (by decide)
private theorem flagBelow (b : _root_.Bool) : b.toNat < Field.modulus := by cases b <;> decide

theorem caller_run (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (f : Forward) :
    caller.circuit.run ctx f.env = .ok [] := by
  have validated : caller.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  have distinct : uniqueNames (f.env.map Prod.fst) = Bool.true := by rfl
  unfold Circuit.run
  rw [validated, distinct]
  with_unfolding_all
    simp! [caller, TypedWitness.PairCaller, TypedWitness.pairClaimInputs, Forward.env,
      List.forIn_cons, Expr.eval, Value.as, Value.pack, canonical_eq, List.lookup, modulus, Except.pure,
      Except.bind, Bind.bind, Pure.pure, show 255 ≤ ScalarPolicy.maxUint by decide, byte, below,
      f.opening.isLt, runConstraints]

theorem route_read (ctx : EvalContext) (f : Forward) (route : List Nat) (ok : Address route) :
    runEffectWithEnv ctx caller.effects[0] f.env (routeState route) =
      .ok (routed f route, routeState route) := by
  with_unfolding_all
    simp! [caller, TypedWitness.PairCaller, runEffectWithEnv, routeState, routed, Value.as,
      Value.pack, canonical_eq, ok.1, ok.2, List.lookup, Except.pure, Except.bind, Bind.bind, Pure.pure]
  rw [ite_eq_left ok.2]
  simp [ok.1, show ¬ ∃ x ∈ route, 255 < x from fun ⟨x, h, bad⟩ => Nat.not_lt_of_ge (ok.2 x h) bad]

/-- Inspect the actual claim operands, without dispatching a foreign call. -/
def inspect (ctx : EvalContext) (env : EvalEnv) : Effect → Except String (List Nat × List Nat × Nat)
  | .claimContractCall target op hash => do
    pure (← target.eval ctx env, ← op.eval ctx env, ← hash.eval ctx env)
  | _ => .error "expected a call claim"

def operation : List Nat :=
  [16, 216, 168, 129, 43, 149, 139, 92, 182, 37, 166, 93, 162, 171, 66, 107,
   105, 165, 200, 250, 137, 61, 220, 27, 95, 176, 221, 248, 42, 0, 215, 138]

def claim (ctx : EvalContext) (target op fields : List Nat) :
    Except String (List Nat × List Nat × Nat) := do
  let digest ← ctx.transientHash fields
  if digest ≥ ctx.modulus then throw "transient_hash oracle returned noncanonical value"
  pure (target, op, digest)

theorem inspect_caller (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route : List Nat) (ok : Address route) :
    inspect ctx (routed f route) caller.effects[1] = claim ctx route operation f.fields := by
  with_unfolding_all
    simp! [caller, TypedWitness.PairCaller, inspect, routed, Forward.env, Forward.fields, claim,
      Expr.eval, Expr.nativeCallFields, List.forIn_cons, Value.as, Value.pack, canonical_eq, List.lookup,
      modulus, Except.pure, Except.bind, Bind.bind, Pure.pure, show 255 ≤ ScalarPolicy.maxUint by decide,
      byte, below, flagBelow, f.opening.isLt, ok.1]
  rw [ite_eq_left ok.2]
  have small (x : Fin 256) : ¬ 255 < x.val := Nat.not_lt_of_ge (byte x)
  have smallField (x : Fin 256) : ¬ Field.modulus ≤ x.val := Nat.not_le_of_lt (below x)
  simp [ok.1, show ¬ ∃ x ∈ route, 255 < x from fun ⟨x, h, bad⟩ => Nat.not_lt_of_ge (ok.2 x h) bad,
    show ¬ Types.maxCryptoOperands < 4 by decide, Nat.not_le_of_lt f.opening.isLt, small, smallField,
    show (if f.request.okay = Bool.true then 1 else 0) = f.request.okay.toNat by cases f.request.okay <;> rfl,
    Nat.not_le_of_lt (flagBelow f.request.okay), below, flagBelow, Except.bind]
  cases ctx.transientHash [f.opening.val, f.request.amount.val, f.request.okay.toNat, f.expected.val]
  · rfl
  · rename_i n
    by_cases h : Field.modulus ≤ n <;> simp [h, operation] <;> rfl

/-- Universal oracle comparison checks equality of the exact input vector.
It does not infer equal preimages from equality of two cryptographic digests. -/
def Targets (ctx : EvalContext) (f : Forward) (route target op fields : List Nat) : Prop :=
  caller.circuit.run ctx f.env = .ok [] ∧
  runEffectWithEnv ctx caller.effects[0] f.env (routeState route) =
    .ok (routed f route, routeState route) ∧
  ∀ hash : List Nat → Except String Nat,
    inspect {ctx with transientHash := hash} (routed f route) caller.effects[1] =
      claim {ctx with transientHash := hash} target op fields

theorem targets_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route target op fields : List Nat) (ok : Address route) :
    Targets ctx f route target op fields ↔
      route = target ∧ operation = op ∧ f.fields = fields := by
  constructor
  · rintro ⟨_, _, allHashes⟩
    let distinguish : List Nat → Except String Nat := fun xs =>
      if xs = f.fields then .ok 0 else .error "different input"
    have step := allHashes distinguish
    rw [inspect_caller {ctx with transientHash := distinguish} modulus f route ok] at step
    by_cases h : fields = f.fields
    · subst fields
      simp [claim, distinguish, modulus, show ¬ Field.modulus ≤ 0 by decide,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at step
      exact ⟨step.1, step.2, rfl⟩
    · simp [claim, distinguish, modulus, show ¬ Field.modulus ≤ 0 by decide,
        Bind.bind, Except.bind, Pure.pure, Except.pure, h] at step
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨caller_run ctx modulus f, route_read ctx f route ok,
      fun hash => inspect_caller {ctx with transientHash := hash} modulus f route ok⟩


/-- Take the declared argument slots and returned value from the successful
callee. The reply pair is not an argument and the Boolean reply is not a return. -/
def calleeFields (opening : Opening) (env out : EvalEnv) : Option (List Nat) := do
  let some [("request.amount", .native amount), ("request.okay", .native flag)] :=
    selectedArguments env | none
  let some [("amount", .uint 255 returned)] := subject.entry.returns.mapM (fun o => do
    pure (o.name, ← out.lookup o.name)) | none
  pure [opening.val, amount, flag, returned]

theorem callee_fields (opening : Opening) (r : Request) :
    calleeFields opening r.env (result r.expected) =
      some [opening.val, r.request.amount.val, r.request.okay.toNat, r.expected.val] := rfl

theorem fields_iff (f : Forward) (opening : Opening) (r : Request) :
    calleeFields opening r.env (result r.expected) = some f.fields ↔
      f.opening = opening ∧ f.request = r.request ∧ f.expected = r.expected := by
  rw [callee_fields]
  obtain ⟨a, ⟨b, c⟩, d⟩ := f
  obtain ⟨e, ⟨g, h⟩, _⟩ := r
  cases c <;> cases h <;> simp [Forward.fields, Fin.ext_iff, eq_comm]

/-- The destination belongs to the surrounding dispatch. A successful
callee alone does not establish a match to the caller. -/
def Composed (ctx : EvalContext) (f : Forward) (route target : List Nat)
    (opening : Opening) (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) : Prop :=
  subject.entry.run ctx r.env (ledger old) = .ok (out, after) ∧
  ∃ fields, calleeFields opening r.env out = some fields ∧
    Targets ctx f route target (EntryPointHash.hash subject.entry.name) fields

theorem composed_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route target : List Nat) (ok : Address route)
    (opening : Opening) (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    Composed ctx f route target opening r old out after ↔
      route = target ∧ operation = EntryPointHash.hash subject.entry.name ∧
      f.opening = opening ∧ f.request = r.request ∧ f.expected = r.expected ∧
      r.valid ∧ out = result r.expected ∧ after = ledger r.expected := by
  unfold Composed
  rw [accepted ctx modulus r old out after]
  constructor
  · rintro ⟨⟨valid, rfl, rfl⟩, fields, args, matched⟩
    obtain ⟨destination, op, rfl⟩ := (targets_iff ctx modulus f route target _ fields ok).mp matched
    obtain ⟨same, request, expected⟩ := (fields_iff f opening r).mp args
    exact ⟨destination, op, same, request, expected, valid, rfl, rfl⟩
  · rintro ⟨destination, op, same, request, expected, valid, rfl, rfl⟩
    exact ⟨⟨valid, rfl, rfl⟩, f.fields, (fields_iff f opening r).mpr ⟨same, request, expected⟩,
      (targets_iff ctx modulus f route target _ f.fields ok).mpr ⟨destination, op, rfl⟩⟩

/-- An actual successful claim inspection needs a canonical hash result.
Matching preimages alone does not promise an available oracle. -/
theorem composed_emits {ctx : EvalContext} (modulus : ctx.modulus = Field.modulus)
    {f : Forward} {route target : List Nat} {opening : Opening} {r : Request}
    {old : Fin 256} {out : EvalEnv} {after : LedgerState}
    (composed : Composed ctx f route target opening r old out after)
    {fields : List Nat} (args : calleeFields opening r.env out = some fields)
    (digest : Fin Field.modulus) (hashed : ctx.transientHash fields = .ok digest.val) :
    inspect ctx (routed f route) caller.effects[1] =
      .ok (target, EntryPointHash.hash subject.entry.name, digest.val) := by
  obtain ⟨_, other, selected, _, _, allHashes⟩ := composed
  obtain rfl := Option.some.inj (selected.symm.trans args)
  have step : inspect ctx (routed f route) caller.effects[1] =
      claim ctx target (EntryPointHash.hash subject.entry.name) other := allHashes ctx.transientHash
  rw [step]
  simp [claim, hashed, modulus, Nat.not_le_of_lt digest.isLt, Bind.bind, Except.bind, Pure.pure, Except.pure]

open Lean Verification NativeRelation SDKPairArgumentsImpact

def payload (opening : Opening) (header returns : List Scalar) : List Nat :=
  opening.val :: (header ++ returns).map Fin.val

/-- The decoded callee fixes the argument count and the returned scalar.
With this split, matching the caller's full input determines the header. -/
theorem payload_iff (f : Forward) (opening : Opening) (expected : Fin 256)
    (answer : Pair) (a b : Scalar) :
    f.fields = payload opening [a, b] [embed expected] ↔
      f.opening = opening ∧ HeaderMatches ⟨expected, f.request, answer⟩ [a, b] ∧
      f.expected = expected := by
  rw [header_iff]
  cases h : f.request.okay <;>
    simp [Forward.fields, payload, committedFields, h, bit, zero, one, embed, Fin.ext_iff, and_assoc, eq_comm]

/-- Source caller to decoded callee. The request comes from the caller.
Neither the raw header nor the return is assumed to match the request or the
expected amount. This theorem does not verify the caller's native circuit. -/
theorem native_composed_iff (raw call : Json) (matched : Matches raw)
    (checked : SDKPairArgumentsRelation.checked call = Bool.true) (hash : Hash)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (f : Forward) (route target : List Nat) (ok : Address route)
    (opening : Opening) (expected : Fin 256) (answer : Pair)
    (old given proposed : Fin 256) (header returns : List Scalar) (after : NativeState.Machine) :
    let r : Request := ⟨expected, f.request, answer⟩
    Targets ctx f route target (EntryPointHash.hash subject.entry.name) (payload opening header returns) ∧
      Accepted raw call hash (embed expected) (embed old) (embed given) (embed proposed)
        header (privateFields r) returns after ↔
      Composed ctx f route target opening r old (result expected) (ledger expected) ∧
      header = committedFields r ∧ returns = [embed expected] ∧
      given = expected ∧ proposed = expected ∧ after = successor (embed expected) := by
  intro r
  rw [targets_iff ctx modulus f route target _ _ ok, composed_iff ctx modulus f route target ok]
  constructor
  · rintro ⟨⟨destination, op, fields⟩, native⟩
    obtain ⟨_, ⟨a, b, _, _, rfl⟩, _, rfl, _⟩ :=
      (accepted_iff raw call matched checked hash _ _ _ _ _ _ _ _
        (Nat.le_of_lt_succ given.isLt) (Nat.le_of_lt_succ proposed.isLt)).mp native
    obtain ⟨same, aligned, returned⟩ := (payload_iff f opening expected answer a b).mp fields
    obtain ⟨args, valid, ret, supplied, written, finalState⟩ :=
      (native_iff raw call matched checked hash r old given proposed _ _ after).mp ⟨aligned, native⟩
    exact ⟨⟨destination, op, same, rfl, returned, valid, rfl, rfl⟩,
      args, ret, supplied, written, finalState⟩
  · rintro ⟨⟨destination, op, same, _, returned, valid, _, _⟩, rfl, rfl, supplied, written, rfl⟩
    subst given proposed
    obtain ⟨aligned, native⟩ :=
      (native_iff raw call matched checked hash r old expected expected
        (committedFields r) [embed expected] (successor (embed expected))).mpr
        ⟨rfl, valid, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨destination, op, (payload_iff f opening expected answer _ _).mpr
      ⟨same, aligned, returned⟩⟩, native⟩

end Noctium.SDKPairComposition
