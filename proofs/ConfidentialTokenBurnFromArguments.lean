import proofs.ConfidentialTokenBurnFromRegistrationGroups

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Arguments

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open NativeEscrow (start KeyAgreement)
open Registration (imm keyWords)

def point (name x y : String) : List (Term × String × String) :=
  [(.coordinate 0 (.ref name), "%input_" ++ name ++ "_x", x),
   (.coordinate 1 (.ref name), "%input_" ++ name ++ "_y", y)]

def coordinates :=
  point "ownerPk" "%v1" "%v2" ++ point "spenderC1" "%v4" "%v5" ++
  point "spenderC2" "%v7" "%v8" ++ point "ownerC1" "%v10" "%v11" ++
  point "ownerC2" "%v13" "%v14"

def arguments := coordinates ++
  [(.cast .native (.ref "spendEpoch"), SpendEpoch.requested, SpendEpoch.requested)]

def keyPlan (name : String) : List Scheduled :=
  [plain (.push Bool.false .bytes32 (.ref name)), plain (.popeq .bytes32 (.ref name))]

def fieldPlan (item : Term × String × String) : List Scheduled :=
  [plain (.push Bool.false .field item.1), plain (.popeq .field item.1)]

def schedule := keyPlan "fromAddress" ++ keyPlan "spenderId" ++ arguments.flatMap fieldPlan

def keyOps (bs : List Nat) : List Concrete := [.pushBytes Bool.false bs, .popeqBytes bs]

def echo (value : Scalar) : List Concrete :=
  [.scalar (.push (NativeState.field value) Bool.false), .scalar (.popeq (NativeState.field value))]

def values (w : Assignment) := arguments.map fun item => w item.2.1

def ops (owner spender : List Nat) (w : Assignment) :=
  keyOps owner ++ keyOps spender ++ (values w).flatMap echo

def trace (reads : List Cell) (owner spender : List Nat) (w : Assignment) :=
  reads ++ [.bytes32 owner, .bytes32 spender] ++
    (values w).map (fun v => Cell.scalar (NativeState.field v))

private theorem echoes (vs : List Scalar) (xs : Ledger) (reads : List Cell) :
    (vs.flatMap echo).foldlM applyOp (start xs reads) =
      some (start xs (reads ++ vs.map (fun v => Cell.scalar (NativeState.field v)))) := by
  induction vs generalizing reads with
  | nil => simp
  | cons v vs ih =>
    have single : (echo v).foldlM applyOp (start xs reads) =
        some (start xs (reads ++ [.scalar (NativeState.field v)])) := by
      simp [echo, start, applyOp, expand, step, guard]
    rw [List.flatMap_cons, List.foldlM_append, single, Option.bind_eq_bind,
      Option.bind_some, ih]
    simp

theorem run (owner spender : List Nat) (w : Assignment) (xs : Ledger) (reads : List Cell) :
    (ops owner spender w).foldlM applyOp (start xs reads) =
      some (start xs (trace reads owner spender w)) := by
  have pair : (keyOps owner ++ keyOps spender).foldlM applyOp (start xs reads) =
      some (start xs (reads ++ [.bytes32 owner, .bytes32 spender])) := by
    simp [keyOps, start, applyOp, expand, step, guard]
  rw [ops, List.foldlM_append, pair, Option.bind_eq_bind, Option.bind_some, echoes]
  rfl

def emit (words : List Operand) : List Instruction :=
  [.impact (imm 1) ([imm 16, imm 1] ++ words), .impact (imm 1) (imm 12 :: words)]

def fragment : Program :=
  ⟨(coordinates.map fun item =>
     Instruction.equal (.reference item.2.1) (.reference item.2.2)) ++
   emit (keyWords "fromAddress") ++ emit (keyWords "spenderId") ++
   (arguments.flatMap fun item =>
     emit [imm 1, imm (Field.modulus - 2), .reference item.2.2]), 0, Bool.false⟩

variable {hash : Hash} {w : Assignment} {observed : List (List Scalar)}
  {owner spender : List Nat} {ctx : EvalContext} {env : EvalEnv}

theorem coordinate_agreement (checks : Streams.Checks hash fragment w observed) :
    values w = arguments.map (fun item => w item.2.2) := by
  apply List.map_congr_left
  intro item inside
  rcases List.mem_append.mp inside with h | h
  · exact checks.rows (.equal (.reference item.2.1) (.reference item.2.2))
      (by
        unfold fragment
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map_of_mem h)
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem groups (checks : Streams.Checks hash fragment w observed)
    (ownerWire : KeyAgreement w "fromAddress" owner)
    (spenderWire : KeyAgreement w "spenderId" spender) :
    (ops owner spender w).flatMap concreteGroups = observed := by
  obtain ⟨oh, ol⟩ := ownerWire
  obtain ⟨sh, sl⟩ := spenderWire
  change w "%input__noctium_bytes32_fromAddress_high" = _ at oh
  change w "%input__noctium_bytes32_fromAddress_low31" = _ at ol
  change w "%input__noctium_bytes32_spenderId_high" = _ at sh
  change w "%input__noctium_bytes32_spenderId_low31" = _ at sl
  rw [ops, coordinate_agreement checks, ← checks.transcript]
  simp only [keyOps, List.cons_append, List.nil_append, List.flatMap_cons, concreteGroups,
    ConfidentialTokenMintImpactGroups.push, ConfidentialTokenMintImpactGroups.bytesFields,
    ← oh, ← ol, ← sh, ← sl]
  rfl

def Agrees (ctx : EvalContext) (env : EvalEnv) (w : Assignment) : Prop :=
  ∀ item ∈ arguments, evaluate ctx env item.1 = some (.native (w item.2.1).val)

private theorem field_eval (items : List (Term × String × String))
    (agree : ∀ item ∈ items, evaluate ctx env item.1 = some (.native (w item.2.1).val)) :
    evaluateOperations ctx env (items.flatMap fieldPlan) =
      some ((items.map fun item => w item.2.1).flatMap echo) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    have atHead := agree item (by simp)
    have rest := ih (fun t h => agree t (by simp [h]))
    have canonical : scalar (w item.2.1).val = w item.2.1 := Fin.ext (Nat.mod_eq_of_lt (w item.2.1).isLt)
    simp [fieldPlan, plain, evaluateOperations, evaluateScheduled, instantiate,
      atHead, aligned, canonical, echo, rest]

theorem evaluate_args (fromAt : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderAt : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (agree : Agrees ctx env w) :
    evaluateOperations ctx env schedule = some (ops owner spender w) := by
  have fieldsAt := field_eval (w := w) arguments agree
  simp [schedule, keyPlan, plain, evaluateOperations, evaluateScheduled, instantiate,
    fromAt, spenderAt, aligned, fieldsAt, ops, values, keyOps]

def checkProjection (body plan : Array Lean.Json) : Except String Unit := do
  unless body.size == 669 && plan.size == 93 do throw "unexpected burnFrom size"
  let eqs := [14, 20, 26, 32, 38].flatMap fun i => (body.extract i (i + 2)).toList
  let expected ← NativeRelationJson.arrayField (NativeRelationJson.encode fragment) "instructions"
  unless eqs.toArray ++ body.extract 557 583 == expected do throw "burnFrom argument wires differ"
  let decoded ← (plan.extract 0 26).toList.mapM decodeOperation
  unless decoded == schedule do throw "burnFrom argument operations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom."
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "zkir")))
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "impact.json")))
  let body ← IO.ofExcept (NativeRelationJson.arrayField relation "instructions")
  let plan ← IO.ofExcept (NativeRelationJson.arrayField impact "operations")
  IO.ofExcept (checkProjection body plan)
  let reject := fun (label : String) rows ops => do
    if (checkProjection rows ops).isOk then
      throw (IO.userError s!"accepted modified argument echo: {label}")
  reject "owner coordinate" (body.set! 14 (body[14]!.setObjVal! "b" (.str "%v2"))) plan
  reject "swapped owners" (body.swapIfInBounds 557 559) plan
  reject "counter read" (body.set! 582 body[580]!) plan
  reject "stored key" body (plan.set! 0 (plan[0]!.setObjVal! "storage" (.bool Bool.true)))
  reject "different ciphertext" body (plan.swapIfInBounds 8 12)
  reject "wrong coordinate" body (plan.swapIfInBounds 5 7)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Arguments
