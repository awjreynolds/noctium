import proofs.ConfidentialTokenMintImpactExecution
import proofs.ConfidentialTokenMintNativeMeaning

/-! Project the concrete mint instructions to the circuit's padded public
groups. A false activity guard reserves the native widths of every instruction
in the omitted macro. No field or opcode is obtained from the ZKIR rows. -/
namespace OpenZeppelinPort.ConfidentialTokenMintImpactGroups

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintImpactPlan ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintNativeMeaning (Witness Satisfies impactFields)
open ConfidentialTokenMintRelation (MintProgram)

abbrev Groups := List (List Scalar)

/-- Native FAB serializes the high byte first, then the low 31 bytes as one
little-endian field. The operand evaluator already checked length and bytes. -/
private def bytesFields (bs : List Nat) : List Scalar :=
  [one, scalar 32, scalar (NativeRelationJson.littleEndianValue (bs.drop 31)),
   scalar (NativeRelationJson.littleEndianValue (bs.take 31))]

private def indexFields (slot : Nat) (path : _root_.Bool) (keys : List (List Nat)) : List Scalar :=
  scalar ((if path then 0x70 else 0x50) + keys.length) ::
    (NativeState.field (scalar slot)).fields ++ keys.flatMap bytesFields

private def recordFields (values : List Scalar) : List Scalar :=
  scalar values.length :: List.replicate values.length (scalar (Field.modulus - 2)) ++ values

private def push (storage : _root_.Bool) (fields : List Scalar) : List Scalar :=
  scalar (if storage then 0x11 else 0x10) :: one :: fields

private def emptyList : List Scalar :=
  [0x11, 51, 0, 0, 1, 1, 8, 0].map scalar

/-- Expand each concrete instruction into elementary transcript groups. In
particular, front insertion updates the length, links the tail and installs
the new node. The last insert traverses the saved path back to the root. -/
def concreteGroups : Concrete → Groups
  | .scalar op => [op.fields]
  | .indexPath slot path keys => [indexFields slot path keys]
  | .pushBytes storage bs => [push storage (bytesFields bs)]
  | .popeqBytes bs => [scalar 0x0c :: bytesFields bs]
  | .pushU64 storage n => [push storage [one, scalar 8, scalar n]]
  | .popeqU64 n => [[scalar 0x0c, one, scalar 8, scalar n]]
  | .pushFields storage _ values => [push storage (recordFields values)]
  | .popeqFields _ values => [scalar 0x0c :: recordFields values]
  | .addImmediate amount => [[scalar 0x0e, scalar amount]]
  | .listReset slot keys =>
    match keys.getLast? with
    | none => [push Bool.false (NativeState.field (scalar slot)).fields, emptyList, [scalar 0x91]]
    | some last =>
      [indexFields slot Bool.true keys.dropLast, push Bool.false (bytesFields last), emptyList,
       [scalar (0x91 + keys.length)]]
  | .listPushFront slot keys _ values =>
    let swap := [scalar 0x40]
    let keyCell := fun n => push Bool.false [one, one, scalar n]
    [indexFields slot Bool.true keys, [scalar 0x30], [scalar 0x50, one, one, scalar 2],
     [scalar 0x0e, one], [scalar 0x11, scalar 51, one] ++ recordFields values ++ [zero, zero],
     swap, keyCell 2, swap, [scalar 0x91], swap, keyCell 1, swap, [scalar (0x92 + keys.length)]]

/-- Static widths depend on the typed operand layouts, never on the value of
a skipped operand. Bytes32 keys occupy four fields, including their tags. -/
def widths : Operation → List Nat
  | .dup | .member | .insert _ => [1]
  | .index .. => [4]
  | .indexPath _ _ keys => [4 + 4 * keys.length]
  | .push _ alignment _ => [if alignment = .bytes32 then 6 else 5]
  | .popeq alignment _ => [if alignment = .bytes32 then 5 else 4]
  | .pushFields _ kind _ => [3 + 2 * kind.fields.length]
  | .popeqFields kind _ => [2 + 2 * kind.fields.length]
  | .addImmediate _ => [2]
  | .listReset _ [] => [5, 8, 1]
  | .listReset _ keys => [4 * keys.length, 6, 8, 1]
  | .listPushFront _ keys kind _ =>
    [4 + 4 * keys.length, 1, 4, 2, 6 + 2 * kind.fields.length, 1, 5, 1, 1, 1, 5, 1, 1]

def planWidths (plan : Plan) := plan.operations.flatMap fun row => widths row.operation

private def padded (item : Scheduled) (ops : List Concrete) : Groups :=
  if ops.isEmpty then (widths item.operation).map (List.replicate · zero)
  else ops.flatMap concreteGroups

def projectRows (ctx : EvalContext) (env : EvalEnv) :
    List Scheduled → Option (List Concrete × Groups)
  | [] => some ([], [])
  | item :: rest => do
    let ops ← evaluateScheduled ctx env item
    let (more, groups) ← projectRows ctx env rest
    return (ops ++ more, padded item ops ++ groups)

/-- Supply the exact active operations to the ledger machine and the padded
public statement to the relation checker. Preserve group boundaries. -/
def project (ctx : EvalContext) (env : EvalEnv) (plan : Plan) :
    Option (List Concrete × Groups) := do
  guard (ctx.modulus == Field.modulus)
  guard (guardsPass ctx env plan)
  let (ops, groups) ← projectRows ctx env plan.operations
  guard (groups.map List.length == planWidths plan)
  return (ops, groups)

private theorem rows_operations (ctx : EvalContext) (env : EvalEnv)
    (items : List Scheduled) :
    (projectRows ctx env items).map Prod.fst = evaluateOperations ctx env items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [projectRows, evaluateOperations, ← ih]
    cases evaluateScheduled ctx env item <;> cases projectRows ctx env rest <;> simp

variable {ctx : EvalContext} {env : EvalEnv} {plan : Plan}
  {ops : List Concrete} {groups : Groups}

private theorem projected (success : project ctx env plan = some (ops, groups)) :
    ctx.modulus = Field.modulus ∧ guardsPass ctx env plan = Bool.true ∧
      projectRows ctx env plan.operations = some (ops, groups) ∧
      groups.map List.length = planWidths plan := by
  by_cases modulus : ctx.modulus = Field.modulus
  · by_cases guards : guardsPass ctx env plan = Bool.true
    · cases rows : projectRows ctx env plan.operations with
      | none => simp [project, guard, modulus, guards, rows] at success
      | some pair =>
        obtain ⟨active, paddedGroups⟩ := pair
        by_cases shape : paddedGroups.map List.length = planWidths plan
        · simp [project, guard, modulus, guards, rows, shape] at success
          obtain ⟨rfl, rfl⟩ := success
          exact ⟨modulus, guards, rfl, shape⟩
        · simp [project, guard, modulus, guards, rows, shape] at success; contradiction
    · simp [project, guard, modulus, guards] at success; contradiction
  · simp [project, guard, modulus] at success; contradiction

theorem project_operations (success : project ctx env plan = some (ops, groups)) :
    evaluatePlan ctx env plan = some ops := by
  obtain ⟨modulus, guards, rows, _⟩ := projected success
  simp [evaluatePlan, modulus, guards, guard, ← rows_operations, rows]

/-- The checked byte schedule always requires 75 groups. The full vector of
individual widths, including all inactive groups, is fixed by the syntax. -/
theorem checked_shape {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok plan)
    (success : project ctx env plan = some (ops, groups)) :
    groups.map List.length = planWidths expected ∧ groups.length = 75 := by
  rw [(check_sound checked).2] at decoded
  cases decoded
  have shape := (projected success).2.2.2
  refine ⟨shape, ?_⟩
  rw [← List.length_map (f := List.length), shape]
  rfl

/-- The group argument accepted by the native relation is exactly the
observed padded projection of the same operations the ledger machine takes. -/
theorem checked_agreement {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok plan)
    (success : project ctx env plan = some (ops, groups))
    {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams}
    (sat : Satisfies ctx hash p w args streams groups) :
    evaluatePlan ctx env plan = some ops ∧
      p.rows.filterMap (impactFields w.native) = groups ∧
      groups.map List.length = planWidths expected ∧ groups.length = 75 :=
  ⟨project_operations success, sat.impacts, checked_shape checked decoded success⟩

/-- A step either reserves all its zero fields or emits exactly the fields
of its instantiated instruction. Both lists stay in the same source order. -/
inductive Trace (ctx : EvalContext) (env : EvalEnv) :
    List Scheduled → List Concrete → Groups → Prop where
  | nil : Trace ctx env [] [] []
  | skip {item rest ops groups}
      (inactive : evaluateScheduled ctx env item = some [])
      (tail : Trace ctx env rest ops groups) :
      Trace ctx env (item :: rest) ops
        ((widths item.operation).map (List.replicate · zero) ++ groups)
  | active {item rest op ops groups}
      (evaluated : evaluateScheduled ctx env item = some [op])
      (tail : Trace ctx env rest ops groups) :
      Trace ctx env (item :: rest) (op :: ops) (concreteGroups op ++ groups)

private theorem scheduled_shape {item : Scheduled} {result : List Concrete}
    (evaluated : evaluateScheduled ctx env item = some result) :
    result = [] ∨ ∃ op, result = [op] := by
  unfold evaluateScheduled at evaluated
  split at evaluated
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at evaluated
    repeat' first
      | split at evaluated
      | obtain ⟨_, _, evaluated⟩ := evaluated
      | rw [Option.bind_eq_some_iff] at evaluated
      | contradiction
      | cases evaluated
  all_goals simp

private theorem rows_trace {items : List Scheduled}
    (success : projectRows ctx env items = some (ops, groups)) :
    Trace ctx env items ops groups := by
  induction items generalizing ops groups with
  | nil =>
    simp [projectRows] at success
    obtain ⟨rfl, rfl⟩ := success
    exact .nil
  | cons item rest ih =>
    rw [projectRows] at success
    cases e : evaluateScheduled ctx env item with
    | none => rw [e] at success; contradiction
    | some head =>
      cases r : projectRows ctx env rest with
      | none => rw [e, r] at success; contradiction
      | some pair =>
        obtain ⟨more, tail⟩ := pair
        simp [e, r] at success
        obtain ⟨rfl, rfl⟩ := success
        rcases scheduled_shape e with rfl | ⟨op, rfl⟩
        · exact .skip e (ih r)
        · simpa [padded] using Trace.active e (ih r)

theorem project_trace (success : project ctx env plan = some (ops, groups)) :
    Trace ctx env plan.operations ops groups :=
  rows_trace (projected success).2.2.1

private def zeros (sizes : List Nat) : Groups := sizes.map (List.replicate · zero)

/-- Check both omitted macros in the cap projection. Then vary only the two
activity flags and the recipient for operand-level controls, independently
of ledger and circuit satisfiability. The synthetic key has distinct high and
low chunks, with nonzero low bytes in both positions. -/
def exercise (ctx : EvalContext) (env : EvalEnv) (plan : Plan) (groups : Groups) : IO Unit := do
  let memoZeros := zeros [4, 6, 8, 1]
  let epochZeros := zeros [4, 6, 5, 1]
  unless (groups.drop 33).take 4 == memoZeros && (groups.drop 42).take 4 == epochZeros do
    throw (IO.userError "mint cap activity padding changed")
  let key := [1, 2] ++ List.replicate 29 0 ++ [3]
  let keyPush := [16, 1, 1, 32, 3, 513].map scalar
  let index := fun slot => [scalar 112, one, scalar (Field.modulus - 2), scalar slot]
  let resetFields := [index 3, keyPush, [17, 51, 0, 0, 1, 1, 8, 0].map scalar, [scalar 146]]
  let initFields := [index 4, keyPush, [17, 1, 1, 8, 0].map scalar, [scalar 146]]
  for memos in [Bool.true, Bool.false] do
    for epochs in [Bool.true, Bool.false] do
      let varied := ("memoListPresent", Value.bool memos) :: ("epochPresent", Value.bool epochs) ::
        ("recipient", Value.bytes 32 key) :: env
      let some (ops, fields) := project ctx varied plan
        | throw (IO.userError "mint group activity projection failed")
      let count := 55 + (if memos then 0 else 1) + (if epochs then 0 else 4)
      unless ops.length == count && fields.map List.length == groups.map List.length &&
          (fields.drop 33).take 4 == (if memos then memoZeros else resetFields) &&
          (fields.drop 42).take 4 == (if epochs then epochZeros else initFields) &&
          fields[19]? == some keyPush && (fields.drop 69) == groups.drop 69 do
        throw (IO.userError "mint macro fields, widths or suffix changed")
  let unavailable : Operation := .listReset 3 [.ref "unboundKey"]
  unless projectRows ctx env [⟨some (.bool Bool.false), unavailable⟩] = some ([], memoZeros) do
    throw (IO.userError "mint skipped reset did not preserve its zero fields")
  if (projectRows ctx env [⟨some (.bool Bool.true), unavailable⟩]).isSome then
    throw (IO.userError "mint groups accepted a missing active operand")
  if (projectRows ctx env [⟨some (.field 0), .dup⟩]).isSome then
    throw (IO.userError "mint groups accepted a non-Boolean guard")

end OpenZeppelinPort.ConfidentialTokenMintImpactGroups
