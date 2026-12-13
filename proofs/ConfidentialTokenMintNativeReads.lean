import proofs.ConfidentialTokenMintNativeMeaning
import proofs.ConfidentialTokenMintImpactPlan

namespace OpenZeppelinPort.ConfidentialTokenMintNativeReads

open Lean Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintNativeSupply (supplyCall)
open ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintRelation (MintProgram Row)
open ConfidentialTokenMintImpactPlan (Read Plan expected)

/-! The Impact plan contains fifteen reads. Record reads occupy one field per
component on the public input tape. The first two fields expose the coordinates
of the same point used in Impact operands. The call header is a separate tape.
No result binding supplied by the caller shadows a call or read binding. -/

def fields (reads : List Read) : List (String × Ty) :=
  reads.flatMap fun
    | .scalar name ty => [(name, ty)]
    | .record _ _ components => components

def readValue : Ty → Scalar → Option Value
  | .native, x => some (.native x.val)
  | .uint maximum, x => if x.val ≤ maximum then some (.uint maximum x.val) else none
  | .bool, x => if x = zero ∨ x = one then some (.bool (decide (x = one))) else none
  | _, _ => none

/-- Both lists must end together. The type of each leaf comes from the
decoded declaration, including the width of either counter observation. -/
def readTape : List (String × Ty) → List Scalar → Option EvalEnv
  | [], [] => some []
  | (name, ty) :: rest, x :: more => do
    let value ← readValue ty x
    return (name, value) :: (← readTape rest more)
  | _, _ => none

def recipient (w : Assignment) : List Nat :=
  littleEndian (w "%input_recipient_call_chunk_1").val 31 ++
    [(w "%input_recipient_call_chunk_0").val]

def observations (w : Assignment) : EvalEnv :=
  [("_noctium_jubjub_point_recipientPk_0", .native (w "%input_recipientPk_x").val),
   ("_noctium_jubjub_point_recipientPk_1", .native (w "%input_recipientPk_y").val),
   ("previousC1X", .native (w "%input_previousC1X").val),
   ("previousC1Y", .native (w "%input_previousC1Y").val),
   ("previousC2X", .native (w "%input_previousC2X").val),
   ("previousC2Y", .native (w "%input_previousC2Y").val),
   ("epoch", .uint (2 ^ 64 - 1) (w "%input_epoch").val),
   ("isInitialized", .bool (decide (w "%input_isInitialized" = one))),
   ("registered", .bool (decide (w "%input_registered" = one))),
   ("recipientKey_x", .native (w "%input_recipientKey_x").val),
   ("recipientKey_y", .native (w "%input_recipientKey_y").val),
   ("previousPending_c1x", .native (w "%input_previousPending_c1x").val),
   ("previousPending_c1y", .native (w "%input_previousPending_c1y").val),
   ("previousPending_c2x", .native (w "%input_previousPending_c2x").val),
   ("previousPending_c2y", .native (w "%input_previousPending_c2y").val),
   ("memoListPresent", .bool (decide (w "%input_memoListPresent" = one))),
   ("epochPresent", .bool (decide (w "%input_epochPresent" = one))),
   ("actualEpoch", .uint (2 ^ 64 - 1) (w "%input_actualEpoch").val),
   ("oldSupply", .uint uint128Max (w "%input_oldSupply").val)]

def environment (w : Assignment) (results : EvalEnv) : EvalEnv :=
  ("recipient", .bytes 32 (recipient w)) ::
  ("value", .uint uint128Max (w "%input_value").val) ::
  ("recipientPk", .jubjubPoint (w "%input_recipientPk_x").val (w "%input_recipientPk_y").val) ::
  (observations w ++ results)

def bind (plan : Plan) (args publicValues : List Scalar) (results : EvalEnv) : Option EvalEnv := do
  let ["recipient", "value"] := plan.callInputs | none
  let [hi, lo, amount] := args | none
  guard (hi.val < 256 ∧ lo.val < 2 ^ 248 ∧ amount.val ≤ uint128Max)
  let reads ← readTape (fields plan.reads) publicValues
  let some (.native x) := reads.lookup "_noctium_jubjub_point_recipientPk_0" | none
  let some (.native y) := reads.lookup "_noctium_jubjub_point_recipientPk_1" | none
  return ("recipient", .bytes 32 (littleEndian lo.val 31 ++ [hi.val])) ::
    ("value", .uint uint128Max amount.val) :: ("recipientPk", .jubjubPoint x y) ::
    (reads ++ results)

/-- These rows provide the bounds needed by readTape and bind. -/
def required : List Row :=
  [.scalar (.bits (.reference "%input_value") 128),
   .fromCoordinates (.reference "%input_recipientPk_x") (.reference "%input_recipientPk_y") "%v0",
   .scalar (.bits (.reference "%input_epoch") 64),
   .scalar (.boolean (.reference "%input_isInitialized")),
   .scalar (.boolean (.reference "%input_registered")),
   .scalar (.boolean (.reference "%input_memoListPresent")),
   .scalar (.boolean (.reference "%input_epochPresent")),
   .scalar (.bits (.reference "%input_actualEpoch") 64),
   .scalar (.bits (.reference "%input_oldSupply") 128)]

def Covers (p : MintProgram) : Prop := ∀ row ∈ required, row ∈ p.rows

instance (p : MintProgram) : Decidable (Covers p) := by unfold Covers; infer_instance

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

structure Bounds (ctx : EvalContext) (w : Assignment) : Prop where
  amount : (w "%input_value").val ≤ uint128Max
  point : ValidPoint ctx ((w "%input_recipientPk_x").val, (w "%input_recipientPk_y").val)
  epoch : (w "%input_epoch").val ≤ 2 ^ 64 - 1
  initialized : w "%input_isInitialized" = zero ∨ w "%input_isInitialized" = one
  registered : w "%input_registered" = zero ∨ w "%input_registered" = one
  memoList : w "%input_memoListPresent" = zero ∨ w "%input_memoListPresent" = one
  epochPresent : w "%input_epochPresent" = zero ∨ w "%input_epochPresent" = one
  actual : (w "%input_actualEpoch").val ≤ 2 ^ 64 - 1
  supply : (w "%input_oldSupply").val ≤ uint128Max

theorem bounded (covers : Covers p) (sat : Satisfies ctx hash p w args streams groups) :
    Bounds ctx w.native := by
  have h : ∀ row ∈ required, Holds ctx hash w row := fun row mem =>
    sat.constraints row (covers row mem)
  simp only [required, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Holds, Instruction.Holds, Operand.read] at h
  obtain ⟨amount, ⟨coords, _, point⟩, epoch, init, reg, memo, present, actual, supply⟩ := h
  rw [coords] at point
  exact ⟨Nat.le_sub_one_of_lt amount, point, Nat.le_sub_one_of_lt epoch, init, reg, memo,
    present, Nat.le_sub_one_of_lt actual, Nat.le_sub_one_of_lt supply⟩


private theorem read_cons {name : String} {ty : Ty} {xs : List (String × Ty)}
    {x : Scalar} {more : List Scalar} {v : Value} {tail : EvalEnv}
    (here : readValue ty x = some v) (rest : readTape xs more = some tail) :
    readTape ((name, ty) :: xs) (x :: more) = some ((name, v) :: tail) := by
  simp [readTape, here, rest]

set_option maxHeartbeats 600000 in
theorem reads (bounds : Bounds ctx w.native) :
    readTape (fields expected.reads) (publicNames.map w.native) = some (observations w.native) := by
  iterate 6 apply read_cons (by rfl)
  apply read_cons (by simp only [readValue, ite_eq_left bounds.epoch])
  apply read_cons (by simp only [readValue, ite_eq_left bounds.initialized])
  apply read_cons (by simp only [readValue, ite_eq_left bounds.registered])
  iterate 6 apply read_cons (by rfl)
  apply read_cons (by simp only [readValue, ite_eq_left bounds.memoList])
  apply read_cons (by simp only [readValue, ite_eq_left bounds.epochPresent])
  apply read_cons (by simp only [readValue, ite_eq_left bounds.actual])
  have oldBound : (w.native "%input_oldSupply").val ≤ 2 ^ 128 - 1 := bounds.supply
  apply read_cons (by simp only [readValue, uint128Max, ite_eq_left oldBound])
  rfl


theorem bind_inputs (header : p.arguments = supplyCall.arguments)
    (layout : Layout p) (covers : Covers p)
    (sat : Satisfies ctx hash p w args streams groups) (results : EvalEnv) :
    bind expected args streams.publicValues results = some (environment w.native results) := by
  obtain ⟨hi, lo, _, _, publicEq⟩ := typed_inputs layout sat
  have bounds := bounded covers sat
  have argsEq := sat.arguments.symm
  rw [header] at argsEq
  rw [argsEq, publicEq]
  have width : (w.native "%input_recipient_call_chunk_0").val < 256 ∧
      (w.native "%input_recipient_call_chunk_1").val < 2 ^ 248 ∧
      (w.native "%input_value").val ≤ uint128Max := ⟨hi, lo, bounds.amount⟩
  unfold bind
  simp only [supplyCall, List.map_cons, List.map_nil, show expected.callInputs =
    ["recipient", "value"] from rfl, guard, ite_eq_left width, reads bounds]
  rfl

private theorem littleEndian_bytes (n width : Nat) :
    (littleEndian n width).length = width ∧ ∀ b ∈ littleEndian n width, b < 256 := by
  induction width generalizing n with
  | zero => simp [littleEndian]
  | succ width ih =>
    obtain ⟨size, valid⟩ := ih (n / 256)
    simp only [littleEndian, List.length_cons, size, List.forall_mem_cons]
    exact ⟨True.intro, Nat.mod_lt _ (by decide), valid⟩

theorem recipient_valid (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups) :
    ValidDigest (recipient w.native) := by
  have hi := (typed_inputs layout sat).1
  obtain ⟨size, valid⟩ := littleEndian_bytes (w.native "%input_recipient_call_chunk_1").val 31
  simp [ValidDigest, recipient, size]
  rintro byte (h | rfl)
  · exact valid byte h
  · exact hi

theorem supply_lookup (a : Assignment) (results : EvalEnv) :
    (environment a results).lookup "oldSupply" = some (.uint uint128Max (a "%input_oldSupply").val) ∧
    (environment a results).lookup "value" = some (.uint uint128Max (a "%input_value").val) :=
  ⟨rfl, rfl⟩

/-- Independent encoding of the state shapes used by ConfidentialToken.
Compile source record layouts, including all counts and fingerprints. Refuse
unsupported declarations rather than substituting an empty schema. -/
private def composite (env : Types.CompositeEnv) (ty : Types.CompositeType) : Except String Json := do
  let checked ← (Types.compileType env ty).mapError (·.message)
  return Json.mkObj [("composite", ← Types.schemaJson checked)]

private def treeKind : LedgerValueType → Except String Json
  | .map (.bytes 32) value => do
    return Json.mkObj [("map", toJson [Json.str "Bytes<32>", ← treeKind value])]
  | .list env ty => do return Json.mkObj [("list", ← composite env ty)]
  | .composite env ty => composite env ty
  | .counter => pure (Json.mkObj [("counter", .bool Bool.true)])
  | _ => throw "unexpected ConfidentialToken tree"

def declaration (slot : StateDecl) : Except String Json := do
  if slot.cellAlignment?.isSome then throw "unexpected explicit cell alignment"
  let kind ← match slot.kind with
    | .tree value => do pure (Json.mkObj [("tree", ← treeKind value)])
    | .cell .bool => pure (Json.mkObj [("cell", .str "Bool")])
    | .cell (.uint max) => pure (Json.mkObj [("cell", .str s!"UIntRange<{max + 1}>")])
    | .opaqueString => pure (Json.mkObj [("opaqueString", .bool Bool.true)])
    | _ => throw "unexpected ConfidentialToken state declaration"
  return Json.mkObj ([("name", .str slot.name), ("kind", kind)] ++
    if slot.sealed then [("sealed", .bool Bool.true)] else [])

def stateMatches (raw : Json) : _root_.Bool :=
  match ConfidentialToken.state.mapM declaration, raw.getObjVal? "state" with
  | .ok slots, .ok actual => actual == toJson slots
  | _, _ => Bool.false

def check (zkir impact : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintNativeMeaning.check zkir &&
    ConfidentialTokenMintImpactPlan.check impact &&
    stateMatches (ArtifactBytes.tree impact) &&
    match ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) with
    | .ok program => decide (Covers program)
    | .error _ => Bool.false

theorem check_sound {zkir impact : ArtifactBytes.Bytes} (checked : check zkir impact = Bool.true) :
    ArtifactBytes.parse zkir = .ok (ArtifactBytes.tree zkir) ∧
    ArtifactBytes.parse impact = .ok (ArtifactBytes.tree impact) ∧
    ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok expected ∧
    stateMatches (ArtifactBytes.tree impact) = Bool.true ∧
    ∃ program, ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok program ∧
      program.arguments = supplyCall.arguments ∧ Layout program ∧ Covers program := by
  simp only [check, Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨meaning, plan⟩, slots⟩, covered⟩ := checked
  obtain ⟨parsed, program, decoded, header, _, _, layout⟩ :=
    ConfidentialTokenMintNativeMeaning.check_sound meaning
  obtain ⟨parsedPlan, actual⟩ := ConfidentialTokenMintImpactPlan.check_sound plan
  rw [decoded] at covered
  exact ⟨parsed, parsedPlan, actual, slots, program, decoded, header, layout,
    of_decide_eq_true covered⟩

/-- For any assignment satisfying the decoded native relation, the two
actual input tapes instantiate the decoded Impact declarations without any
additional witness for a read. The result wires are supplied separately. -/
theorem checked_bind {zkir impact : ArtifactBytes.Bytes} {plan : Plan}
    (checked : check zkir impact = Bool.true)
    (decoded : ConfidentialTokenMintRelation.decode (ArtifactBytes.tree zkir) = .ok p)
    (planDecoded : ConfidentialTokenMintImpactPlan.decode (ArtifactBytes.tree impact) = .ok plan)
    (sat : Satisfies ctx hash p w args streams groups) (results : EvalEnv) :
    bind plan args streams.publicValues results = some (environment w.native results) ∧
    readTape (fields plan.reads) streams.publicValues = some (observations w.native) ∧
    Bounds ctx w.native := by
  obtain ⟨_, _, actual, _, program, found, header, layout, covers⟩ := check_sound checked
  rw [decoded] at found
  rw [planDecoded] at actual
  cases found
  cases actual
  have bounds := bounded covers sat
  refine ⟨bind_inputs header layout covers sat results, ?_, bounds⟩
  rw [(typed_inputs layout sat).2.2.2.2]
  exact reads bounds

private def replace (raw : Json) (key : String) (value : Json) : IO Json := do
  return .obj ((← IO.ofExcept raw.getObj?).insert key value)

/-- Reordering state slots must fail even with a correctly decoded schedule.
Widening the actual epoch still passes the header, seed and suffix checks. -/
def run (zkirPath impactPath : System.FilePath) : IO Unit := do
  let zkir := (← IO.FS.readBinFile zkirPath).data.toList
  let impact := (← IO.FS.readBinFile impactPath).data.toList
  unless check zkir impact do throw (IO.userError "incorrect mint input or state layout")
  let raw ← IO.ofExcept (ArtifactBytes.parse impact)
  let plan ← IO.ofExcept (ConfidentialTokenMintImpactPlan.decode raw)
  let slots ← IO.ofExcept (NativeRelationJson.arrayField raw "state")
  let swapped ← replace raw "state" (.arr (slots.swapIfInBounds 0 2))
  let swappedBytes := swapped.compress.toUTF8.data.toList
  unless ConfidentialTokenMintImpactPlan.check swappedBytes && !(check zkir swappedBytes) do
    throw (IO.userError "mint state slot order control failed")
  let native ← IO.ofExcept (ArtifactBytes.parse zkir)
  let rows ← IO.ofExcept (NativeRelationJson.arrayField native "instructions")
  let wider ← replace rows[204]! "bits" (toJson (65 : Nat))
  let changed ← replace native "instructions" (.arr (rows.set! 204 wider))
  let changedBytes := changed.compress.toUTF8.data.toList
  unless ConfidentialTokenMintNativeMeaning.check changedBytes && !(check changedBytes impact) do
    throw (IO.userError "mint actualEpoch width control failed")
  let inputs := fields plan.reads
  let tape := [1, 2, 3, 4, 5, 6, 7, 1, 0, 10, 11, 12, 13, 14, 15, 0, 1, 18, 19].map scalar
  let assignment : Assignment := fun name => ((publicNames.zip tape).lookup name).getD zero
  unless readTape inputs tape == some (observations assignment) do
    throw (IO.userError "incorrect mint projection order")
  for bad in [tape.drop 1, zero :: tape, tape.set 8 (scalar 2),
      tape.set 17 (scalar (2 ^ 64)), tape.set 18 (scalar (2 ^ 128))] do
    if (readTape inputs bad).isSome then throw (IO.userError "accepted malformed mint read tape")
  IO.println "mint read binding: 12 source slots, 15 reads, 19 public fields, 7 rejection controls"

end OpenZeppelinPort.ConfidentialTokenMintNativeReads
