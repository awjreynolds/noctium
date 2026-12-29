import Noctium.Verification.ArtifactBytes
import Noctium.Verification.NativeRelationJson
import Noctium.Verification.NativeState
import proofs.ConfidentialTokenMintSupply

namespace OpenZeppelinPort.ConfidentialTokenMintNativeSupply

open Noctium Noctium.Verification NativeRelation NativeRelationJson NativeState
open ConfidentialTokenMintSupply

/-- All supply constraints in order. The committed amount is a header input.
Only the public old supply appears on this projection's input tape. -/
def supplyProgram : Program := {
  instructions := [
    .bits (.reference "%input_value") 128,
    .input .public "%input_oldSupply",
    .bits (.reference "%input_oldSupply") 128,
    .impact (.immediate one) [.immediate (scalar 48)],
    .impact (.immediate one) [.immediate (scalar 80), .immediate one,
      .immediate one, .immediate (scalar 6)],
    .impact (.immediate one) [.immediate (scalar 12), .immediate one,
      .immediate (scalar 16), .reference "%input_oldSupply"],
    .impact (.immediate one) [.immediate (scalar 16), .immediate one, .immediate one,
      .immediate one, .immediate (scalar 6)],
    .add (.reference "%input_oldSupply") (.reference "%input_value") "%v137",
    .bits (.reference "%v137") 129,
    .lessThan (.reference "%v137") (.immediate (scalar (2 ^ 129 - 1))) 129 "%v138",
    .assert (.reference "%v138"),
    .bits (.reference "%v137") 128,
    .impact (.immediate one) [.immediate (scalar 17), .immediate one, .immediate one,
      .immediate (scalar 16), .reference "%v137"],
    .impact (.immediate one) [.immediate (scalar 145)],
    .output []],
  outputArity := 0
  communicationsCommitment := Bool.true
}

def supplyCall : ScalarCall :=
  ⟨["%input_recipient_call_chunk_0", "%input_recipient_call_chunk_1", "%input_value"],
    supplyProgram⟩

/-- Preserve the complete original header. Select the amount width, the supply
read declaration and width, then all twelve terminal rows, including output.
The other 302 rows require separate semantics. -/
def project (json : Lean.Json) : Except String ScalarCall := do
  let fields ← json.getObj?
  let rows ← arrayField json "instructions"
  ensure (rows.size == 317) "unexpected mint instruction count"
  let selected := rows.extract 2 3 ++ rows.extract 205 207 ++ rows.extract 305 rows.size
  decodeScalarCall (.obj (fields.insert "instructions" (.arr selected)))

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  decide (((ArtifactBytes.parse bytes).bind project).toOption = some supplyCall)

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧
    project (ArtifactBytes.tree bytes) = .ok supplyCall := by
  apply ArtifactBytes.validated_tree
  unfold check at checked
  cases h : (ArtifactBytes.parse bytes).bind project <;> simp_all [Except.toOption]

def supplyOps (old next : Scalar) : List Op :=
  [.dup, .index 6 Bool.false, .popeq (sized 16 old), .push (slotKey 6) Bool.false,
    .push (sized 16 next) Bool.true, .insert 1]

theorem supply_groups (w : Assignment) :
    supplyProgram.groups w = NativeState.groups (supplyOps (w "%input_oldSupply") (w "%v137")) := by
  rfl

/-- An arbitrary assignment satisfying the selected circuit must contain the
mathematical sum. The two operand bounds rule out field wrap before the final
128-bit check rules out an overflowing supply. -/
theorem supply_sound {hash : Hash} {streams : InputStreams} {w : Assignment}
    {publicGroups : List (List Scalar)}
    (sat : CircuitSatisfies hash supplyProgram streams w publicGroups) :
    streams.publicValues = [w "%input_oldSupply"] ∧ streams.privateValues = [] ∧
    (w "%input_oldSupply").val ≤ uint128Max ∧ (w "%input_value").val ≤ uint128Max ∧
    (w "%v137").val = (w "%input_oldSupply").val + (w "%input_value").val ∧
    (w "%input_oldSupply").val + (w "%input_value").val ≤ uint128Max ∧
    publicGroups = NativeState.groups (supplyOps (w "%input_oldSupply")
      (scalar ((w "%input_oldSupply").val + (w "%input_value").val))) := by
  have old := range_constraint_bound hash w (.reference "%input_oldSupply") 128
    (sat.instructions _ (by simp [supplyProgram]))
  have amount := range_constraint_bound hash w (.reference "%input_value") 128
    (sat.instructions _ (by simp [supplyProgram]))
  have width := range_constraint_bound hash w (.reference "%v137") 128
    (sat.instructions _ (by simp [supplyProgram]))
  have add := sat.instructions
    (.add (.reference "%input_oldSupply") (.reference "%input_value") "%v137")
    (by simp [supplyProgram])
  simp only [Instruction.Holds, Operand.read] at old amount width add
  have bound : 2 * (2 ^ 128 - 1) < Field.modulus := by decide
  have sumBound : (w "%input_oldSupply").val + (w "%input_value").val < Field.modulus := by
    omega
  have exactSum := congrArg Fin.val add
  rw [scalar_no_wrap _ sumBound] at exactSum
  rw [exactSum] at width
  refine ⟨sat.publicInputs.symm, sat.privateInputs.symm, old, amount, exactSum, width, ?_⟩
  rw [← sat.groups, supply_groups, add]

/-- Retain every other wire, including both recipient chunks. Only the two
local arithmetic outputs are synthesized. -/
def extend (base : Assignment) : Assignment := fun name =>
  if name = "%v137" then scalar ((base "%input_oldSupply").val + (base "%input_value").val)
  else if name = "%v138" then one
  else base name

theorem supply_complete (hash : Hash) (base : Assignment)
    (fits : (base "%input_oldSupply").val + (base "%input_value").val ≤ uint128Max) :
    CircuitSatisfies hash supplyProgram ⟨[base "%input_oldSupply"], []⟩ (extend base)
      (NativeState.groups (supplyOps (base "%input_oldSupply")
        (scalar ((base "%input_oldSupply").val + (base "%input_value").val)))) := by
  let s := (base "%input_oldSupply").val + (base "%input_value").val
  have limit : uint128Max < Field.modulus := uint128_model_bounds.2.2
  have canonical : (scalar s).val = s := scalar_no_wrap s (Nat.lt_of_le_of_lt fits limit)
  have maxWide : (scalar (2 ^ 129 - 1)).val = 2 ^ 129 - 1 := by decide
  have small : s < 2 ^ 129 - 1 := by unfold uint128Max at fits; unfold s; omega
  dsimp [s] at canonical small
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro row hmem
    simp only [supplyProgram, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [Instruction.Holds, Operand.read, extend, maxWide, zero_ne_one.symm,
        canonical, small, bit,
        show comparisonBits 129 = 130 from rfl] <;> unfold uint128Max at fits <;> omega
  · rw [supply_groups]
    rfl

/-- An accepted assignment fixes the exact source post-state for the same
entering cell and committed amount. No source success premise is needed. -/
theorem supply_to_source {hash : Hash} {old value : Scalar} {w : Assignment}
    {publicGroups : List (List Scalar)} (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old.val))
    (amount : env.lookup "value" = some (.uint uint128Max value.val))
    (bound : w "%input_value" = value)
    (sat : CircuitSatisfies hash supplyProgram ⟨[old], []⟩ w publicGroups) :
    (w "%v137").val = old.val + value.val ∧
    publicGroups = NativeState.groups (supplyOps old (scalar (old.val + value.val))) ∧
    runEffectsWithEnv ctx mintSupplySuffix env state =
      .ok (("oldSupply", .uint uint128Max old.val) :: env,
        supplyUpdatedState state (old.val + value.val)) := by
  obtain ⟨tape, _, oldBound, valueBound, sumEq, fits, transcript⟩ := supply_sound sat
  have tapeRead : w "%input_oldSupply" = old := (List.cons.inj tape).1.symm
  rw [bound, tapeRead] at sumEq fits transcript
  exact ⟨sumEq, transcript, mint_supply_suffix_representable ctx env state old.val value.val
    modulus supplyCell amount (tapeRead ▸ oldBound) (bound ▸ valueBound) fits⟩

/-- Compare source acceptance with satisfiability of the program decoded from
the checked byte projection. The host separately pins the complete file.
Canonical entering UInt128 values and a shared field are the ABI premises. -/
theorem checked_supply_equivalence {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (hash : Hash) (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (old value : Scalar)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old.val))
    (amount : env.lookup "value" = some (.uint uint128Max value.val))
    (oldBound : old.val ≤ uint128Max) (valueBound : value.val ≤ uint128Max) :
    ∃ call, (ArtifactBytes.parse bytes).bind project = .ok call ∧
      ((∃ result, runEffectsWithEnv ctx mintSupplySuffix env state = .ok result) ↔
        ∃ w publicGroups, w "%input_value" = value ∧
          CircuitSatisfies hash call.body ⟨[old], []⟩ w publicGroups) := by
  obtain ⟨parsed, projected⟩ := check_sound checked
  refine ⟨supplyCall, ?_, ?_⟩
  · rw [parsed]
    exact projected
  constructor
  · rintro ⟨result, success⟩
    have fits : old.val + value.val ≤ uint128Max := by
      apply Nat.le_of_not_gt
      intro h
      rw [mint_supply_suffix_overflow ctx env state old.val value.val modulus supplyCell amount
        oldBound valueBound h] at success
      contradiction
    let base : Assignment := fun name => if name = "%input_oldSupply" then old else value
    exact ⟨extend base, _, rfl, supply_complete hash base fits⟩
  · rintro ⟨w, publicGroups, bound, sat⟩
    exact ⟨_, (supply_to_source ctx env state modulus supplyCell amount bound sat).2.2⟩

/-- Change only the final range constraint into a second widened constraint.
The altered row is well formed, so rejection must occur at the equality check. -/
private def widenFinalConstraint (json : Lean.Json) : Except String Lean.Json := do
  let fields ← json.getObj?
  let rows ← arrayField json "instructions"
  let some finalWidth := rows[313]? | throw "missing mint result width"
  let altered := Lean.Json.obj ((← finalWidth.getObj?).insert "bits" (Lean.toJson 129))
  return .obj (fields.insert "instructions" (.arr (rows.setIfInBounds 313 altered)))

/-- Check the fresh file and reject a well-formed weakening of the result bound. -/
def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless check bytes do throw (IO.userError "mint ZKIR supply projection mismatch")
  let altered ← IO.ofExcept (widenFinalConstraint (ArtifactBytes.tree bytes))
  let mutated := altered.pretty.toUTF8.data.toList
  let decoded ← IO.ofExcept ((ArtifactBytes.parse mutated).bind project)
  unless decoded.body.instructions[11]? = some (.bits (.reference "%v137") 129) do
    throw (IO.userError "mint ZKIR weakening did not reach the projected result constraint")
  let narrowed := decoded.body.instructions.set 11 (.bits (.reference "%v137") 128)
  unless {decoded with body := {decoded.body with instructions := narrowed}} = supplyCall do
    throw (IO.userError "widening changed more than the mint result width")
  if check mutated then throw (IO.userError "mint ZKIR accepted widened result width")

end OpenZeppelinPort.ConfidentialTokenMintNativeSupply
