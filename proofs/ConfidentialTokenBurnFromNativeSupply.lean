import proofs.ConfidentialTokenEscrowSupplyNative
import Noctium.Verification.ScalarNormalization

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeSupply

open Noctium Verification NativeRelation NativeState GenericStateVM
open ConfidentialTokenMintSupply ConfidentialTokenApprove

def debit := "%input_value"
def current := "%input_currentSupply"
def negative := "%v154"
def result := "%v311"

private def imm (n : Nat) : Operand := .immediate (scalar n)

/-- Selected inputs, width checks and negation followed by the eight
instructions immediately preceding the final caller output. This is
a projection, not the remaining escrow and curve constraints. -/
def fragment : Program := {
  instructions := [
    .input .private debit, .bits (.reference debit) 128,
    .neg (.reference debit) negative,
    .input .public current, .bits (.reference current) 128,
    .impact (imm 1) [imm 48],
    .impact (imm 1) [imm 80, imm 1, imm 1, imm 6],
    .impact (imm 1) [imm 12, imm 1, imm 16, .reference current],
    .impact (imm 1) [imm 16, imm 1, imm 1, imm 1, imm 6],
    .add (.reference current) (.reference negative) result,
    .bits (.reference result) 128,
    .impact (imm 1) [imm 17, imm 1, imm 1, imm 16, .reference result],
    .impact (imm 1) [imm 145]]
  outputArity := 0
  communicationsCommitment := _root_.Bool.false
}

def operations (before after : Scalar) : List Op :=
  readCellOps 6 (sized 16 before) ++ writeCellOps 6 (sized 16 after)

/-- A 128-bit input, debit and result exclude subtraction wrapping in the field. -/
theorem bounded_debit {cost initialValue negValue after : Scalar}
    (width : cost.val < 2 ^ 128) (initial : initialValue.val < 2 ^ 128)
    (final : after.val < 2 ^ 128)
    (negated : negValue = scalar (Field.modulus - cost.val))
    (added : after = scalar (initialValue.val + negValue.val)) :
    cost.val ≤ initialValue.val ∧ initialValue.val ≤ uint128Max ∧
    after = scalar (initialValue.val - cost.val) := by
  rw [negated, ScalarNormalization.subtraction_mod _ _ cost.isLt] at added
  have large : 2 * 2 ^ 128 < Field.modulus := by decide
  have enough : cost.val ≤ initialValue.val := by
    apply Nat.le_of_not_gt
    intro h
    have below : Field.modulus + initialValue.val - cost.val < Field.modulus := by omega
    rw [Nat.mod_eq_of_lt below] at added
    rw [added, scalar_no_wrap _ below] at final
    omega
  rw [show Field.modulus + initialValue.val - cost.val =
      (initialValue.val - cost.val) + Field.modulus by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at added
  exact ⟨enough, by unfold uint128Max; omega, added⟩

/-- The result range check excludes a wrapped negative difference. -/
theorem exact_debit {hash : Hash} {w : Assignment} {streams : InputStreams}
    {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed) :
    (w debit).val ≤ (w current).val ∧ (w current).val ≤ uint128Max ∧
    w result = scalar ((w current).val - (w debit).val) := by
  have width := sat.instructions (.bits (.reference debit) 128) (by simp [fragment])
  have initial := sat.instructions (.bits (.reference current) 128) (by simp [fragment])
  have final := sat.instructions (.bits (.reference result) 128) (by simp [fragment])
  have negated := sat.instructions (.neg (.reference debit) negative) (by simp [fragment])
  have added := sat.instructions (.add (.reference current) (.reference negative) result)
    (by simp [fragment])
  change (w debit).val < 2 ^ 128 at width
  change (w current).val < 2 ^ 128 at initial
  change (w result).val < 2 ^ 128 at final
  change w negative = scalar (Field.modulus - (w debit).val) at negated
  change w result = scalar ((w current).val + (w negative).val) at added
  exact bounded_debit width initial final negated added

theorem transcript {hash : Hash} {w : Assignment} {streams : InputStreams}
    {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed) :
    observed = groups (operations (w current) (w result)) := by
  rw [← sat.groups]
  rfl

/-- Once the supply suffix is reached, a successful read followed by
the checked write updates only slot six and appends one read. -/
theorem execute (items : List Slot) (reads : List Cell) (before after : Scalar)
    (stored : items[6]? = some (.cell (sized 16 before))) :
    run (operations before after) ⟨[.vector items], reads⟩ =
      some ⟨[.vector (items.set 6 (.cell (sized 16 after)))], reads ++ [sized 16 before]⟩ := by
  rw [operations, run_append, readCell_exact items 6 _ reads stored]
  exact writeCell_exact items 6 _ _ _ stored (by decide)

/-- No final encoding premise. A successful source burn, the entering
slot, the same private debit and a successful native suffix determine the
new encoded supply and the full scalar vector and read trace. -/
theorem preserves {ctx : EvalContext} {state next : LedgerState} {env out : EvalEnv}
    {items : List Slot} {reads : List Cell} {afterVm : Machine}
    {hash : Hash} {w : Assignment} {streams : InputStreams} {observed : List (List Scalar)}
    {supply : Nat}
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (encoded : EncodesSupply state items)
    (amount : env.lookup "value" = some (.uint uint128Max (w debit).val))
    (source : burnFromEntry.run ctx env state = .ok (out, next))
    (sat : CircuitSatisfies hash fragment streams w observed)
    (executed : run (operations (w current) (w result)) ⟨[.vector items], reads⟩ = some afterVm) :
    let remaining := supply - (w debit).val
    let updated := items.set 6 (.cell (sized 16 (scalar remaining)))
    (w debit).val ≤ supply ∧ w current = scalar supply ∧ w result = scalar remaining ∧
    observed = groups (operations (scalar supply) (scalar remaining)) ∧
    afterVm = ⟨[.vector updated], reads ++ [sized 16 (scalar supply)]⟩ ∧
    EncodesSupply next updated := by
  obtain ⟨_, decoded, slot6⟩ := encoded
  cases Option.some.inj (supplyCell.symm.trans decoded)
  have splitRun := executed
  rw [operations, run_append] at splitRun
  cases readBack : run (readCellOps 6 (sized 16 (w current))) ⟨[.vector items], reads⟩ with
  | none => rw [readBack] at splitRun; contradiction
  | some mid =>
    have found := (readCell_sound_prefix items 6 _ reads mid readBack).1
    have same : w current = scalar supply := congrArg Cell.value
      (Slot.cell.inj (Option.some.inj (found.symm.trans slot6)))
    obtain ⟨enough, _, resultEq⟩ := exact_debit sat
    have small := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
    rw [same, scalar_no_wrap _ small] at enough resultEq
    obtain ⟨_, written, _⟩ := burnFrom_decreases_supply ctx env out state next supply _
      modulus supplyCell amount bound (Nat.le_trans enough bound) source
    have trace := transcript sat
    rw [same, resultEq] at trace executed
    have final := Option.some.inj (executed.symm.trans (execute items reads _ _ slot6))
    have indexBound : 6 < items.length := by
      obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp slot6
      exact h
    exact ⟨enough, same, resultEq, trace, final, _, written, List.getElem?_set_self indexBound⟩

private def selectRows (raw : Lean.Json) : Except String (List Instruction) := do
  let rows ← (← raw.getObjVal? "instructions").getArr?
  unless rows.size == 669 do throw "unexpected burnFrom instruction count"
  let indices := [8, 9, 376, 519, 520] ++ List.range' 660 8
  indices.mapM fun i => do
    let some row := rows[i]? | throw "missing burnFrom supply row"
    NativeRelationJson.decodeInstruction row

private def expectedImpact : String := r#"[
  {"op":"dup"},
  {"op":"index","pushPath":false,"slot":6},
  {"op":"popeq","alignment":"bytes:16","expression":{"tag":"cast","type":"Native",
    "value":{"tag":"reference","name":"currentSupply"}}},
  {"op":"push","storage":false,"alignment":"bytes:1","expression":{"tag":"constant","value":"6"}},
  {"op":"push","storage":true,"alignment":"bytes:16","expression":{"tag":"cast","type":"Native",
    "value":{"tag":"usub","maximum":"340282366920938463463374607431768211455",
      "left":{"tag":"reference","name":"currentSupply"},"right":{"tag":"reference","name":"value"}}}},
  {"op":"insert","n":1}
]"#

/-- Reject drift in either freshly emitted projection during elaboration.
The remaining instructions, operand provenance and stack at the boundary
need independent checks. -/
def checkProjection (relation impact : Lean.Json) : Except String Unit := do
  unless (← selectRows relation) == fragment.instructions do
    throw "burnFrom supply constraints differ"
  let ops ← (← impact.getObjVal? "operations").getArr?
  let expected ← (← Lean.Json.parse expectedImpact).getArr?
  unless ops.size == 93 && ops.extract 87 93 == expected do
    throw "burnFrom supply Impact suffix differs"

#eval show IO Unit from do
  let some directory ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := directory ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom."
  let relation ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "zkir")))
  let impact ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ "impact.json")))
  IO.ofExcept (checkProjection relation impact)
  let rows ← IO.ofExcept (relation.getObjVal? "instructions" >>= Lean.Json.getArr?)
  let ops ← IO.ofExcept (impact.getObjVal? "operations" >>= Lean.Json.getArr?)
  let reject := fun (label : String) (zkir plan : Lean.Json) => do
    if (checkProjection zkir plan).isOk then
      throw (IO.userError s!"accepted modified burnFrom supply projection: {label}")
  let changeRow := fun i row => Lean.Json.mkObj [("instructions", .arr (rows.set! i row))]
  let changeOp := fun i op => Lean.Json.mkObj [("operations", .arr (ops.set! i op))]
  reject "different debit" (changeRow 376 (rows[376]!.setObjVal! "a" (.str current))) impact
  reject "widened result" (changeRow 665 (rows[665]!.setObjVal! "bits" (Lean.toJson 129))) impact
  reject "different destination" relation (changeOp 90 (ops[90]!.setObjVal! "expression"
    (Lean.Json.mkObj [("tag", .str "constant"), ("value", .str "7")])))

def assignment (supply cost : Nat) : Assignment := fun name =>
  if name == current then scalar supply
  else if name == debit then scalar cost
  else if name == negative then scalar (Field.modulus - cost)
  else if name == result then scalar (supply - cost)
  else zero

theorem complete (hash : Hash) (supply cost : Nat)
    (bound : supply ≤ uint128Max) (enough : cost ≤ supply) :
    CircuitSatisfies hash fragment ⟨[scalar supply], [scalar cost]⟩ (assignment supply cost)
      (groups (operations (scalar supply) (scalar (supply - cost)))) := by
  have small := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
  have costSmall := Nat.lt_of_le_of_lt enough small
  have remainingSmall := Nat.lt_of_le_of_lt (Nat.sub_le supply cost) small
  constructor
  · intro instruction inside
    simp only [fragment, List.mem_cons, List.not_mem_nil] at inside
    rcases inside with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
    all_goals try first | trivial | exact Or.inr rfl
    · change (scalar cost).val < 2 ^ 128
      rw [scalar_no_wrap _ costSmall]
      unfold uint128Max at bound
      omega
    · change scalar (Field.modulus - cost) = scalar (Field.modulus - (scalar cost).val)
      rw [scalar_no_wrap _ costSmall]
    · change (scalar supply).val < 2 ^ 128
      rw [scalar_no_wrap _ small]
      unfold uint128Max at bound
      omega
    · change scalar (supply - cost) =
        scalar ((scalar supply).val + (scalar (Field.modulus - cost)).val)
      rw [scalar_no_wrap _ small, ScalarNormalization.subtraction_mod _ _ costSmall,
        show Field.modulus + supply - cost = (supply - cost) + Field.modulus by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt remainingSmall]
    · change (scalar (supply - cost)).val < 2 ^ 128
      rw [scalar_no_wrap _ remainingSmall]
      unfold uint128Max at bound
      omega
  · rfl
  · rfl
  · rfl

/-- Construct the projected witness from a successful source call and
the pre-write encoding. The resulting encoding feeds the native getter. -/
theorem source_complete {ctx : EvalContext} {state next : LedgerState} {env out : EvalEnv}
    {items : List Slot} {supply cost : Nat} (hash : Hash) (reads : List Cell)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (bound : supply ≤ uint128Max)
    (encoded : EncodesSupply state items)
    (amount : env.lookup "value" = some (.uint uint128Max cost))
    (source : burnFromEntry.run ctx env state = .ok (out, next)) :
    let updated := items.set 6 (.cell (sized 16 (scalar (supply - cost))))
    let ops := operations (scalar supply) (scalar (supply - cost))
    cost ≤ supply ∧
    CircuitSatisfies hash fragment ⟨[scalar supply], [scalar cost]⟩ (assignment supply cost)
      (groups ops) ∧
    run ops ⟨[.vector items], reads⟩ =
      some ⟨[.vector updated], reads ++ [sized 16 (scalar supply)]⟩ ∧
    EncodesSupply next updated ∧
    run (readCellOps 6 (sized 16 (scalar (supply - cost)))) ⟨[.vector updated], []⟩ =
      some ⟨[.vector updated], [sized 16 (scalar (supply - cost))]⟩ := by
  obtain ⟨_, checked⟩ := circuit_success source
  obtain ⟨_, _, _, _, request, limit, fits, _⟩ := burnFrom_witness_limit ctx _ _ checked
  cases Option.some.inj (amount.symm.trans request)
  obtain ⟨enough, written, _⟩ := burnFrom_decreases_supply ctx env out state next supply cost
    modulus supplyCell amount bound (Nat.le_trans fits limit) source
  obtain ⟨_, decoded, slot6⟩ := encoded
  cases Option.some.inj (supplyCell.symm.trans decoded)
  obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp slot6
  refine ⟨enough, complete hash supply cost bound enough, execute items reads _ _ slot6,
    ⟨_, written, List.getElem?_set_self indexBound⟩, ?_⟩
  exact readCell_exact _ 6 _ [] (List.getElem?_set_self indexBound)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.NativeSupply
