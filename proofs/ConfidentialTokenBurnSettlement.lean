import proofs.ConfidentialTokenBurnOperation
import proofs.ConfidentialTokenMintImpactMachine
import proofs.ConfidentialTokenMintImpactGroups
import proofs.ConfidentialTokenBurnFromNativeSupply

/-! Direct burn reads slot six before replacing the account in slot one.
The ten operations below preserve this order, including the saved map path. -/
namespace OpenZeppelinPort.ConfidentialTokenBurn.Settlement

open Noctium Verification NativeRelation ConfidentialTokenMintSupply
open ConfidentialTokenMintImpactPlan (Scheduled Operation Term)
open ConfidentialTokenMintImpactExecution ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactGroups (concreteGroups)

def suffix : List Operation :=
  [.dup, .index 6 Bool.false, .popeq (.bytes 16) (.cast .native (.ref "oldSupply")),
   .indexPath 1 Bool.true [], .push Bool.false .bytes32 (.ref "accountId"),
   .pushFields Bool.true .spendable [.ref "result.nextC1X", .ref "result.nextC1Y",
     .ref "result.nextC2X", .ref "result.nextC2Y"], .insert 2,
   .push Bool.false (.bytes 1) (.field 6),
   .push Bool.true (.bytes 16) (.cast .native (.usub uint128Max (.ref "oldSupply") (.ref "value"))),
   .insert 1]

def ops (old total : Scalar) (account : List Nat) (xs : List Scalar) : List Concrete :=
  [.scalar .dup, .scalar (.index 6 Bool.false), .scalar (.popeq (NativeState.sized 16 old)),
   .indexPath 1 Bool.true [], .pushBytes Bool.false account,
   .pushFields Bool.true .spendable xs, .scalar (.insert 2),
   .scalar (.push (NativeState.slotKey 6) Bool.false),
   .scalar (.push (NativeState.sized 16 total) Bool.true), .scalar (.insert 1)]

structure Frame where
  keys : Node
  pending : Node
  memos : Node
  epochs : Node
  status : Node
  tail : List Node

abbrev Accounts := List (List Nat × Node)

def start (r : Frame) (balances : Accounts) (supply : Scalar) (reads : List Cell) : Machine :=
  ⟨[⟨Bool.true, .array (r.keys :: .map balances :: r.pending :: r.memos :: r.epochs ::
    r.status :: .cell (.scalar (NativeState.sized 16 supply)) :: r.tail)⟩], reads⟩

def replace (balances : Accounts) (account : List Nat) (xs : List Scalar) : Accounts :=
  updateAssoc account (.cell (.record .spendable xs)) balances

theorem execute (r : Frame) (balances : Accounts) (old total : Scalar)
    (account : List Nat) (xs : List Scalar) (reads : List Cell) :
    (ops old total account xs).foldlM applyOp (start r balances old reads) =
      some (start r (replace balances account xs) total
        (reads ++ [.scalar (NativeState.sized 16 old)])) := by
  let supplyCell := Cell.scalar (NativeState.sized 16 old)
  let stack := (start r balances old reads).stack
  have checked : step ⟨⟨Bool.true, .cell supplyCell⟩ :: stack, reads⟩ (.popeq supplyCell) =
      some ⟨stack, reads ++ [supplyCell]⟩ := by simp [step, guard]
  have supplyRead : (ops old total account xs |>.take 3).foldlM applyOp (start r balances old reads) =
      some ⟨stack, reads ++ [supplyCell]⟩ := by
    change (applyOp ⟨⟨Bool.true, .cell supplyCell⟩ :: stack, reads⟩
      (.scalar (.popeq (NativeState.sized 16 old))) >>= pure) = _
    simp only [applyOp, expand, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      List.foldlM_nil, bind_pure]
    exact checked
  rw [← List.take_append_drop 3 (ops old total account xs), List.foldlM_append, supplyRead]
  rfl

open ImpactScalarPrimitives (unsignedBinary cast nativeLiteral scalarNumber?)

structure Bindings (env : EvalEnv) (old cost : Nat) (account : List Nat)
    (a b c d : Scalar) : Prop where
  supply : env.lookup "oldSupply" = some (.uint uint128Max old)
  amount : env.lookup "value" = some (.uint uint128Max cost)
  key : env.lookup "accountId" = some (.bytes 32 account)
  validKey : byteKey account = Bool.true
  x : env.lookup "result.nextC1X" = some (.native a.val)
  y : env.lookup "result.nextC1Y" = some (.native b.val)
  z : env.lookup "result.nextC2X" = some (.native c.val)
  t : env.lookup "result.nextC2Y" = some (.native d.val)

variable {ctx : EvalContext} {env : EvalEnv} {old cost : Nat} {account : List Nat}
  {a b c d : Scalar}

set_option maxHeartbeats 800000 in
theorem evaluate_suffix (modulus : ctx.modulus = Field.modulus)
    (bound : old ≤ uint128Max) (enough : cost ≤ old)
    (h : Bindings env old cost account a b c d) :
    suffix.mapM (instantiate ctx env) =
      some (ops (scalar old) (scalar (old - cost)) account [a,b,c,d]) := by
  have maxOk : uint128Max ≤ ScalarPolicy.maxUint := by decide
  have small := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
  have costSmall := Nat.lt_of_le_of_lt enough small
  have finalSmall := Nat.lt_of_le_of_lt (Nat.sub_le old cost) small
  have validAccount : (account.length == 32 && account.all (· < 256)) = Bool.true := h.validKey
  have coord (n : Scalar) : scalar n.val = n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
  have oldFits : (NativeState.sized 16 (scalar old)).Fits :=
    supply_fits _ bound
  have restFits : (NativeState.sized 16 (scalar (old - cost))).Fits :=
    supply_fits _ (Nat.le_trans (Nat.sub_le old cost) bound)
  have slotFits : (NativeState.sized 1 (scalar 6)).Fits := by decide
  simp [suffix, instantiate, evaluate, fields, ConfidentialTokenMintImpactPlan.RecordKind.fields,
    h.supply, h.amount, h.key, h.x, h.y, h.z, h.t, validated, valid, modulus, ImpactScalarPrimitives.canonical,
    unsignedBinary, ImpactScalarPrimitives.cast, nativeLiteral, scalarNumber?, maxOk, bound, small, costSmall,
    finalSmall, Nat.le_trans enough bound, Nat.not_lt.mpr enough, Nat.le_trans (Nat.sub_le old cost) bound,
    show old ≤ uint128Max + cost by omega, show 0 < Field.modulus by decide,
    show 6 < Field.modulus by decide, a.isLt, b.isLt, c.isLt, d.isLt, validAccount,
    coord, aligned, oldFits, restFits, slotFits, NativeState.slotKey, guard, ops]

private def imm (n : Nat) : Operand := .immediate (scalar n)
private def marker := imm (Field.modulus - 2)
private def impact (args : List Operand) : Instruction := .impact (imm 1) args
private def amount := "%input_value"
private def supply := "%input_oldSupply"
private def negated := "%v137"
private def total := "%v252"
private def high := "%input__noctium_bytes32_accountId_high"
private def low := "%input__noctium_bytes32_accountId_low31"

/-- Input checks, the reused negation and all rows from the supply read
through the final write. The curve computation lies outside this projection. -/
def fragment : Program := {
  instructions := [
    .input .private amount, .bits (.reference amount) 128,
    .neg (.reference amount) negated,
    .input .public supply, .bits (.reference supply) 128,
    impact [imm 48], impact [imm 80, imm 1, imm 1, imm 6],
    impact [imm 12, imm 1, imm 16, .reference supply],
    impact [imm 112, imm 1, imm 1, imm 1],
    impact [imm 16, imm 1, imm 1, imm 32, .reference high, .reference low],
    impact [imm 17, imm 1, imm 4, marker, marker, marker, marker,
      .reference "%v239", .reference "%v240", .reference "%v241", .reference "%v242"],
    impact [imm 146], impact [imm 16, imm 1, imm 1, imm 1, imm 6],
    .add (.reference supply) (.reference negated) total, .bits (.reference total) 128,
    impact [imm 17, imm 1, imm 1, imm 16, .reference total], impact [imm 145]]
  outputArity := 0
  communicationsCommitment := Bool.false
}

theorem exact_debit {hash : Hash} {w : Assignment} {streams : InputStreams}
    {observed : List (List Scalar)}
    (sat : CircuitSatisfies hash fragment streams w observed) :
    (w amount).val ≤ (w supply).val ∧ (w supply).val ≤ uint128Max ∧
    w total = scalar ((w supply).val - (w amount).val) := by
  apply ConfidentialTokenBurnFrom.NativeSupply.bounded_debit (negValue := w negated)
  · exact sat.instructions (.bits (.reference amount) 128) (by simp [fragment])
  · exact sat.instructions (.bits (.reference supply) 128) (by simp [fragment])
  · exact sat.instructions (.bits (.reference total) 128) (by simp [fragment])
  · exact sat.instructions (.neg (.reference amount) negated) (by simp [fragment])
  · exact sat.instructions (.add (.reference supply) (.reference negated) total) (by simp [fragment])

def assignment (initial debit : Nat) (key : List Nat) (x y z t : Scalar) : Assignment
  | "%input_value" => scalar debit
  | "%input_oldSupply" => scalar initial
  | "%v137" => scalar (Field.modulus - debit)
  | "%v252" => scalar (initial - debit)
  | "%input__noctium_bytes32_accountId_high" => scalar (NativeRelationJson.littleEndianValue (key.drop 31))
  | "%input__noctium_bytes32_accountId_low31" => scalar (NativeRelationJson.littleEndianValue (key.take 31))
  | "%v239" => x
  | "%v240" => y
  | "%v241" => z
  | "%v242" => t
  | _ => zero

set_option maxHeartbeats 1000000 in
theorem complete (hash : Hash) (bound : old ≤ uint128Max) (enough : cost ≤ old)
    (key : List Nat) (x y z t : Scalar) :
    CircuitSatisfies hash fragment ⟨[scalar old], [scalar cost]⟩
      (assignment old cost key x y z t)
      ((ops (scalar old) (scalar (old - cost)) key [x,y,z,t]).flatMap concreteGroups) := by
  have small := Nat.lt_of_le_of_lt bound (by decide : uint128Max < Field.modulus)
  have costSmall := Nat.lt_of_le_of_lt enough small
  have remainingSmall := Nat.lt_of_le_of_lt (Nat.sub_le old cost) small
  constructor
  · intro instruction inside
    simp only [fragment, List.mem_cons, List.not_mem_nil] at inside
    rcases inside with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
    all_goals try first | trivial | exact Or.inr rfl
    · change (scalar cost).val < 2 ^ 128
      rw [scalar_no_wrap _ costSmall]
      unfold uint128Max at bound
      omega
    · change scalar (Field.modulus - cost) = scalar (Field.modulus - (scalar cost).val)
      rw [scalar_no_wrap _ costSmall]
    · change (scalar old).val < 2 ^ 128
      rw [scalar_no_wrap _ small]
      unfold uint128Max at bound
      omega
    · change scalar (old - cost) =
        scalar ((scalar old).val + (scalar (Field.modulus - cost)).val)
      rw [scalar_no_wrap _ small, ScalarNormalization.subtraction_mod _ _ costSmall,
        show Field.modulus + old - cost = (old - cost) + Field.modulus by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt remainingSmall]
    · change (scalar (old - cost)).val < 2 ^ 128
      rw [scalar_no_wrap _ remainingSmall]
      unfold uint128Max at bound
      omega
  · rfl
  · rfl
  · rfl

open ConfidentialTokenTransferLedger ConfidentialTokenTransferConservation

/-- Construct the operand environment from the source post-state coordinates.
Coordinates use the native field encoding, with no curve claim for the projected rows. -/
def operands (initial debit : Nat) (key : List Nat) (p q : Nat × Nat) : EvalEnv :=
  [("oldSupply", .uint uint128Max initial), ("value", .uint uint128Max debit),
   ("accountId", .bytes 32 key), ("result.nextC1X", .native (scalar p.1).val),
   ("result.nextC1Y", .native (scalar p.2).val), ("result.nextC2X", .native (scalar q.1).val),
   ("result.nextC2Y", .native (scalar q.2).val)]

def coordinates (p q : Nat × Nat) : List Scalar :=
  [scalar p.1, scalar p.2, scalar q.1, scalar q.2]

theorem source_settlement {G : Type} (model : TransferJubjubModel ctx G)
    (hash : Hash) (r : Frame) (balances : Accounts) (reads : List Cell)
    {state next : LedgerState} {outputs : EvalEnv}
    (modulus : ctx.modulus = Field.modulus)
    (keyInput : env.lookup "accountId" = some (.bytes 32 account))
    (validKey : byteKey account = Bool.true)
    (valueInput : env.lookup "value" = some (.uint uint128Max cost))
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max old))
    (bound : old ≤ uint128Max)
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ initial secret old1 old2 p q concrete,
      cost ≤ initial ∧ cost ≤ old ∧
      spendableAt state account = some (spendableCiphertext old1.1 old1.2 old2.1 old2.2) ∧
      spendableAt next account = some (spendableCiphertext p.1 p.2 q.1 q.2) ∧
      model.base.decrypt secret old1 old2 = model.base.encode initial ∧
      model.base.decrypt secret p q = model.base.encode (initial - cost) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (old - cost)) ∧
      suffix.mapM (instantiate ctx (operands old cost account p q)) = some concrete ∧
      CircuitSatisfies hash fragment ⟨[scalar old], [scalar cost]⟩
        (assignment old cost account (scalar p.1) (scalar p.2) (scalar q.1) (scalar q.2))
        (concrete.flatMap concreteGroups) ∧
      concrete.foldlM applyOp (start r balances (scalar old) reads) =
        some (start r (replace balances account (coordinates p q)) (scalar (old - cost))
          (reads ++ [.scalar (NativeState.sized 16 (scalar old))])) := by
  obtain ⟨initial, secret, _, old1, old2, p, q, _, _, funds, enough, _, _, _,
      prior, written, before, after, decreased, _⟩ :=
    burn_debit_matches_supply model env outputs state next account old cost modulus keyInput
      valueInput supplyCell bound success
  have bindings : Bindings (operands old cost account p q) old cost account
      (scalar p.1) (scalar p.2) (scalar q.1) (scalar q.2) :=
    ⟨rfl, rfl, rfl, validKey, rfl, rfl, rfl, rfl⟩
  exact ⟨initial, secret, old1, old2, p, q, _, funds, enough, prior, written, before, after,
    decreased, evaluate_suffix modulus bound enough bindings,
    complete hash bound enough _ _ _ _ _, execute _ _ _ _ _ _ _⟩

def checkArtifact (rows plan : Array Lean.Json) : Except String Unit := do
  unless rows.size == 516 && plan.size == 34 do throw "unexpected direct burn dimensions"
  let selected := [4, 5, 342, 460, 461] ++ List.range' 503 12
  let decoded ← selected.mapM fun i => do
    let some raw := rows[i]? | throw "missing direct burn row"
    NativeRelationJson.decodeInstruction raw
  unless decoded == fragment.instructions do throw "direct burn settlement rows differ"
  let schedule ← (plan.extract 24 34).toList.mapM ConfidentialTokenMintImpactPlan.decodeOperation
  unless schedule == suffix.map (fun op => (⟨none, op⟩ : Scheduled)) do
    throw "direct burn settlement operations differ"

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR"
    | throw (IO.userError "provide fresh token artifacts via the transfer replay")
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn."
  let loadArray := fun extension name => do
    let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (file ++ extension)))
    IO.ofExcept (raw.getObjVal? name >>= Lean.Json.getArr?)
  let rows ← loadArray "zkir" "instructions"
  let plan ← loadArray "impact.json" "operations"
  IO.ofExcept (checkArtifact rows plan)
  let reject := fun (label : String) r p => do
    if (checkArtifact r p).isOk then throw (IO.userError s!"accepted direct burn mutation: {label}")
  reject "wrong debit" (rows.set! 342 (rows[342]!.setObjVal! "a" (.str supply))) plan
  reject "wide result" (rows.set! 512 (rows[512]!.setObjVal! "bits" (Lean.toJson 129))) plan
  let inputs ← IO.ofExcept (rows[508]!.getObjVal? "inputs" >>= Lean.Json.getArr?)
  reject "swapped coordinates" (rows.set! 508 (rows[508]!.setObjVal! "inputs"
    (.arr (inputs.swapIfInBounds 7 8)))) plan
  reject "wrong account map" rows (plan.set! 27 (plan[27]!.setObjVal! "slot" (Lean.toJson 2)))
  reject "reordered writes" rows (plan.swapIfInBounds 30 33)
  reject "unchanged supply" rows (plan.set! 32 (plan[32]!.setObjVal! "expression"
    (← IO.ofExcept (plan[26]!.getObjVal? "expression"))))
  IO.println "Direct burn settlement verified 17 rows, 10 operations, 6 mutations rejected"

end OpenZeppelinPort.ConfidentialTokenBurn.Settlement
