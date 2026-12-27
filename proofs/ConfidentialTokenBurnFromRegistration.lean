import proofs.ConfidentialTokenBurnFromStreams

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Registration

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine ConfidentialTokenMintImpactExecution
open ConfidentialTokenMintImpactPlan (Scheduled Term plain decodeOperation)
open NativeEscrow (Entries start)

def initialized : List Concrete :=
  [.scalar .dup, .scalar (.index 5 Bool.false), .scalar (.popeq (NativeState.boolean Bool.true))]

def probe (id : List Nat) : List Concrete :=
  [.scalar .dup, .indexPath 0 Bool.false [], .pushBytes Bool.false id,
   .scalar .member, .scalar (.popeq (NativeState.boolean Bool.true))]

def loadKey (id : List Nat) (values : List Scalar) : List Concrete :=
  [.scalar .dup, .indexPath 0 Bool.false [id], .popeqFields .jubjubKey values]

def ops (owner spender : List Nat) (sk ok : List Scalar) :=
  initialized ++ (probe owner ++ (probe spender ++ (loadKey spender sk ++ loadKey owner ok)))

def trace (reads : List Cell) (sk ok : List Scalar) :=
  ((((reads ++ [bitCell Bool.true]) ++ [bitCell Bool.true]) ++ [bitCell Bool.true]) ++
    [.record .jubjubKey sk]) ++ [.record .jubjubKey ok]

variable {xs : Ledger} {keys : Entries}

theorem init_iff (xs : Ledger) (reads : List Cell) (final : Machine) :
    initialized.foldlM applyOp (start xs reads) = some final ↔
      xs[5]? = some (.cell (bitCell Bool.true)) ∧
      final = start xs (reads ++ [bitCell Bool.true]) := by
  have get : getChild (.array xs) (slotCell 5) = xs[5]? := by
    have k : arrayKey (slotCell 5) = some 5 := by decide
    simp [getChild, k]
  cases atFive : xs[5]? with
  | none => simp [initialized, start, applyOp, expand, step, index, get, atFive]
  | some node =>
    cases node with
    | «cell» c =>
      have fieldOne : bitCell Bool.true = .scalar (NativeState.boolean Bool.true) := rfl
      by_cases same : c = .scalar (NativeState.boolean Bool.true)
      · subst c
        simp [initialized, start, applyOp, expand, step, index, get, atFive, guard, fieldOne, eq_comm]
      · simp [initialized, start, applyOp, expand, step, index, get, atFive, guard, fieldOne,
          same, show (failure : Option Unit) = none from rfl]
    | _ => simp [initialized, start, applyOp, expand, step, index, get, atFive]

private theorem get_keys (root : xs[0]? = some (.map keys)) :
    getChild (.array xs) (slotCell 0) = some (.map keys) := by
  have k : arrayKey (slotCell 0) = some 0 := by decide
  simp [getChild, k, root]

theorem probe_iff (root : xs[0]? = some (.map keys)) (id : List Nat)
    (reads : List Cell) (final : Machine) :
    (probe id).foldlM applyOp (start xs reads) = some final ↔
      (keys.lookup id).isSome = Bool.true ∧ final = start xs (reads ++ [bitCell Bool.true]) := by
  have diff : NativeState.boolean Bool.false ≠ NativeState.boolean Bool.true := by decide
  cases h : (keys.lookup id).isSome <;>
    simp [probe, start, applyOp, expand, step, index, get_keys root, guard, h,
      bitCell, diff, show (failure : Option Unit) = none from rfl, eq_comm]

theorem record_iff (slot : Nat) (kind : ConfidentialTokenMintImpactPlan.RecordKind)
    (small : slot < 256) (root : xs[slot]? = some (.map keys)) (id : List Nat)
    (values : List Scalar) (reads : List Cell) (final : Machine) :
    ([.scalar .dup, .indexPath slot Bool.false [id], .popeqFields kind values] : List Concrete).foldlM applyOp (start xs reads) = some final ↔
      keys.lookup id = some (.cell (.record kind values)) ∧
      final = start xs (reads ++ [.record kind values]) := by
  have atSlot : getChild (.array xs) (slotCell slot) = some (.map keys) := by
    have bound : slot < Field.modulus := Nat.lt_trans small (by decide)
    simp [getChild, arrayKey, slotCell, NativeState.slotKey, NativeState.sized,
      scalar_no_wrap _ bound, small, root]
  have child : getChild (.map keys) (.bytes32 id) = keys.lookup id := rfl
  cases found : keys.lookup id with
  | none => simp [start, applyOp, expand, step, index, atSlot, child, found]
  | some node =>
    cases node with
    | «cell» c =>
      by_cases same : c = .record kind values
      · subst c
        simp [start, applyOp, expand, step, index, atSlot, child, found, guard, eq_comm]
      · simp [start, applyOp, expand, step, index, atSlot, child, found, guard,
          same, show (failure : Option Unit) = none from rfl]
    | _ => simp [start, applyOp, expand, step, index, atSlot, child, found]

private theorem key_iff (root : xs[0]? = some (.map keys)) (id : List Nat)
    (values : List Scalar) (reads : List Cell) (final : Machine) :
    (loadKey id values).foldlM applyOp (start xs reads) = some final ↔
      keys.lookup id = some (.cell (.record .jubjubKey values)) ∧
      final = start xs (reads ++ [.record .jubjubKey values]) := by
  exact record_iff 0 .jubjubKey (by decide) root id values reads final

theorem chain {head : List Concrete} {before after : Machine} {p : Prop}
    (h : ∀ m, head.foldlM applyOp before = some m ↔ p ∧ m = after)
    (tail : List Concrete) (final : Machine) :
    (head ++ tail).foldlM applyOp before = some final ↔
      p ∧ tail.foldlM applyOp after = some final := by
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨m, first, rest⟩
    obtain ⟨ok, rfl⟩ := (h m).mp first
    exact ⟨ok, rest⟩
  · rintro ⟨ok, rest⟩
    exact ⟨_, (h _).mpr ⟨ok, rfl⟩, rest⟩

theorem run_iff (root : xs[0]? = some (.map keys))
    (owner spender : List Nat) (sk ok : List Scalar) (reads : List Cell) (final : Machine) :
    (ops owner spender sk ok).foldlM applyOp (start xs reads) = some final ↔
      xs[5]? = some (.cell (bitCell Bool.true)) ∧
      keys.lookup spender = some (.cell (.record .jubjubKey sk)) ∧
      keys.lookup owner = some (.cell (.record .jubjubKey ok)) ∧
      final = start xs (trace reads sk ok) := by
  rw [ops, chain (init_iff xs reads), chain (probe_iff root owner _),
    chain (probe_iff root spender _), chain (key_iff root spender sk _), key_iff root]
  constructor
  · rintro ⟨flag, _, _, s, o, last⟩
    exact ⟨flag, s, o, last⟩
  · rintro ⟨flag, s, o, rfl⟩
    exact ⟨flag, by simp [o], by simp [s], s, o, rfl⟩

def memberPlan (name flag : String) : List Scheduled :=
  [plain .dup, plain (.indexPath 0 Bool.false []),
   plain (.push Bool.false .bytes32 (.ref name)), plain .member,
   plain (.popeq .bit (.ref flag))]

def coords (name : String) : List Term := [.ref (name ++ "_x"), .ref (name ++ "_y")]

def keyPlan (name stored : String) : List Scheduled :=
  [plain .dup, plain (.indexPath 0 Bool.false [.ref name]),
   plain (.popeqFields .jubjubKey (coords stored))]

def schedule : List Scheduled :=
  [plain .dup, plain (.index 5 Bool.false),
    plain (.popeq (.bytes 1) (.cast .native (.ref "isInitialized")))] ++
  memberPlan "fromAddress" "ownerRegistered" ++ memberPlan "spenderId" "spenderRegistered" ++
  keyPlan "spenderId" "storedSpenderKey" ++ keyPlan "fromAddress" "storedOwnerKey"

theorem evaluate_reads {ctx : EvalContext} {env : EvalEnv}
    {owner spender : List Nat} {sk ok : List Scalar}
    (fromKey : evaluate ctx env (.ref "fromAddress") = some (.bytes 32 owner))
    (spenderKey : evaluate ctx env (.ref "spenderId") = some (.bytes 32 spender))
    (flag : evaluate ctx env (.cast .native (.ref "isInitialized")) = some (.native 1))
    (o : evaluate ctx env (.ref "ownerRegistered") = some (.bool Bool.true))
    (s : evaluate ctx env (.ref "spenderRegistered") = some (.bool Bool.true))
    (storedS : fields ctx env .jubjubKey (coords "storedSpenderKey") = some sk)
    (storedO : fields ctx env .jubjubKey (coords "storedOwnerKey") = some ok) :
    evaluateOperations ctx env schedule = some (ops owner spender sk ok) := by
  have ready : NativeState.boolean Bool.true = NativeState.sized 1 one := rfl
  have fits : (NativeState.sized 1 one).Fits := by decide
  simp [schedule, plain, memberPlan, keyPlan, evaluateOperations, evaluateScheduled, instantiate,
    key, fromKey, spenderKey, flag, o, s, storedS, storedO, aligned, ready, fits, ops, initialized,
    probe, loadKey]

def initFlag := "%input_isInitialized"
def ownerFlag := "%input_ownerRegistered"
def spenderFlag := "%input_spenderRegistered"
def sx := "%input_storedSpenderKey_x"
def sy := "%input_storedSpenderKey_y"
def ox := "%input_storedOwnerKey_x"
def oy := "%input_storedOwnerKey_y"

def imm (n : Nat) : Operand := .immediate (scalar n)
def keyWords (name : String) : List Operand :=
  [imm 1, imm 32, .reference ("%input__noctium_bytes32_" ++ name ++ "_high"),
    .reference ("%input__noctium_bytes32_" ++ name ++ "_low31")]

def fragment : Program :=
  let marker := imm (Field.modulus - 2)
  let a := keyWords "fromAddress"
  let b := keyWords "spenderId"
  let dup := Instruction.impact (imm 1) [imm 0x30]
  let root := Instruction.impact (imm 1) [imm 0x50, imm 1, imm 1, imm 0]
  let memberOp := Instruction.impact (imm 1) [imm 0x18]
  ⟨[.input .public initFlag, .boolean (.reference initFlag),
    .input .public ownerFlag, .boolean (.reference ownerFlag),
    .input .public spenderFlag, .boolean (.reference spenderFlag),
    .input .public sx, .input .public sy, .input .public ox, .input .public oy,
    .testEq (.reference initFlag) (imm 1) "%v277", .assert (.reference "%v277"),
    .testEq (.reference ownerFlag) (imm 1) "%v278", .assert (.reference "%v278"),
    .testEq (.reference spenderFlag) (imm 1) "%v279", .assert (.reference "%v279"),
    .testEq (.reference sx) (.reference "%v264") "%v280", .assert (.reference "%v280"),
    .testEq (.reference sy) (.reference "%v265") "%v281", .assert (.reference "%v281"),
    .testEq (.reference ox) (.reference "%v1") "%v282", .assert (.reference "%v282"),
    .testEq (.reference oy) (.reference "%v2") "%v283", .assert (.reference "%v283"),
    dup, .impact (imm 1) [imm 0x50, imm 1, imm 1, imm 5],
    .impact (imm 1) [imm 12, imm 1, imm 1, .reference initFlag],
    dup, root, .impact (imm 1) ([imm 16, imm 1] ++ a), memberOp,
    .select (.reference ownerFlag) (imm 1) (imm 0) "%v295",
    .impact (imm 1) [imm 12, imm 1, imm 1, .reference "%v295"],
    dup, root, .impact (imm 1) ([imm 16, imm 1] ++ b), memberOp,
    .select (.reference spenderFlag) (imm 1) (imm 0) "%v296",
    .impact (imm 1) [imm 12, imm 1, imm 1, .reference "%v296"],
    dup, .impact (imm 1) ([imm 0x51, imm 1, imm 1, imm 0] ++ b),
    .impact (imm 1) [imm 12, imm 2, marker, marker, .reference sx, .reference sy],
    dup, .impact (imm 1) ([imm 0x51, imm 1, imm 1, imm 0] ++ a),
    .impact (imm 1) [imm 12, imm 2, marker, marker, .reference ox, .reference oy]], 0, Bool.false⟩

def checkProjection (body plan : Array Lean.Json) : Except String Unit := do
  unless body.size == 669 && plan.size == 93 do throw "unexpected burnFrom size"
  let rows := body.extract 488 498 ++ body.extract 521 535 ++ body.extract 583 604
  let expected ← NativeRelationJson.arrayField (NativeRelationJson.encode fragment) "instructions"
  unless rows == expected do throw "burnFrom registration constraints differ"
  let decoded ← (plan.extract 26 45).toList.mapM decodeOperation
  unless decoded == schedule do throw "burnFrom registration operations differ"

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
      throw (IO.userError s!"accepted modified registration: {label}")
  let change := fun (i : Nat) key value => body.set! i (body[i]!.setObjVal! key (.str value))
  reject "uninitialized" (change 521 "b" "0x00") plan
  reject "unchecked spender" (change 526 "cond" "%v278") plan
  reject "substituted owner coordinate" (change 531 "b" "%v264") plan
  reject "wrong membership bit" (change 596 "bit" ownerFlag) plan
  reject "changed key wire order" (body.swapIfInBounds 494 495) plan
  reject "wrong initialization slot" body (plan.set! 27 (plan[27]!.setObjVal! "slot" (Lean.toJson 6)))
  reject "swapped accounts" body (plan.swapIfInBounds 31 36)
  reject "substituted key" body (plan.set! 41 plan[44]!)

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Registration
