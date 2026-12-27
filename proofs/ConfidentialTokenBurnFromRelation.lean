import proofs.ConfidentialTokenMintNativeMeaning

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation

open Noctium Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation (Row Kind Context defineWire readWire fieldOperands)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint littleEndian)
open Lean (Json)

/-- Reuse the mint row language without changing which rows mint admits. -/
inductive Step where
  | shared (row : Row)
  | pointNeg (src dst : String)
  | pointTest (a b dst : String)
  | toBytes (src dst : String)
  deriving Repr, DecidableEq

def caller := ["%input__noctium_bytes32_spenderId_high", "%input__noctium_bytes32_spenderId_low31"]

private def special (expectedCaller : List String) (ctx : Context) (inst : Instruction) : Except String (Step × Context) := do
  match inst with
  | .neg (.reference src) dst =>
    if ctx.lookup src == some .point then
      return (.pointNeg src dst, ← defineWire ctx .point dst)
    let _ ← readWire ctx .field src
    return (.shared (.scalar inst), ← defineWire ctx .field dst)
  | .testEq (.reference a) (.reference b) dst =>
    if ctx.lookup a == some .point then
      let _ ← readWire ctx .point b
      return (.pointTest a b dst, ← defineWire ctx .field dst)
    fieldOperands ctx [.reference a, .reference b]
    return (.shared (.scalar inst), ← defineWire ctx .field dst)
  | .testEq a b dst =>
    fieldOperands ctx [a, b]
    return (.shared (.scalar inst), ← defineWire ctx .field dst)
  | .output args =>
    ensure (args == expectedCaller.map Operand.reference) "unexpected burn return"
    fieldOperands ctx args
    return (.shared (.scalar inst), ctx)
  | _ => throw "unsupported burn instruction"

def decodeStep (expectedCaller : List String) (ctx : Context) (raw : Json) : Except String (Step × Context) := do
  match ← stringField raw "op" with
  | "to_bytes" =>
    exactFields raw ["op", "input", "output"]
    let src ← readWire ctx .field (← stringField raw "input")
    let dst ← stringField raw "output"
    return (.toBytes src dst, ← defineWire ctx .digest dst)
  | "neg" | "test_eq" | "output" => special expectedCaller ctx (← decodeInstruction raw)
  | _ =>
    let (row, next) ← ConfidentialTokenMintRelation.decodeRow ctx raw
    return (.shared row, next)

/-- Validate the complete root, wire types and definition order. A unique
terminal return supplies the two declared caller limbs. -/
def decodeFor (count : Nat) (expectedCaller : List String) (json : Json) : Except String (List Step) := do
  let fields ← json.getObj?
  let body ← arrayField json "instructions"
  ensure (expectedCaller.length == 2) "wrong caller arity"
  ensure (body.size == count) "unexpected burn instruction count"
  let header ← NativeRelationJson.decode (.obj (fields.insert "instructions" (.arr #[])))
  ensure (header.outputArity == 2 && header.communicationsCommitment) "wrong burn header"
  let mut ctx : Context := []
  let mut rows : List Step := []
  for raw in body do
    if let .shared (.scalar (.output _)) :: _ := rows then throw "row after burn return"
    let (row, next) ← decodeStep expectedCaller ctx raw
    ctx := next
    rows := row :: rows
  let .shared (.scalar (.output _)) :: _ := rows | throw "missing burn return"
  return rows.reverse

def decode := decodeFor 669 caller

def Holds (ctx : EvalContext) (hash : Hash) (w : Witness) : Step → Prop
  | .shared row => ConfidentialTokenMintNativeMeaning.Holds ctx hash w row
  | .pointNeg src dst =>
    ValidPoint ctx (w.point src) ∧ ctx.jubjub.neg (w.point src) = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .pointTest a b dst =>
    ValidPoint ctx (w.point a) ∧ ValidPoint ctx (w.point b) ∧
      w.native dst = bit (decide (w.point a = w.point b))
  | .toBytes src dst => w.digest dst = littleEndian (w.native src).val 32

def sharedRows (steps : List Step) : List Row :=
  steps.filterMap fun step => match step with
    | .shared row => some row
    | _ => none

/-- The emitted 669-row circuit exceeds the default 64 KiB limit. -/
def decodeBytes (bytes : ArtifactBytes.Bytes) : Except String (List Step) :=
  (ArtifactBytes.parseWithLimit (96 * 1024) bytes).bind decode

private def reject (expected : String) (json : Json) (i : Nat) (key : String) (replacement : Json) : IO Unit := do
  let fields ← IO.ofExcept json.getObj?
  let body ← IO.ofExcept (arrayField json "instructions")
  let some row := body[i]? | throw <| IO.userError "missing mutation target"
  let obj ← IO.ofExcept row.getObj?
  let changed := body.set! i (.obj (obj.insert key replacement))
  let .error message := decode (.obj (fields.insert "instructions" (.arr changed)))
    | throw <| IO.userError s!"accepted burnFrom mutation at {i}.{key}"
  unless message == expected do throw (IO.userError message)

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let json ← IO.ofExcept (ArtifactBytes.parseWithLimit (96 * 1024) bytes)
  let _ ← IO.ofExcept (decode json)
  let .error "duplicate JSON object key" :=
    ArtifactBytes.parseWithLimit (96 * 1024) ("{\"k\":1,\"k\":1}".toUTF8.data.toList)
    | throw <| IO.userError "duplicate key check failed"
  reject "wrong or unknown mint wire '%v155'" json 369 "a" (.str "%v155")
  reject "wrong or unknown mint wire '%input_value'" json 373 "b" (.str "%input_value")
  reject "invalid or repeated wire '%v148'" json 376 "output" (.str "%v148")
  reject "wrong or unknown mint wire '%v148'" json 381 "input" (.str "%v148")
  reject "missing, unknown or mismatched native JSON fields" json 381 "extra" .null
  reject "unexpected burn return" json 668 "vals" (.arr (caller.reverse.map Json.str).toArray)
  let fields ← IO.ofExcept json.getObj?
  let .error "wrong burn header" := decode (.obj (fields.insert "do_communications_commitment" (.bool Bool.false)))
    | throw <| IO.userError "accepted disabled commitment"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation
