import proofs.ConfidentialTokenPlanState
import Noctium.Verification.ArtifactBytes
import Noctium.Verification.ImpactWireDecoder
import Noctium.Verification.ImpactExpressionNode
import Noctium.Verification.ImpactScalarType
import Noctium.Verification.NativeRelationJson
import Noctium.Types.ValueSchema
import Noctium.Target

/-! Typed syntax of the mint Impact operation stream. The byte parser rejects
duplicate keys. The decoder keeps every operand and validates record layouts.
The independent schedule fixes the names, slots, bindings and order. This is
an identity check, with no claim about VM execution or circuit semantics. -/
namespace OpenZeppelinPort.ConfidentialTokenMintImpactPlan

open Lean Noctium.Verification
open Noctium (Ty TargetProfile)
open NativeRelationJson (arrayField exactFields stringField naturalField ensure)

inductive Term where
  | ref (name : String)
  | field (n : Nat)
  | bool (b : Bool)
  | uint (maximum value : Nat)
  | bytes32 (bytes : List Nat)
  | coordinate (index : Nat) (point : Term)
  | cast (ty : Ty) (value : Term)
  | uadd (maximum : Nat) (left right : Term)
  | usub (maximum : Nat) (left right : Term)
  | eq (left right : Term)
  | bind (name : String) (value body : Term)
  | select (condition yes no : Term)
  deriving DecidableEq, Repr

inductive Alignment where
  | field | bit | bytes32 | u64
  | bytes (width : Nat)
  deriving DecidableEq, Repr

/-- Each constructor fixes the declaration, field names in order and native leaves. -/
inductive RecordKind where
  | jubjubKey | pending | spendable | memo | escrow
  deriving DecidableEq, Repr

def RecordKind.fields : RecordKind → List String
  | .jubjubKey => ["x", "y"]
  | .pending | .spendable => ["c1x", "c1y", "c2x", "c2y"]
  | .memo => ["ephemeralX", "ephemeralY", "amount"]
  | .escrow => ["spenderCtC1X", "spenderCtC1Y", "spenderCtC2X", "spenderCtC2Y",
      "ownerCtC1X", "ownerCtC1Y", "ownerCtC2X", "ownerCtC2Y",
      "ownerMemoEphemeralX", "ownerMemoEphemeralY", "ownerMemoAmount"]

inductive Operation where
  | dup
  | index (slot : Nat) (pushPath : Bool)
  | indexPath (slot : Nat) (pushPath : Bool) (bytes32Keys : List Term)
  | push (storage : Bool) (alignment : Alignment) (expression : Term)
  | popeq (alignment : Alignment) (expression : Term)
  | pushFields (storage : Bool) (kind : RecordKind) (expressions : List Term)
  | popeqFields (kind : RecordKind) (expressions : List Term)
  | member
  | newMap
  | insert (depth : Nat)
  | addImmediate (amount : Nat)
  | listReset (slot : Nat) (bytes32Keys : List Term)
  | listPushFront (slot : Nat) (bytes32Keys : List Term) (kind : RecordKind)
      (expressions : List Term)
  deriving DecidableEq, Repr

structure Scheduled where
  guard : Option Term
  operation : Operation
  deriving DecidableEq, Repr

inductive Read where
  | scalar (name : String) (ty : Ty)
  | record (name : String) (kind : RecordKind) (components : List (String × Ty))
  deriving DecidableEq, Repr

structure Plan where
  callInputs : List String
  reads : List Read
  guards : List Term
  operations : List Scheduled
  deriving DecidableEq, Repr

private def decimal (text : String) (limit : Nat) : Except String Nat := do
  let some n := ImpactDecimal.parseCanonical text | throw "noncanonical mint decimal"
  ensure (n ≤ limit) "mint decimal exceeds type bound"
  return n

private def scalarType (name : String) : Except String Ty := do
  let some ty := ImpactScalarType.parseScalarTypeName name | throw "unknown mint scalar type"
  return ty

/-- The mint subset adds point coordinates and Bytes32 to the scalar decoder.
Only single lets are emitted. The distinct lets encoding is outside this fragment. -/
private def expression : Nat → Json → Except String Term
  | 0, _ => throw "mint expression depth exceeded"
  | fuel + 1, raw => do
    match ← stringField raw "tag" with
    | "jubjubCoordinate" =>
      exactFields raw ["tag", "index", "point"]
      let index ← naturalField raw "index"
      ensure (index < 2) "invalid Jubjub coordinate"
      return .coordinate index (← expression fuel (← raw.getObjVal? "point"))
    | "bytes32Literal" =>
      exactFields raw ["tag", "values"]
      let bytes ← (← arrayField raw "values").toList.mapM Json.getNat?
      ensure (bytes.length == 32 && bytes.all (· < 256)) "invalid Bytes32 literal"
      return .bytes32 bytes
    | "lets" => throw "expected a single mint let"
    | _ =>
      match ← ImpactExpressionNode.decode raw with
      | .reference name => return .ref name
      | .native text => return .field (← decimal text (Noctium.Field.modulus - 1))
      | .bool flag => return .bool flag
      | .uint maxText text =>
        let maximum ← decimal maxText Noctium.ScalarPolicy.maxUint
        return .uint maximum (← decimal text maximum)
      | .cast name body => return .cast (← scalarType name) (← expression fuel body)
      | .binary .eq left right =>
        return .eq (← expression fuel left) (← expression fuel right)
      | .unsigned .add maxText left right =>
        return .uadd (← decimal maxText Noctium.ScalarPolicy.maxUint)
          (← expression fuel left) (← expression fuel right)
      | .unsigned .sub maxText left right =>
        return .usub (← decimal maxText Noctium.ScalarPolicy.maxUint)
          (← expression fuel left) (← expression fuel right)
      | .bind [(name, value)] body =>
        return .bind name (← expression fuel value) (← expression fuel body)
      | .select condition yes no =>
        return .select (← expression fuel condition) (← expression fuel yes) (← expression fuel no)
      | _ => throw "unsupported mint expression"

private def schema (raw : Json) : Except String RecordKind := do
  let id ← stringField (← raw.getObjVal? "layout") "id"
  let kind : RecordKind ← match id with
    | "OpenZeppelinPort.ConfidentialToken.JubjubKey" => pure .jubjubKey
    | "OpenZeppelinPort.ConfidentialToken.PendingCiphertext" => pure .pending
    | "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext" => pure .spendable
    | "OpenZeppelinPort.ConfidentialToken.Memo" => pure .memo
    | "OpenZeppelinPort.ConfidentialToken.EscrowEntry" => pure .escrow
    | _ => throw "unknown mint record"
  let fields := kind.fields.map fun name => ({name, type := .scalar .native} : Noctium.Types.Field)
  let env : Noctium.Types.CompositeEnv := {structures := [{id, fields}]}
  let .ok checked := Noctium.Types.compileType env (.structure id) | throw "invalid mint record type"
  ensure (raw == (← Noctium.Types.schemaJson checked)) "invalid mint layout, counts or fingerprint"
  return kind

private def recordArgs (raw : Json) : Except String (RecordKind × List Term) := do
  let kind ← schema (← raw.getObjVal? "schema")
  let args ← (← arrayField raw "expressions").toList.mapM (expression 8)
  ensure (kind.fields.length == args.length) "mint record arity mismatch"
  return (kind, args)

private def keys (raw : Json) : Except String (List Term) := do
  (← arrayField raw "keys").toList.mapM fun key => do
    exactFields key ["alignment", "expression"]
    ensure ((← stringField key "alignment") == "bytes32") "expected a Bytes32 key"
    expression 8 (← key.getObjVal? "expression")

private def u32 (raw : Json) (name : String) : Except String Nat := do
  let n ← naturalField raw name
  ensure (n < 2 ^ 32) "mint operand exceeds u32"
  return n

private def alignment : String → Except String Alignment
  | "field" => pure .field
  | "bit" => pure .bit
  | "bytes32" => pure .bytes32
  | "u64" => pure .u64
  | "bytes:1" => pure (.bytes 1)
  | "bytes:16" => pure (.bytes 16)
  | _ => throw "unsupported mint alignment"

private def bare (raw : Json) : Except String Operation := do
  let tag ← stringField raw "op"
  match tag with
  | "new" =>
    exactFields raw ["op"]
    return .newMap
  | "indexPath" =>
    exactFields raw ["op", "slot", "pushPath", "keys"]
    return .indexPath (← u32 raw "slot") (← raw.getObjValAs? Bool "pushPath") (← keys raw)
  | "addImmediate" =>
    exactFields raw ["op", "amount"]
    return .addImmediate (← u32 raw "amount")
  | "listReset" =>
    exactFields raw ["op", "slot", "keys"]
    return .listReset (← u32 raw "slot") (← keys raw)
  | "listPushFront" =>
    exactFields raw ["op", "slot", "keys", "schema", "expressions"]
    let (kind, args) ← recordArgs raw
    return .listPushFront (← u32 raw "slot") (← keys raw) kind args
  | "pushFields" =>
    exactFields raw ["op", "storage", "schema", "expressions"]
    let (kind, args) ← recordArgs raw
    return .pushFields (← raw.getObjValAs? Bool "storage") kind args
  | "popeqFields" =>
    exactFields raw ["op", "schema", "expressions"]
    let (kind, args) ← recordArgs raw
    return .popeqFields kind args
  | "push" =>
    exactFields raw ["op", "storage", "alignment", "expression"]
    return .push (← raw.getObjValAs? Bool "storage") (← alignment (← stringField raw "alignment"))
      (← expression 8 (← raw.getObjVal? "expression"))
  | "popeq" =>
    exactFields raw ["op", "alignment", "expression"]
    return .popeq (← alignment (← stringField raw "alignment"))
      (← expression 8 (← raw.getObjVal? "expression"))
  | _ =>
    match ← ImpactWireDecoder.decodeBareOperation raw with
    | .dup => return .dup
    | .index slot pushPath none => return .index slot pushPath
    | .member => return .member
    | .insert n => return .insert n
    | _ => throw "unsupported mint operation"

def decodeOperation (raw : Json) : Except String Scheduled := do
  if (← stringField raw "op") == "guarded" then
    exactFields raw ["op", "guard", "operation"]
    return ⟨some (← expression 8 (← raw.getObjVal? "guard")), ← bare (← raw.getObjVal? "operation")⟩
  return ⟨none, ← bare raw⟩

private def component (raw : Json) : Except String (String × Ty) := do
  exactFields raw ["name", "type"]
  return (← stringField raw "name", ← scalarType (← stringField raw "type"))

def readDecl (raw : Json) : Except String Read := do
  if (← stringField raw "type") == "Composite" then
    exactFields raw ["name", "type", "components", "schema"]
    let kind ← schema (← raw.getObjVal? "schema")
    let components ← (← arrayField raw "components").toList.mapM component
    ensure (components.length == kind.fields.length) "wrong mint read arity"
    return .record (← stringField raw "name") kind components
  let (name, ty) ← component raw
  return .scalar name ty

def decodeGuard (raw : Json) : Except String Term := expression 8 raw

/-- Check the state declarations and decode the operation schedule and binding tables. -/
def decode (raw : Json) : Except String Plan := do
  exactFields raw ["schemaVersion", "target", "targetProfile", "contractName", "entrypoint",
    "nativeCircuitFile", "callInputs", "reads", "guards", "operations", "stateLayout",
    "state", "constructor", "circuit"]
  let profile ← (← raw.getObjValAs? TargetProfile "targetProfile").validate
  ensure (profile.name == "midnight-ledger-10-zkir-4.0.0-rc.2" &&
    (← stringField raw "target") == profile.name &&
    (← raw.getObjVal? "targetProfile") == toJson profile &&
    ConfidentialTokenPlanState.validHeader raw &&
    (← stringField raw "contractName") == "OpenZeppelinPort.ConfidentialToken" &&
    (← stringField raw "entrypoint") == "mint" &&
    (← stringField raw "nativeCircuitFile") == "OpenZeppelinPort.ConfidentialToken.mint.zkir")
    "incorrect mint operation identity"
  return {
    callInputs := ← (← arrayField raw "callInputs").toList.mapM Json.getStr?
    reads := ← (← arrayField raw "reads").toList.mapM readDecl
    guards := ← (← arrayField raw "guards").toList.mapM decodeGuard
    operations := ← (← arrayField raw "operations").toList.mapM decodeOperation
  }


def plain (op : Operation) : Scheduled := ⟨none, op⟩

def guardName (size : Nat) : String :=
  "_noctium_activity_guard_" ++ String.ofList (List.replicate size 'x')

def absent (name : String) (size : Nat) : Term :=
  .bind (guardName size) (.bool true) (.select (.ref (guardName size))
    (.eq (.ref name) (.bool false)) (.bool false))

def guardedRecipient (condition : Term) (size : Nat) : Term :=
  .bind (guardName size) condition (.select (.ref (guardName size))
    (.ref "recipient") (.bytes32 (List.replicate 32 0)))

def memoMissing := absent "memoListPresent" 16
def epochMissing := absent "epochPresent" 13

def previous := ["previousC1X", "previousC1Y", "previousC2X", "previousC2Y"]
def pendingNames := RecordKind.pending.fields.map ("previousPending_" ++ ·)
def keyNames := ["recipientKey_x", "recipientKey_y"]
def inputX : Term := .coordinate 0 (.ref "recipientPk")
def inputY : Term := .coordinate 1 (.ref "recipientPk")

def publicBindings : List Scheduled :=
  ([inputX, inputY] ++ previous.map Term.ref ++ [Term.cast .native (.ref "epoch")]).flatMap
    (fun e => [plain (.push false .field e), plain (.popeq .field e)])

def membership (slot : Nat) (name : String) : List Scheduled :=
  [plain .dup, plain (.indexPath slot false []), plain (.push false .bytes32 (.ref "recipient")),
   plain .member, plain (.popeq .bit (.ref name))]

def loadRecord (slot : Nat) (kind : RecordKind) (fields : List String) : List Scheduled :=
  [plain .dup, plain (.indexPath slot false [.ref "recipient"]),
   plain (.popeqFields kind (fields.map Term.ref))]

def supplySuffix : List Scheduled :=
  let sum := Term.uadd (2 * (2 ^ 128 - 1)) (.ref "oldSupply") (.ref "value")
  [plain .dup, plain (.index 6 false),
   plain (.popeq (.bytes 16) (.cast .native (.ref "oldSupply"))),
   plain (.push false (.bytes 1) (.field 6)),
   plain (.push true (.bytes 16) (.cast .native (.cast (.uint (2 ^ 128 - 1)) sum))),
   plain (.insert 1)]

/-- Independent specification of the ordered instructions, including all
five guarded operations and the guards inside the selected Bytes32 operands. -/
def operations : List Scheduled :=
  publicBindings ++
  [plain .dup, plain (.index 5 false),
    plain (.popeq (.bytes 1) (.cast .native (.ref "isInitialized")))] ++
  membership 0 "registered" ++
  loadRecord 0 .jubjubKey keyNames ++ loadRecord 2 .pending pendingNames ++
  membership 3 "memoListPresent" ++
  [⟨some memoMissing, .listReset 3 [guardedRecipient memoMissing 41]⟩] ++
  membership 4 "epochPresent" ++
  [⟨some epochMissing, .indexPath 4 true []⟩,
   ⟨some epochMissing, .push false .bytes32 (guardedRecipient epochMissing 38)⟩,
   ⟨some epochMissing, .push true .u64 (.uint (2 ^ 64 - 1) 0)⟩,
   ⟨some epochMissing, .insert 2⟩,
   plain (.indexPath 4 true [.ref "recipient"]), plain (.addImmediate 1), plain (.insert 2),
   plain .dup, plain (.indexPath 4 false [.ref "recipient"]),
   plain (.popeq .u64 (.ref "actualEpoch")),
   plain (.listPushFront 3 [.ref "recipient"] .memo
    [.ref "result.memoX", .ref "result.memoY", .ref "result.memoAmount"]),
   plain (.indexPath 2 true []), plain (.push false .bytes32 (.ref "recipient")),
   plain (.pushFields true .pending
    [.ref "result.nextC1X", .ref "result.nextC1Y", .ref "result.nextC2X", .ref "result.nextC2Y"]),
   plain (.insert 2)] ++ supplySuffix

def nativeFields (names : List String) : List (String × Ty) :=
  names.map (fun name => (name, .native))

def expected : Plan := {
  callInputs := ["recipient", "value"]
  reads := (["_noctium_jubjub_point_recipientPk_0", "_noctium_jubjub_point_recipientPk_1"] ++
      previous).map (fun name => .scalar name .native) ++
    [.scalar "epoch" (.uint (2 ^ 64 - 1)),
      .scalar "isInitialized" .bool, .scalar "registered" .bool,
      .record "recipientKey" .jubjubKey (nativeFields keyNames),
      .record "previousPending" .pending (nativeFields pendingNames),
      .scalar "memoListPresent" .bool, .scalar "epochPresent" .bool,
      .scalar "actualEpoch" (.uint (2 ^ 64 - 1)), .scalar "oldSupply" (.uint (2 ^ 128 - 1))]
  guards := [.eq (.ref "isInitialized") (.bool true), .eq (.ref "registered") (.bool true),
    .eq (.ref "recipientKey_x") inputX, .eq (.ref "recipientKey_y") inputY] ++
    (pendingNames.zip previous).map (fun pair => .eq (.ref pair.1) (.ref pair.2)) ++
    [.eq (.ref "actualEpoch") (.ref "epoch")]
  operations
}

def check (bytes : ArtifactBytes.Bytes) : Bool :=
  decide (((ArtifactBytes.parse bytes).bind decode).toOption = some expected)

/-- Acceptance fixes all typed operands and their order on the parsed bytes. -/
theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧
    decode (ArtifactBytes.tree bytes) = .ok expected := by
  apply ArtifactBytes.validated_tree
  unfold check at checked
  cases h : (ArtifactBytes.parse bytes).bind decode <;> simp_all [Except.toOption]

theorem checked_schedule {bytes : ArtifactBytes.Bytes} {plan : Plan}
    (checked : check bytes = true) (decoded : decode (ArtifactBytes.tree bytes) = .ok plan) :
    plan.operations.length = 60 ∧ plan.operations.drop 54 = supplySuffix ∧
    plan.reads.length = 15 ∧ plan.guards.length = 9 := by
  rw [(check_sound checked).2] at decoded
  cases decoded
  exact ⟨rfl, rfl, rfl, rfl⟩


private def replaceField (raw : Json) (key : String) (value : Json) : Except String Json := do
  return .obj ((← raw.getObj?).insert key value)

private def comparePlan (plan : Plan) : Except String Unit := do
  unless plan.callInputs = expected.callInputs do throw "mint call inputs differ"
  unless plan.reads = expected.reads do throw "mint reads differ"
  unless plan.guards = expected.guards do throw "mint guards differ"
  unless plan.operations = expected.operations do throw "mint operations differ"

private def rejectChanged (raw : Json) (name : String)
    (reason : String := "mint operations differ") : IO Unit := do
  let bytes := raw.compress.toUTF8.data.toList
  let changed ← IO.ofExcept ((ArtifactBytes.parse bytes).bind decode)
  let .error message := comparePlan changed | throw (IO.userError s!"unchanged mint {name}")
  unless message == reason do throw (IO.userError s!"wrong mint refusal for {name}: {message}")
  if check bytes then throw (IO.userError s!"accepted altered mint {name}")

private def rejectMalformed (op : Json) (name reason : String) : IO Unit := do
  let .error message := decodeOperation op | throw (IO.userError s!"accepted malformed mint {name}")
  unless message == reason do throw (IO.userError s!"wrong mint refusal for {name}: {message}")

/-- Exercise the real file, every instruction's field boundary, malformed
nested values and well-formed changes to the observed schedule. -/
def run (impactPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile impactPath).data.toList
  let raw ← IO.ofExcept (ArtifactBytes.parse bytes)
  let parsed ← IO.ofExcept (decode raw)
  unless check bytes && parsed.operations.length == 60 do
    throw (IO.userError "mint Impact schedule mismatch")
  let ops ← IO.ofExcept (arrayField raw "operations")
  for op in ops do
    let tag ← IO.ofExcept (stringField op "op")
    let reason := if ["dup", "member", "index", "insert"].contains tag then
      "missing or unknown Impact operation fields"
    else "missing, unknown or mismatched native JSON fields"
    rejectMalformed (← IO.ofExcept (replaceField op "unexpected" .null)) "operation field" reason
  let reset ← IO.ofExcept (ops[33]!.getObjVal? "operation")
  let path ← IO.ofExcept (arrayField reset "keys")
  let expr ← IO.ofExcept (path[0]!.getObjVal? "expression")
  let invalidPath ← IO.ofExcept (replaceField path[0]! "expression"
    (← IO.ofExcept (replaceField expr "body" .null)))
  let badReset ← IO.ofExcept (replaceField reset "keys" (.arr #[invalidPath]))
  rejectMalformed (← IO.ofExcept (replaceField ops[33]! "operation" badReset)) "guarded key" "object expected"
  rejectMalformed (← IO.ofExcept (replaceField ops[39]! "operation" ops[40]!)) "nested guard" "unsupported scalar Impact operation"
  rejectMalformed (← IO.ofExcept (replaceField ops[23]! "slot" (toJson (2 ^ 32 : Nat)))) "slot" "mint operand exceeds u32"
  let record ← IO.ofExcept (ops[49]!.getObjVal? "schema")
  let badSchema ← IO.ofExcept (replaceField record "typeFingerprint" (.str "other"))
  rejectMalformed (← IO.ofExcept (replaceField ops[49]! "schema" badSchema)) "record fingerprint" "invalid mint layout, counts or fingerprint"
  rejectMalformed (← IO.ofExcept (replaceField ops[49]! "expressions" (.arr #[]))) "arity" "mint record arity mismatch"
  let entries ← IO.ofExcept (arrayField raw "reads")
  let guards ← IO.ofExcept (arrayField raw "guards")
  IO.ofExcept (NativeRelationJson.refuseStateChanges (fun changed => (decode changed).isOk) raw)
  rejectChanged (← IO.ofExcept (replaceField raw "callInputs" (toJson ["value", "recipient"])))
    "call inputs" "mint call inputs differ"
  rejectChanged (← IO.ofExcept (replaceField raw "reads" (.arr (entries.swapIfInBounds 0 1))))
    "read order" "mint reads differ"
  rejectChanged (← IO.ofExcept (replaceField raw "guards" (.arr guards.pop))) "epoch guard" "mint guards differ"
  rejectChanged (← IO.ofExcept (replaceField raw "operations" (.arr ops.pop))) "final insert"
  rejectChanged (← IO.ofExcept (replaceField raw "operations" (.arr (ops.swapIfInBounds 44 45))))
    "increment order"
  let changeOp := fun (i : Nat) (op : Json) (name : String) => do
    rejectChanged (← IO.ofExcept (replaceField raw "operations" (.arr (ops.setIfInBounds i op)))) name
  changeOp 33 reset "removed reset guard"
  changeOp 39 (← IO.ofExcept (replaceField ops[39]! "guard" (← IO.ofExcept (ops[33]!.getObjVal? "guard"))))
    "substituted epoch guard"
  changeOp 47 (← IO.ofExcept (replaceField ops[47]! "slot" (toJson 3))) "counter path"
  changeOp 44 (← IO.ofExcept (replaceField ops[44]! "amount" (toJson 2))) "epoch increment"
  let fields ← IO.ofExcept (arrayField ops[52]! "expressions")
  changeOp 52 (← IO.ofExcept (replaceField ops[52]! "expressions" (.arr (fields.swapIfInBounds 0 1))))
    "pending field order"
  changeOp 58 (← IO.ofExcept (replaceField ops[58]! "storage" (.bool false))) "supply storage"

end OpenZeppelinPort.ConfidentialTokenMintImpactPlan
