import Noctium.Frontend
import Noctium.Compiler
import Noctium.Verification.ImpactTranscriptWidth

/-! Root paths against Compact's `batch` in `determine-ledger-paths.ss`, and the limits of a
nested root. -/

open scoped Noctium
open Noctium Noctium.Backend

namespace StateLayoutPaths

inductive Node where
  | field (slot : Nat)
  | segment (nodes : List Node)

/-- Cut a list in groups of fifteen from its end. -/
private def cut (fuel : Nat) (nodes : List Node) : List Node :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if nodes.length ≤ 15 then [.segment nodes]
    else cut fuel (nodes.take (nodes.length - 15)) ++ [.segment (nodes.drop (nodes.length - 15))]

private def batch (fuel : Nat) (nodes : List Node) : List Node :=
  match fuel with
  | 0 => nodes
  | fuel + 1 => if nodes.length ≤ 15 then nodes else batch fuel (cut nodes.length nodes)

private partial def paths (above : List Nat) (nodes : List Node) : List (Nat × List Nat) :=
  nodes.zipIdx.flatMap fun (node, index) => match node with
    | .field slot => [(slot, above ++ [index])]
    | .segment below => paths (above ++ [index]) below

private def agrees (total : Nat) : _root_.Bool :=
  paths [] (batch 3 ((List.range total).map .field)) ==
    (List.range total).map fun slot => (slot, Impact.rootPath total slot)

#guard [0, 1, 15, 16, 17, 30, 31, 32, 225, 226, 227, 240, 241, 255, 256, 257, 300, 3375].all agrees
#guard Impact.rootPath 257 255 == [1, 14, 13]
#guard Impact.rootPath 257 256 == [1, 14, 14]
#guard Impact.rootPath 3375 3374 == [14, 14, 14]
#guard Impact.rootPath 16 0 == [0, 0]
#guard Impact.rootPath 16 1 == [1, 0]

/- Compact stores a Curve25519 scalar in 26 and 7 bytes and every other scalar in 24 and 8. -/
#guard (Foreign.Kind.scalar .curve25519).fieldWidths == [some 26, some 7]
#guard (Foreign.Kind.scalar .secp256k1).fieldWidths == [some 24, some 8]

noctium_circuit pathInputs where
  public key : UInt 8
  public value : Native
end

/- A constant map key has the width of a slot. Only the root slots may change. -/
noctium_contract ConstantKey where
  map table : UInt 8 => Native
  cell last : Native
  entry store uses pathInputs where
    insert table[3] := value
    write last := value
  end
end

private def padded (count : Nat) : List StateDecl :=
  ConstantKey.state ++ (List.range count).map fun index =>
    {name := s!"pad{index}", kind := .cell .native}

/-- The groups after the four that bind the two public inputs. -/
private def groups (count : Nat) : Option (List (List Impact.Scalar)) := do
  let entrypoint ← ConstantKey.entrypoints.head?
  let plan ← (Impact.lowerLedger (padded count) entrypoint).toOption
  pure (plan.fieldGroups.drop 4)

private def key (number : Nat) : List Nat := [1, 1, number]

private def literals (fields : List Impact.Scalar) : List Nat := fields.filterMap fun
  | .native number | .cast _ (.uint _ number) => some number
  | _ => none

#guard literals Impact.Op.newMap.fields == [0x05]
#guard literals Impact.Op.member.fields == [0x18]

-- Two fields: open the Map, push its key, insert two levels, then write the root Cell.
#guard (groups 0).map (·.map literals) == some [
  [0x70] ++ key 0, [0x10, 1] ++ key 3, [0x11, 1, 1, Field.modulus - 2], [0x92],
  [0x10, 1] ++ key 1, [0x11, 1, 1, Field.modulus - 2], [0x91]]
-- Seventeen fields: both paths have one more key and both insertions one more level.
#guard (groups 15).map (·.map literals) == some [
  [0x71] ++ key 0 ++ key 0, [0x10, 1] ++ key 3, [0x11, 1, 1, Field.modulus - 2], [0x93],
  [0x70] ++ key 0, [0x10, 1] ++ key 1, [0x11, 1, 1, Field.modulus - 2], [0x92]]

private def refusal (count : Nat) : Option String := do
  let entrypoint ← ConstantKey.entrypoints.head?
  match Impact.lowerLedger (padded count) entrypoint with
  | .ok _ => none
  | .error diagnostic => some diagnostic.message

#guard (refusal 3373).isNone
#guard refusal 3374 == some "a contract has 3376 ledger fields; the limit is 3375"

private def checkedLayout (count : Nat) (ty : Ty) : Except String Lean.Json := do
  let state := padded (count - ConstantKey.state.length - 1) ++ [{name := "extra", kind := .cell ty}]
  let some entrypoint := ConstantKey.entrypoints.head? | throw "missing entrypoint"
  let plan ← (Impact.lowerLedger state entrypoint).mapError (·.message)
  Compiler.nativePlanJsonChecked .current ``ConstantKey state none entrypoint plan

#guard (checkedLayout 14 .opaqueBytes).isOk
#guard match checkedLayout 15 .opaqueBytes with
  | .error message => message == "a contract storing OpaqueBytes has at most 14 ledger fields"
  | .ok _ => Bool.false
#guard (checkedLayout 15 .native).isOk

end StateLayoutPaths

namespace StateLayoutPaths

private def nestedGroups (ops : List Impact.Op) : Option (List (List Nat)) := do
  let plan : Impact.Plan := {operations := ops}
  let nested ← (plan.nestRoot 226).toOption
  pure (nested.fieldGroups.map literals)

#guard nestedGroups [.mapIndex 224 (.sized 2 (.native 513))] ==
  some [[0x53] ++ key 1 ++ key 14 ++ key 13 ++ [1, 2, 513]]

private def rootWrite (total slot : Nat) : Option (List (List Nat)) := do
  let logical : Impact.Plan := {
    operations := [.push (Impact.slotKey slot), .push (.field (.native 8)) Bool.true, .insert 1]}
  pure ((← (logical.nestRoot total).toOption).fieldGroups.map literals)

#guard rootWrite 257 256 == some [[0x71] ++ key 1 ++ key 14, [0x10, 1] ++ key 14,
  [0x11, 1, 1, Field.modulus - 2, 8], [0x93]]
#guard rootWrite 3375 3374 == some [[0x71] ++ key 14 ++ key 14, [0x10, 1] ++ key 14,
  [0x11, 1, 1, Field.modulus - 2, 8], [0x93]]

private def nestedWrite : Impact.Plan := {
  operations := [.push (Impact.slotKey 224), .push (.field (.native 8)) Bool.true, .insert 1, .checkpoint]
  activityGuards := [some (.ref "write"), some (.ref "write"), some (.ref "write"), none]}

#guard match nestedWrite.nestRoot 226 with
  | .ok plan =>
    plan.fieldGroups.map literals == [[0x71] ++ key 1 ++ key 14, [0x10, 1] ++ key 13,
      [0x11, 1, 1, Field.modulus - 2, 8], [0x93], [0xff]] &&
    (plan.activityGuards.map fun guard => match guard with
      | some (.ref name) => name
      | none => "-"
      | _ => "?") == ["write", "write", "write", "write", "-"]
  | .error _ => Bool.false

private def nestedError (ops : List Impact.Op) : Option String :=
  match Impact.Plan.nestRoot 226 {operations := ops} with
  | .error message => some message
  | .ok _ => none

private def deepRead (keys : Nat) : Impact.Op :=
  .indexPath 224 Bool.false (List.replicate keys (Impact.slotKey 3))

#guard (nestedGroups [deepRead 11]).map (·.map List.head?) == some [some 0x5d]
#guard (nestedGroups [deepRead 13]).map (·.map List.head?) == some [some 0x5f]
#guard nestedError [deepRead 14] ==
  some "storage path at instruction 0 exceeds the native operand limit of 15"
#guard (nestedError [.merkleTreeResetHistoryAt 224 4 (List.replicate 10 (Impact.slotKey 3))]).isNone
#guard nestedError [.merkleTreeResetHistoryAt 224 4 (List.replicate 11 (Impact.slotKey 3))] ==
  some "storage path at instruction 7 exceeds the native operand limit of 15"
#guard (nestedError [.insert 13]).isNone
#guard nestedError [.insert 14] ==
  some "an insertion in a root with 226 fields spans 16 levels; the limit is 15"
#guard nestedError [.insert 1] == some "a root write does not start with its slot"

end StateLayoutPaths

namespace StateLayoutPaths

private def operandRefusal {α : Type} (result : Except String α) (position : Nat) : _root_.Bool :=
  match result with
  | .error message => message == s!"storage path at instruction {position} exceeds the native operand limit of 15"
  | .ok _ => Bool.false

private def rejectsPath (op : Impact.Op) (position : Nat) : _root_.Bool :=
  operandRefusal (Impact.Plan.nestRoot 1 {operations := [op]}) position

private def acceptsPath (op : Impact.Op) : _root_.Bool :=
  let plan : Impact.Plan := {operations := [op]}
  (plan.nestRoot 1).isOk

private def pathKeys (n : Nat) := List.replicate n (Impact.slotKey 3)

#guard acceptsPath (.insert 15)
#guard rejectsPath (.insert 16) 0
#guard acceptsPath (.indexPath 0 Bool.true (pathKeys 15))
#guard rejectsPath (.indexPath 0 Bool.true (pathKeys 16)) 0
#guard acceptsPath (.indexRecordPath 0 .null [] (pathKeys 14))
#guard rejectsPath (.indexRecordPath 0 .null [] (pathKeys 15)) 0
#guard acceptsPath (.listPushFront 0 (pathKeys 13) .null [])
#guard rejectsPath (.listPushFront 0 (pathKeys 14) .null []) 12
#guard acceptsPath (.merkleTreeResetHistoryAt 0 4 (pathKeys 12))
#guard rejectsPath (.merkleTreeResetHistoryAt 0 4 (pathKeys 13)) 7
#guard (Impact.Op.insert 16).fields.isEmpty
#guard Verification.ImpactTranscriptWidth.operationWidth (fun _ => none) (.insert 15) == some 1
#guard Verification.ImpactTranscriptWidth.operationWidth (fun _ => none) (.insert 16) == none

example {state : List StateDecl} {call : Entrypoint} {plan : Impact.Plan} {levels : Nat}
    (lowered : Impact.lower state call = .ok plan)
    (inside : Impact.Op.insert levels ∈ plan.operations) : levels < 16 :=
  Verification.ImpactTranscriptWidth.insert_levels_bound
    (Impact.Plan.validate_operands (Impact.lower_validated state call plan lowered)) inside

example {state : List StateDecl} {call : Entrypoint} {nested : Impact.Plan} {levels : Nat}
    (lowered : Impact.lowerLedger state call = .ok nested)
    (inside : Impact.Op.insert levels ∈ nested.operations) : levels < 16 :=
  Verification.ImpactTranscriptWidth.insert_levels_bound (Impact.lowerLedger_operands lowered) inside

#guard (Impact.Op.indexPath 0 Bool.false (pathKeys 16)).fields.isEmpty

private def atLimit (op : List Impact.Aligned → Impact.Op) (limit position : Nat) : _root_.Bool :=
  acceptsPath (op (pathKeys limit)) && rejectsPath (op (pathKeys (limit + 1))) position

#guard atLimit (fun keys => .numberedInsert 0 keys (Impact.slotKey 1) Bool.true) 14 15
#guard atLimit (fun keys => .counterBound 0 keys .raiseTo (.ref "threshold")) 14 8
#guard atLimit (fun keys => .merkleTreeInsertHashAt 0 4 Bool.true keys (.ref "hash")) 13 16
#guard atLimit (fun keys => .merkleTreeInsertHashAt 0 4 Bool.false keys (.ref "hash")) 13 9
#guard atLimit (fun keys => .merkleTreeInsertHashIndexAt 0 4 Bool.false keys (.ref "hash") (.ref "index")) 14 17
#guard atLimit (fun keys => .merkleTreeResetAt 0 4 Bool.false keys Bool.false) 14 3
#guard atLimit (.listPopFront 0) 14 6
#guard atLimit (.listReset 0) 14 3
#guard atLimit (.mapRemove 0) 15 3
#guard atLimit (fun keys => .mapRemoveRecord 0 .null keys []) 14 3
#guard atLimit (fun keys => .mapSize 0 keys (.ref "count")) 15 1
#guard (Impact.operandGroup 3 16).isEmpty
#guard (Impact.operandGroup 4 16).isEmpty
#guard literals (Impact.operandGroup 3 15) == [0x3f]
#guard literals (Impact.operandGroup 4 15) == [0x4f]

private def checkedInsert (levels : Nat) : Except String Lean.Json := do
  let some ep := ConstantKey.entrypoints.head? | throw "missing entrypoint"
  Compiler.nativePlanJsonChecked .current ``ConstantKey ConstantKey.state none ep
    {operations := [.insert levels]}

#guard (checkedInsert 15).isOk
#guard operandRefusal (checkedInsert 16) 0

private def logicalInsertBoundary : _root_.Bool :=
  let valid : Impact.Plan := {operations := [.insert 15]}
  let invalid : Impact.Plan := {operations := [.insert 16]}
  ConstantKey.entrypoints.any fun ep =>
    (valid.validate ep).isOk && (valid.validateWithCapabilities ep Capabilities.crypto).isOk &&
    operandRefusal (invalid.validate ep) 0 &&
    operandRefusal (invalid.validateWithCapabilities ep Capabilities.crypto) 0

#guard logicalInsertBoundary

private def refusesEmpty (op : Impact.Op) : _root_.Bool :=
  let plan : Impact.Plan := {operations := [.dup, op]}
  let refused {α : Type} (result : Except String α) : _root_.Bool := match result with
    | .error message => message == "operation 1 has no ledger instruction"
    | .ok _ => Bool.false
  refused plan.checkOperands &&
    ConstantKey.entrypoints.any fun ep => refused (plan.validate ep) &&
      refused (Compiler.nativePlanJsonChecked .current ``ConstantKey ConstantKey.state none ep plan)

#guard refusesEmpty (.mapRemove 7 [])
#guard refusesEmpty (.merkleTreeResetAt 7 4 Bool.true [])
#guard (Impact.Plan.checkOperands {operations := [.mapRemove 7 [Impact.slotKey 1]]}).isOk

private def scheduled (guards : Nat) : Except String Lean.Json := do
  let some ep := ConstantKey.entrypoints.head? | throw "missing entrypoint"
  Compiler.nativePlanJsonChecked .current ``ConstantKey ConstantKey.state none ep {
    operations := [.checkpoint, .checkpoint]
    activityGuards := List.replicate guards (some (.bool Bool.false)) }

private def refusesSchedule (guards : Nat) : _root_.Bool := match scheduled guards with
  | .error message => message == "native activity guard schedule length mismatch"
  | .ok _ => Bool.false

#guard (scheduled 0).isOk
#guard refusesSchedule 1
#guard (scheduled 2).isOk
#guard refusesSchedule 3

private def refusesSize (op : Impact.Op) : _root_.Bool :=
  match Impact.Plan.checkOperands {operations := [.dup, op]} with
  | .error message => message == "operation 1 stores a value of 2^32 or more bytes or fields"
  | .ok _ => Bool.false

private def wide (length : Nat) : Impact.Aligned := .bytes length (.ref "wide")
private def validatorsRefuseSize : _root_.Bool :=
  let plan : Impact.Plan := {operations := [.dup, .push (wide (2 ^ 32))]}
  let refused (result : Except String Unit) : _root_.Bool := match result with
    | .error message => message == "operation 1 stores a value of 2^32 or more bytes or fields"
    | .ok _ => Bool.false
  ConstantKey.entrypoints.any fun ep =>
    refused (plan.validate ep) && refused (plan.validateWithCapabilities ep Capabilities.crypto)

#guard validatorsRefuseSize

private def wideRecord (length : Nat) : List LedgerFieldExpr :=
  [.mk .native (.native 1), .mk (.bytes length) (.ref "wide")]

#guard refusesSize (.push (wide (2 ^ 32)))
#guard refusesSize (.popeq (wide (2 ^ 32)))
#guard refusesSize (.push (.sized (2 ^ 32) (.native 0)))
#guard (Impact.Op.push (.sized (2 ^ 32 - 1) (.native 0))).sizesFit
#guard refusesSize (.mapIndex 0 (wide (2 ^ 32)))
#guard refusesSize (.numberedInsert 0 [Impact.slotKey 1] (wide (2 ^ 32)) Bool.true)
#guard refusesSize (.indexPath 0 Bool.true [Impact.slotKey 1, wide (2 ^ 32)])
#guard refusesSize (.pushFields .null (wideRecord (2 ^ 32)))
#guard refusesSize (.listPushFront 0 [] .null (wideRecord (2 ^ 32)))
#guard (Impact.Op.push (wide (2 ^ 32 - 1))).sizesFit
#guard (Impact.Op.pushFields .null (wideRecord (2 ^ 32 - 1))).sizesFit

end StateLayoutPaths
