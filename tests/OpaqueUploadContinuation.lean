import Noctium.Backend.Impact
import Noctium.Backend.Zkir
import Noctium.NativeExpression
import examples.OpaqueUploadContinuation

open Lean Noctium Noctium.Backend

private def findEntry (name : String) : Entrypoint :=
  (OpaqueUploadContinuationDemo.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

private def mockPermutation (a b c : Nat) : Array Nat := #[
  (a + 3 * b + 5 * c + 11) % Field.modulus,
  (7 * a + 11 * b + 13 * c + 17) % Field.modulus,
  (19 * a + 23 * b + 29 * c + 31) % Field.modulus]

private def littleEndianField (bytes : List Nat) : Nat :=
  bytes.zipIdx.foldl (fun result (byte, index) => result + byte * 256 ^ index) 0

private def mockOpaqueBytesCompress (encoded : List Nat) : Nat := Id.run do
  let raw := encoded.dropLast
  let afterSuffix := mockPermutation 32 1 3
  let final := mockPermutation
    (afterSuffix[0]! + littleEndianField raw) afterSuffix[1]! afterSuffix[2]!
  return final[0]!

/- This fixture-only oracle mirrors the 31-byte suffix-01 transcript while
   keeping the test independent of native proving libraries. -/
private def context (owner : List Nat) : EvalContext := {
  modulus := Field.modulus
  enablePoseidonPermutationV1 := _root_.Bool.true
  poseidon2 := fun _ _ _ => .error "unused by continuation prefix"
  poseidonPermutationV1 := fun a b c => .ok (mockPermutation a b c)
  opaqueBytesCompress := fun encoded =>
    if encoded.isEmpty then .ok 0
    else if encoded.length == 32 && encoded.getLast? == some 1 then
      .ok (mockOpaqueBytesCompress encoded)
    else .error "unexpected OpaqueBytes fixture transcript"
  caller := some (.user owner)
}

private def oldPayload : List Nat := [44, 0, 45]
private def rawPayload : List Nat := [0] ++ (List.range 30).map (· + 1)
private def otherPayload : List Nat := [2] ++ rawPayload.drop 1
private def ownerAddress : List Nat := List.replicate 32 7
private def otherAddress : List Nat := List.replicate 32 8
private def zeroAddress : List Nat := List.replicate 32 0

private def initial : LedgerState := {
  cells := [
    ("payload", .opaqueBytes oldPayload),
    ("savedPayload", .opaqueBytes []),
    ("uploadOwner", .bytes 32 (List.replicate 32 0)),
    ("uploadSession", .native 0),
    ("nextIndex", .native 0),
    ("lane0", .native 0),
    ("lane1", .native 0),
    ("lane2", .native 0)]
  maps := [("pages", [])]
}

private def initialWithPayload (payload : List Nat) : LedgerState := {
  initial with
  cells := initial.cells.map fun (name, value) =>
    if name == "payload" then (name, .opaqueBytes payload) else (name, value)
}

private def preBeginEmptyState : LedgerState := {
  cells := [
    ("payload", .opaqueBytes []),
    ("savedPayload", .opaqueBytes []),
    ("uploadOwner", .bytes 32 zeroAddress),
    ("uploadSession", .native 0),
    ("nextIndex", .native 0),
    ("lane0", .native 0),
    ("lane1", .native 0),
    ("lane2", .native 3)]
  maps := [("pages", [])]
}

private def preBeginHeadState : LedgerState := {
  preBeginEmptyState with
  cells := preBeginEmptyState.cells.map fun (name, value) =>
    if name == "nextIndex" then (name, .native 1) else (name, value)
  maps := [("pages", [(.native 0, .bytes 31 rawPayload)])]
}

private def runNamed (ctx : EvalContext) (name : String)
    (inputs : EvalEnv) (state : LedgerState) :
    Except String (EvalEnv × LedgerState) :=
  (findEntry name).run ctx inputs state

private def nativeCell (state : LedgerState) (name : String) : Nat :=
  match state.cells.lookup name with
  | some (.native value) => value
  | _ => 0

private def stagedPage (state : LedgerState) (index : Nat) : Option Value := do
  let pages ← state.maps.lookup "pages"
  pages.lookup (.native index)

private def expectedAfterTail : Array Nat := mockPermutation 32 1 3

private def expectedAfterHead : Array Nat :=
  mockPermutation
    (expectedAfterTail[0]! + littleEndianField rawPayload)
    expectedAfterTail[1]! expectedAfterTail[2]!

private def stageTailInputs (session : Nat := 77) (index : Nat := 0)
    (beforeLane0 : Nat := 0) (beforeLane1 : Nat := 0)
    (beforeLane2 : Nat := 3) : EvalEnv := [
  ("session", .native session),
  ("index", .native index),
  ("rawPage", .bytes 31 rawPayload),
  ("beforeLane0", .native beforeLane0),
  ("beforeLane1", .native beforeLane1),
  ("beforeLane2", .native beforeLane2)]

private def stageHeadInputs (state : LedgerState)
    (page : List Nat := rawPayload) (session : Nat := 77) : EvalEnv := [
  ("session", .native session),
  ("index", .native 1),
  ("rawPage", .bytes 31 page),
  ("beforeLane0", .native (nativeCell state "lane0")),
  ("beforeLane1", .native (nativeCell state "lane1")),
  ("beforeLane2", .native (nativeCell state "lane2"))]

private def bytes32Eq (left right : Expr (.bytes 32)) : Expr .bool :=
  .boolAnd
    (.eq (Expr.bytesField (length := 32) left 0)
      (Expr.bytesField (length := 32) right 0))
    (.eq (Expr.bytesField (length := 32) left 1)
      (Expr.bytesField (length := 32) right 1))

/- The authored DSL has no surface `opaqueBytesCompress(payload)` expression.
   This bounded typed-IR fixture exercises the existing projection and only
   publishes the normal OpaqueBytes cell when its Compress field matches lane0. -/
private def typedFinalizeEntry : Entrypoint := {
  name := "finalize"
  circuit := {
    name := "opaqueUploadTypedFinalize"
    inputs := [
      {name := "payload", ty := .opaqueBytes, visibility := .«public»},
      {name := "session", ty := .native, visibility := .«public»},
      {name := "lane0Input", ty := .native, visibility := .«public»}]
    constraints := [Expr.eq (.ref "lane0Input")
      (.opaqueBytesProjection (.ref "payload"))]
  }
  effects := [
    .readCell "uploadSession" "activeSession" .native,
    .require (Expr.eq (.ref "session" : Expr .native)
      (.ref "activeSession" : Expr .native)),
    .require (Expr.eq
      (Expr.eq (.ref "activeSession" : Expr .native) (.native 0))
      (.bool _root_.Bool.false)),
    .readCell "nextIndex" "activeIndex" .native,
    .require (Expr.eq (.ref "activeIndex" : Expr .native) (.native 2)),
    .readCaller {
      present := "callerPresent"
      isContract := "callerIsContract"
      contractAddress := "contractAddress"
      userAddress := "userAddress"},
    .require (Expr.eq (.ref "callerPresent" : Expr .bool) (.bool _root_.Bool.true)),
    .require (Expr.eq (.ref "callerIsContract" : Expr .bool) (.bool _root_.Bool.false)),
    .readCell "uploadOwner" "owner" (.bytes 32),
    .require (bytes32Eq (.ref "userAddress" : Expr (.bytes 32))
      (.ref "owner" : Expr (.bytes 32))),
    .readCell "lane0" "storedLane0" .native,
    .require (Expr.eq (.ref "storedLane0" : Expr .native)
      (.ref "lane0Input" : Expr .native)),
    .readCell "payload" "visiblePayload" .opaqueBytes,
    .readCell "savedPayload" "originalPayload" .opaqueBytes,
    .require (Expr.eq (.ref "visiblePayload" : Expr .opaqueBytes)
      (.ref "originalPayload" : Expr .opaqueBytes)),
    .writeCell "payload" .opaqueBytes (.ref "payload"),
    .writeCell "nextIndex" .native (.native 3)]
}

private def afterBegin : Except String LedgerState := do
  let (_, state) ← runNamed (context ownerAddress) "begin"
    [("session", .native 77)] initial
  pure state

private def afterTail : Except String LedgerState := do
  let state ← afterBegin
  let (_, next) ← runNamed (context ownerAddress) "stageTail"
    (stageTailInputs) state
  pure next

private def afterHead : Except String LedgerState := do
  let state ← afterTail
  let (_, next) ← runNamed (context ownerAddress) "stageHead"
    (stageHeadInputs state) state
  pure next

private def afterFinalize : Except String LedgerState := do
  let state ← afterHead
  let lane := nativeCell state "lane0"
  let (_, finalized) ← typedFinalizeEntry.run
    (context ownerAddress)
    [("payload", .opaqueBytes rawPayload),
      ("session", .native 77), ("lane0Input", .native lane)] state
  pure finalized

private def samePayloadAfterFinalize : Except String LedgerState := do
  let (_, begun) ← runNamed (context ownerAddress) "begin"
    [("session", .native 77)] (initialWithPayload rawPayload)
  let (_, afterTail) ← runNamed (context ownerAddress) "stageTail"
    (stageTailInputs) begun
  let (_, afterHead) ← runNamed (context ownerAddress) "stageHead"
    (stageHeadInputs afterTail) afterTail
  let lane := nativeCell afterHead "lane0"
  let (_, finalized) ← typedFinalizeEntry.run (context ownerAddress)
    [("payload", .opaqueBytes rawPayload),
      ("session", .native 77), ("lane0Input", .native lane)] afterHead
  pure finalized

#guard rawPayload.length == 31
#guard encodeOpaqueBytes rawPayload == rawPayload ++ [1]
#guard littleEndianField rawPayload < Field.modulus
#guard OpaqueUploadContinuationDemo.validate Capabilities.sourceContinuation330 |>.isOk
#guard (Backend.Impact.lowerWithCapabilities Capabilities.sourceContinuation330
  OpaqueUploadContinuationDemo.state (findEntry "stageTail")).isOk
#guard (Backend.Impact.lowerWithCapabilities Capabilities.sourceContinuation330
  OpaqueUploadContinuationDemo.state (findEntry "stageHead")).isOk
#guard (Zkir.lowerEntrypointContinuation OpaqueUploadContinuationDemo.state
  (findEntry "stageTail")).isOk
#guard (Zkir.lowerEntrypointContinuation OpaqueUploadContinuationDemo.state
  (findEntry "stageHead")).isOk
#guard (typedFinalizeEntry.validate Capabilities.sourceContinuation330
  OpaqueUploadContinuationDemo.state).isOk
#guard (Backend.Impact.lowerWithCapabilities Capabilities.sourceContinuation330
  OpaqueUploadContinuationDemo.state typedFinalizeEntry).isOk
#guard (Zkir.lowerEntrypointContinuation OpaqueUploadContinuationDemo.state
  typedFinalizeEntry).isOk
#guard !(Zkir.lowerEntrypoint OpaqueUploadContinuationDemo.state
  (findEntry "stageTail")).isOk

private def permutationCount (name : String) : Nat := Id.run do
  let .ok program := Zkir.lowerEntrypointContinuation OpaqueUploadContinuationDemo.state
      (findEntry name) | return 0
  let .ok instructions := program.getObjValAs? (Array Json) "instructions" | return 0
  return (instructions.filter (Native.opcode · == "poseidon_permutation_v1")).size

#guard permutationCount "stageTail" == 1
#guard permutationCount "stageHead" == 1

#guard match afterBegin with
  | .ok state => state.cells.lookup "payload" == some (.opaqueBytes oldPayload) &&
      nativeCell state "uploadSession" == 77 && nativeCell state "nextIndex" == 0 &&
      state.cells.lookup "uploadOwner" == some (.bytes 32 ownerAddress)
  | .error _ => _root_.Bool.false

#guard match afterTail with
  | .ok state => state.cells.lookup "payload" == some (.opaqueBytes oldPayload) &&
      nativeCell state "nextIndex" == 1 &&
      nativeCell state "lane0" == expectedAfterTail[0]! &&
      nativeCell state "lane1" == expectedAfterTail[1]! &&
      nativeCell state "lane2" == expectedAfterTail[2]! &&
      stagedPage state 0 == some (.bytes 31 rawPayload)
  | .error _ => _root_.Bool.false

#guard match afterHead with
  | .ok state => state.cells.lookup "payload" == some (.opaqueBytes oldPayload) &&
      nativeCell state "nextIndex" == 2 &&
      nativeCell state "lane0" == expectedAfterHead[0]! &&
      nativeCell state "lane1" == expectedAfterHead[1]! &&
      nativeCell state "lane2" == expectedAfterHead[2]! &&
      stagedPage state 0 == some (.bytes 31 rawPayload) &&
      stagedPage state 1 == none
  | .error _ => _root_.Bool.false

#guard match afterFinalize with
  | .ok state => state.cells.lookup "payload" == some (.opaqueBytes rawPayload) &&
      nativeCell state "nextIndex" == 3 &&
      nativeCell state "lane0" == expectedAfterHead[0]!
  | .error _ => _root_.Bool.false

#guard match runNamed (context zeroAddress) "stageTail"
    (stageTailInputs 0 0 0 0 3) preBeginEmptyState with
  | .error "state transition guard failed" => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match runNamed (context zeroAddress) "stageHead"
    (stageHeadInputs preBeginHeadState rawPayload 0) preBeginHeadState with
  | .error "state transition guard failed" => _root_.Bool.true
  | _ => _root_.Bool.false

#guard match afterBegin with
  | .ok state => match runNamed (context otherAddress) "stageTail"
      (stageTailInputs) state with
      | .error "state transition guard failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterBegin with
  | .ok state => match runNamed (context ownerAddress) "stageTail"
      (stageTailInputs 77 1) state with
      | .error "circuit constraint failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterTail with
  | .ok state =>
      let changedPage := [99] ++ rawPayload.drop 1
      let tampered : LedgerState := {state with
        maps := [("pages", [(.native 0, .bytes 31 changedPage)])]}
      match runNamed (context ownerAddress) "stageHead"
          (stageHeadInputs state) tampered with
      | .error "state transition guard failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterTail with
  | .ok state =>
      let changedPage := [99] ++ rawPayload.drop 1
      match runNamed (context ownerAddress) "stageHead"
          (stageHeadInputs state changedPage) state with
      | .error "state transition guard failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterTail with
  | .ok state => match runNamed (context ownerAddress) "stageTail"
      (stageTailInputs) state with
      | .error "state transition guard failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterHead with
  | .ok state => match runNamed (context ownerAddress) "stageHead"
      (stageHeadInputs state) state with
      | .error "state transition guard failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match afterHead with
  | .ok state =>
      let lane := nativeCell state "lane0"
      match typedFinalizeEntry.run (context ownerAddress)
        [("payload", .opaqueBytes otherPayload),
          ("session", .native 77), ("lane0Input", .native lane)] state with
      | .error "circuit constraint failed" => _root_.Bool.true
      | _ => _root_.Bool.false
  | .error _ => _root_.Bool.false

#guard match samePayloadAfterFinalize with
  | .ok state =>
      if state.cells.lookup "payload" == some (.opaqueBytes rawPayload) &&
          state.cells.lookup "savedPayload" == some (.opaqueBytes rawPayload) &&
          nativeCell state "nextIndex" == 3 then
        let lane := nativeCell state "lane0"
        match typedFinalizeEntry.run (context ownerAddress)
          [("payload", .opaqueBytes rawPayload),
            ("session", .native 77), ("lane0Input", .native lane)] state with
        | .error "state transition guard failed" => _root_.Bool.true
        | _ => _root_.Bool.false
      else _root_.Bool.false
  | .error _ => _root_.Bool.false
