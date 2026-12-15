import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit «begin» where
  public ownerArg : Bytes32
  public sessionArg : Bytes32
  public lengthArg : UInt 64
  public rootArg : Native
end

noctium_circuit «stage» where
  public chunk0 : Bytes 1023
  public chunk1 : Bytes 1023
  public chunk2 : Bytes 1023
  public chunk3 : Bytes 1023
  public ownerArg : Bytes32
  public sessionArg : Bytes32
  public cursorArg : UInt 64
  public lengthArg : UInt 64
  public lane0Arg : Native
  public lane1Arg : Native
  public lane2Arg : Native
  public pendingPresentArg : Bool
  public pendingRateArg : Native
  public carryArg : Bytes 30
  public carryLengthArg : UInt 8
  public rootArg : Native
end

noctium_circuit «finalize» where
  public chunk0 : Bytes 1023
  public chunk1 : Bytes 1023
  public chunk2 : Bytes 1023
  public chunk3 : Bytes 1023
  public computedRootArg : Native
end

noctium_contract NoctiumV2Probe where
  cell root : OpaqueBytes
  map pages : Native => Bytes 1023
  cell published : Bool
  cell owner : Bytes32
  cell ownerIsContract : Bool
  cell session : Bytes32
  cell cursor : UInt 64
  cell logicalLength : UInt 64
  cell lane0 : Native
  cell lane1 : Native
  cell lane2 : Native
  cell pendingPresent : Bool
  cell pendingRate : Native
  cell rawCarry : Bytes 30
  cell carryLength : UInt 8
  cell expectedRoot : Native
  pagedOpaqueV2(root, pages, published, owner, ownerIsContract, session,
    cursor, logicalLength, lane0, lane1, lane2, pendingPresent,
    pendingRate, rawCarry, carryLength, expectedRoot)

  entry «begin» uses «begin» where
    beginPagedOpaqueV2(ownerArg, sessionArg, lengthArg, rootArg)
  end

  entry «stage» uses «stage» where
    stagePagedOpaqueV2(root, pages, chunk0, chunk1, chunk2, chunk3,
      ownerArg, sessionArg, cursorArg, lengthArg, lane0Arg, lane1Arg,
      lane2Arg, pendingPresentArg, pendingRateArg, carryArg,
      carryLengthArg, rootArg)
  end

  entry «finalize» uses «finalize» where
    finalizePagedOpaqueV2(root, pages, chunk0, chunk1, chunk2, chunk3,
      computedRootArg)
  end
end

private def beginEntry : Entrypoint :=
  (NoctiumV2Probe.entrypoints.find? (·.name == "begin")).getD
    {name := "missing", circuit := {name := "missing"}}

private def stageEntry : Entrypoint :=
  (NoctiumV2Probe.entrypoints.find? (·.name == "stage")).getD
    {name := "missing", circuit := {name := "missing"}}

private def finalizeEntry : Entrypoint :=
  (NoctiumV2Probe.entrypoints.find? (·.name == "finalize")).getD
    {name := "missing", circuit := {name := "missing"}}

private def badCursorLayout : Contract :=
  {NoctiumV2Probe with state := NoctiumV2Probe.state.map fun declaration =>
    if declaration.name == "cursor" then
      {declaration with kind := .cell .native}
    else declaration}

private def missingStageBinding : Contract :=
  {NoctiumV2Probe with entrypoints := NoctiumV2Probe.entrypoints.map fun candidate =>
    if candidate.name == "stage" then
      {candidate with pagedBindingsV2 := []}
    else candidate}

#guard NoctiumV2Probe.validate Capabilities.sourceContinuation330 |>.isOk
#guard !(NoctiumV2Probe.validate Capabilities.source |>.isOk)
#guard !(badCursorLayout.validate Capabilities.sourceContinuation330 |>.isOk)
#guard !(missingStageBinding.validate Capabilities.sourceContinuation330 |>.isOk)
#guard NoctiumV2Probe.entrypoints.all
  (fun candidate => candidate.pagedBindingsV2.length == 1 && candidate.pagedBindings.isEmpty)
#guard match beginEntry.effects with
  | [.beginPagedOpaqueV2 ..] => _root_.Bool.true
  | _ => _root_.Bool.false
#guard match stageEntry.effects with
  | [.stagePagedOpaqueV2 "root" "pages" ..] => _root_.Bool.true
  | _ => _root_.Bool.false
#guard match finalizeEntry.effects with
  | [.finalizePagedOpaqueV2 "root" "pages" ..] => _root_.Bool.true
  | _ => _root_.Bool.false

private def sessionTestBinding : PagedOpaqueV2Binding :=
  (stageEntry.pagedBindingsV2.head?).getD {
    root := "root", pages := "pages", marker := "published", owner := "owner",
    ownerIsContract := "ownerIsContract", session := "session", cursor := "cursor",
    logicalLength := "logicalLength", lane0 := "lane0", lane1 := "lane1", lane2 := "lane2",
    pendingRatePresent := "pendingPresent", pendingRateField := "pendingRate",
    rawCarry := "rawCarry", carryLength := "carryLength", expectedRoot := "expectedRoot"}

private def sessionOwner : List Nat := List.replicate 32 7
private def nonzeroSession : List Nat := [1] ++ List.replicate 31 0
private def emptySession : List Nat := List.replicate 32 0
private def initialCarry : List Nat := [1] ++ List.replicate 29 0

private def sessionTestContext : EvalContext := {
  modulus := Field.modulus
  enablePoseidonPermutationV1 := _root_.Bool.true
  poseidon2 := fun _ _ _ => .error "unused in stage test"
  poseidonPermutationV1 := fun lane0 lane1 lane2 => .ok #[lane0, lane1, lane2]
  caller := some (.user sessionOwner)
  pagedBindingsV2 := [sessionTestBinding]
}

private def sessionTestState (session : List Nat) : LedgerState := {
  cells := [
    (sessionTestBinding.root, .opaqueBytes []),
    (sessionTestBinding.marker, .bool _root_.Bool.false),
    (sessionTestBinding.owner, .bytes 32 sessionOwner),
    (sessionTestBinding.ownerIsContract, .bool _root_.Bool.false),
    (sessionTestBinding.session, .bytes 32 session),
    (sessionTestBinding.cursor, .uint (2 ^ 64 - 1) 0),
    (sessionTestBinding.logicalLength, .uint (2 ^ 64 - 1) 1048576),
    (sessionTestBinding.lane0, .native 0),
    (sessionTestBinding.lane1, .native 0),
    (sessionTestBinding.lane2, .native 33827),
    (sessionTestBinding.pendingRatePresent, .bool _root_.Bool.true),
    (sessionTestBinding.pendingRateField, .native 1048577),
    (sessionTestBinding.rawCarry, .bytes 30 initialCarry),
    (sessionTestBinding.carryLength, .uint 255 1),
    (sessionTestBinding.expectedRoot, .native 0)]
  maps := [(sessionTestBinding.pages, [])]
}

private def sessionTestStage (session : List Nat) : Effect :=
  .stagePagedOpaqueV2 sessionTestBinding.root sessionTestBinding.pages
    (.bytesLiteral 1023 (List.replicate 1023 0))
    (.bytesLiteral 1023 (List.replicate 1023 0))
    (.bytesLiteral 1023 (List.replicate 1023 0))
    (.bytesLiteral 1023 (List.replicate 1023 0))
    (.bytesLiteral 32 sessionOwner) (.bytesLiteral 32 session)
    (.uint (2 ^ 64 - 1) 0) (.uint (2 ^ 64 - 1) 1048576)
    (.native 0) (.native 0) (.native 33827)
    (.bool _root_.Bool.true) (.native 1048577)
    (.bytesLiteral 30 initialCarry) (.uint 255 1) (.native 0)

private def nonzeroSessionStageSucceeds : _root_.Bool :=
  match runEffectsWithEnv sessionTestContext [sessionTestStage nonzeroSession] []
      (sessionTestState nonzeroSession) with
  | .ok (_, state) =>
      (state.maps.lookup sessionTestBinding.pages).map List.length == some 4 &&
        state.cells.lookup sessionTestBinding.cursor == some (.uint (2 ^ 64 - 1) 1)
  | .error _ => _root_.Bool.false

private def emptySessionStageRejected : _root_.Bool :=
  match runEffectsWithEnv sessionTestContext [sessionTestStage emptySession] []
      (sessionTestState emptySession) with
  | .error message => message == "paged OpaqueBytes V2 session is empty"
  | .ok _ => _root_.Bool.false

#guard nonzeroSessionStageSucceeds
#guard emptySessionStageRejected
