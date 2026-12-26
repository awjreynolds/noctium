import Noctium.Verification.ImpactNativeStatementFixture
import Noctium.Verification.GuardedStatementConsumption

open Noctium Noctium.Verification

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "the partial-write fixture does not use Poseidon2"
}

private def inputs (enabled : _root_.Bool) (left right wide : Nat)
    (approved : _root_.Bool) : EvalEnv :=
  [("enabled", .bool enabled), ("checkEnabled", .bool enabled),
    ("left", .uint 255 left), ("right", .uint 255 right),
    ("wide", .native wide), ("approved", .bool approved)]

private def storedCell (slot value : Nat) : NativeState.Cell :=
  if slot == 4 then NativeState.field (NativeRelation.scalar value)
  else NativeState.sized 1 (NativeRelation.scalar value)

private def machine (values : List Nat) : NativeState.Machine :=
  ⟨[.vector (values.zipIdx.map fun (value, slot) => .cell (storedCell slot value))], []⟩

-- A present empty partition consumes leading skips before the fallible program.
#guard
  match ImpactCallPreview.previewCall ⟨3, 2⟩
      ⟨some ⟨([] : List Nat), 7⟩, some ⟨[9], 11⟩⟩ [some 2, none, some 3] with
  | some ⟨some ⟨[.noop 2], 14⟩, some ⟨[.active 9, .noop 3], 20⟩⟩ => Bool.true
  | _ => Bool.false

private def checkNative (path : String) (env : EvalEnv) (bytes : ArtifactBytes.Bytes) :
    IO ImpactNativeStatementFixture.NativeStatementFixture := do
  let fixture ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>=
    ImpactNativeStatementFixture.decode)
  IO.ofExcept (ImpactNativeStatementFixture.checkBytes fixture 64 context env (fun _ => none) bytes)
  return fixture

def main (args : List String) : IO Unit := do
  let (artifact, nativeStatements) ← match args with
    | [artifact] => pure (artifact, none)
    | [artifact, circuit, active, inactive] => pure (artifact, some (circuit, active, inactive))
    | _ => throw (IO.userError "expected the Impact plan and optionally the ZKIR and both statements")
  let bytes := (← IO.FS.readBinFile artifact).data.toList
  let raw ← IO.ofExcept (ArtifactBytes.parse bytes)
  let initial := machine [0, 0, 0, 0, 0]
  let runWith := fun env => ImpactPlanAgreement.runPlanBytes 64 context env bytes initial
  let enabled := inputs Bool.true 3 2 3 Bool.true
  let disabled := inputs Bool.false 1 2 8 Bool.false
  let transcript := fun env => ImpactTranscriptSchedule.evaluateSchedule 64 context env (fun _ => none) raw
  let skipped : List (Option Nat) := (List.replicate 5 [some 5, some 5, some 1]).flatten
  let some activeActivity := transcript enabled |
    throw (IO.userError "active Impact schedule rejected")
  let some inactiveActivity := transcript disabled |
    throw (IO.userError "inactive Impact schedule rejected")
  unless activeActivity == List.replicate 15 none && inactiveActivity == skipped do
    throw (IO.userError "decoded activity schedule differs from the guarded scalar fixture")
  -- The fixture supplies test bytes at the effects and parent commitment boundaries.
  let statementInputs : ImpactPlanStatement.Inputs := {
    cost := ⟨3, 2⟩
    metadata := {
      address := ByteArray.mk (Array.replicate 32 0)
      entryPoint := "update".toUTF8
      guaranteed := some ⟨1, 2, 3, ByteArray.mk #[13, 14]⟩
      fallible := none
      parentPedersen := ByteArray.mk (#[1] ++ Array.replicate 31 0)
    }
    communication := NativeRelation.scalar 5
    guaranteed := some ⟨15, 7⟩
    fallible := none
  }
  let statement := fun env inputs =>
    ImpactPlanStatement.fromBytes 64 context env (fun _ => none) bytes inputs
  let inactiveInputs : ImpactPlanStatement.Inputs :=
    { statementInputs with guaranteed := some ⟨0, 7⟩ }
  let inactiveBinding := NativeRelation.scalar
    28275337270660864951591803471226560440628912649504939734825220606033283957
  let activeBinding :=
    376973846635362786591406240642568956494276904876123793983990665364314846599
  let some inactiveOperations := ImpactPlanAgreement.evaluatePlan 64 context disabled raw |
    throw (IO.userError "inactive Impact plan rejected")
  let some inactiveHeader := ImpactPlanStatement.headerFor inactiveInputs
      inactiveOperations inactiveActivity |
    throw (IO.userError "inactive call metadata cannot form a header")
  unless inactiveHeader.bindingInput == inactiveBinding &&
      inactiveHeader.communicationsCommitment == inactiveInputs.communication do
    throw (IO.userError "derived inactive header differs from the pinned fields")
  unless (ImpactPlanStatement.headerFor statementInputs inactiveOperations inactiveActivity).isNone do
    throw (IO.userError "header accepted a stale native operation count")
  unless decide (statement disabled inactiveInputs =
      some ([inactiveBinding, inactiveInputs.communication] ++
        List.replicate 55 NativeRelation.zero)) do
    throw (IO.userError "inactive statement differs in header or skipped fields")
  let some activeOperations := ImpactPlanAgreement.evaluatePlan 64 context enabled raw |
    throw (IO.userError "active Impact plan rejected")
  let some activeHeader := ImpactPlanStatement.headerFor statementInputs activeOperations activeActivity |
    throw (IO.userError "active call metadata cannot form a header")
  unless activeHeader.bindingInput == NativeRelation.scalar activeBinding &&
      activeHeader.communicationsCommitment == statementInputs.communication do
    throw (IO.userError "derived active header differs from the pinned fields")
  let expected : List Nat := [1, 3, 7, 1, 3]
  let writeFields : List Nat := expected.zipIdx.flatMap fun (value, index) =>
    [0x10, 1, 1, 1, index,
      0x11, 1, 1, if index == 4 then Field.modulus - 2 else 1, value, 0x91]
  unless decide (statement enabled statementInputs =
      some (([activeBinding, 5] ++ writeFields).map NativeRelation.scalar)) do
    throw (IO.userError "active statement differs in the ordered native write fields")
  unless (ImpactPlanStatement.fromBytes 64 context enabled (fun _ => none)
      (bytes ++ [0]) statementInputs).isNone do
    throw (IO.userError "statement accepted trailing artifact bytes")
  let operations : List NativeState.Op := expected.zipIdx.flatMap fun (value, index) =>
    [.push (NativeState.slotKey index) Bool.false,
      .push (storedCell index value) Bool.true, .insert 1]
  unless decide (activeOperations = operations) do
    throw (IO.userError "decoded operation order differs from the guarded scalar fixture")
  unless decide (runWith enabled = some (machine expected)) &&
      decide (runWith disabled = some initial) do
    throw (IO.userError "decoded active or inactive state differs from the guarded scalar fixture")
  unless (runWith (inputs Bool.true 1 2 3 Bool.true)).isNone &&
      (runWith (inputs Bool.true 3 2 8 Bool.true)).isNone &&
      (runWith (inputs Bool.true 3 2 3 Bool.false)).isNone do
    throw (IO.userError "decoded schedule accepted a partial scalar failure")
  if let some (circuit, active, inactive) := nativeStatements then
    discard <| checkNative active enabled bytes
    let fixture ← checkNative inactive disabled bytes
    let some header := ImpactPlanStatement.headerFor fixture.inputs inactiveOperations inactiveActivity |
      throw (IO.userError "inactive native call metadata cannot form a header")
    let some final := NativeState.run inactiveOperations initial |
      throw (IO.userError "inactive Impact VM run rejected")
    let circuitBytes := (← IO.FS.readBinFile circuit).data.toList
    let some projection := GuardedStatementConsumption.fromArtifact circuitBytes
        (fun _ => NativeRelation.zero) header
        ⟨inactiveOperations.flatMap ImpactStatementScalar.opFields,
          final.reads.map NativeState.Cell.value⟩ |
      throw (IO.userError "inactive ZKIR rejected the modeled VM transcript streams")
    unless decide (projection.fields = fixture.fields ∧ projection.activity = inactiveActivity) do
      throw (IO.userError "inactive ZKIR differs from the native statement or Impact activity")
