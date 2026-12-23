import proofs.ShippedOperations

/-! Replay the shipped-artifact theorems on the files an ordinary build
wrote. The pinned statements spell out the claim, so weakening a definition or
a theorem stops this file from compiling. -/

namespace Noctium.ShippedOperationsReplay

open Lean Backend Verification NativeRelation ScalarNormalization ShippedOperations
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ShippedCertificate (check checkCircuit)

/-- The claim for one ledger operation, with no project definition of the
accepted execution left folded. -/
def Pinned (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ call plan,
    Impact.lower operation.state (Passes.pruneEntrypoint operation.source) = .ok plan ∧
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (inputs : Assignment) (initial : LedgerState)
        (slots next : List NativeState.Slot),
        CanonicalInputs operation.source.circuit values inputs →
        GenericStateEncoding.AdmittedState operation.state initial slots →
        ((∃ assignment streams operations finalReads,
            CanonicalInputs operation.source.circuit values assignment ∧
            (do
              let outputs ← operation.source.circuit.outputs.mapM (evalOutput ctx values)
              let reads ← GenericStateInputValues.decodeReads (plan.reads.drop
                (Impact.publicInputReadCount operation.source.circuit.inputs)) assignment
              GenericStateOps.evalPlan ctx ((outputs ++ values) ++ reads) plan) = .ok operations ∧
            CircuitSatisfies hash call.body streams assignment (NativeState.groups operations) ∧
            NativeState.run operations (GenericStateEncoding.initial slots) =
              some ⟨[.vector next], finalReads⟩) ↔
          ∃ result after, operation.source.run ctx values initial = .ok (result, after) ∧
            GenericStateEncoding.encodeState operation.state after = some next)

section Statements

variable {bytes : ArtifactBytes.Bytes}

theorem bounded_apply
    (accepted : check BoundedScalars.state boundedApply.source bytes = _root_.Bool.true) :
    Pinned boundedApply bytes :=
  bounded_apply_exact accepted

theorem counter_advance
    (accepted : check NoctiumExamples.PrivateStateCounter.state counterAdvance.source bytes =
      _root_.Bool.true) :
    Pinned counterAdvance bytes :=
  counter_advance_exact accepted

theorem supply_add
    (accepted : check OpenZeppelinPort.PublicSupply.state supplyAdd.source bytes =
      _root_.Bool.true) :
    Pinned supplyAdd bytes :=
  supply_add_exact accepted

theorem bounded_circuit (accepted : checkCircuit boundedRelation bytes = _root_.Bool.true) :
    ∃ relation, (ArtifactBytes.parse bytes).bind NativeRelationJson.decode = .ok relation ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : Assignment) (returns : List Scalar),
          CanonicalInputs boundedRelation values inputs →
          ((∃ carried streams groups, CanonicalInputs boundedRelation values carried ∧
              Satisfies hash relation streams carried groups returns) ↔
            ∃ result, boundedRelation.run ctx values = .ok result ∧
              returns = result.map (fun binding => scalar (valueNumber binding.2))) :=
  bounded_circuit_exact accepted

/-- The default mode of the production lowering, for every decodable call. -/
theorem relation_iff {state : List StateDecl} {source : Entrypoint} {baseline shipped : Json}
    {before after : NativeRelationJson.ScalarCall}
    (rewritesOff : Zkir.lowerEntrypoint state source .disabled = .ok baseline)
    (lowered : Zkir.lowerEntrypoint state source .rangeAndAssertions = .ok shipped)
    (beforeDecoded : NativeRelationJson.decodeScalarCall baseline = .ok before)
    (afterDecoded : NativeRelationJson.decodeScalarCall shipped = .ok after) :
    after.arguments = before.arguments ∧
    ∀ hash streams assignment groups returns,
      Satisfies hash before.body streams assignment groups returns ↔
      Satisfies hash after.body streams assignment groups returns :=
  ShippedRewrites.shipped_entrypoint_relation_iff rewritesOff lowered beforeDecoded afterDecoded

/-- Soundness also covers entrypoints with returns, which the relation publishes. -/
theorem returns_sound {state : List StateDecl} {source : Entrypoint} {shipped baseline : Json}
    {call baselineCall : NativeRelationJson.ScalarCall} {rows : Array Json} {plan : Impact.Plan}
    (cert : ShippedCertificate.Certified state source bytes shipped baseline call baselineCall
      rows plan)
    (ctx : EvalContext) (hash : Hash) (implementation : HashAgreement ctx hash)
    (values : EvalEnv) (assignment : Assignment) (streams : InputStreams)
    (groups : List (List Scalar)) (initial : LedgerState) (slots : List NativeState.Slot)
    (native : List NativeState.Op) (final : NativeState.Machine)
    (canonical : CanonicalInputs source.circuit values assignment)
    (admitted : GenericStateEncoding.AdmittedState state initial slots)
    (satisfies : CircuitSatisfies hash call.body streams assignment groups)
    (evaluated : ShippedCertificate.planOperations source plan ctx values assignment = .ok native)
    (ran : NativeState.run native (GenericStateEncoding.initial slots) = some final) :
    ∃ outputs returned next nextSlots finalReads,
      source.run ctx values initial = .ok (outputs ++ returned, next) ∧
      GenericStateEncoding.encodeState state next = some nextSlots ∧
      final = ⟨[.vector nextSlots], finalReads⟩ ∧
      call.body.returns assignment =
        returned.map (fun binding => scalar (valueNumber binding.2)) :=
  cert.sound ctx hash implementation values assignment streams groups initial slots native final
    canonical admitted satisfies evaluated ran

end Statements

run_cmd do
  for root in [``ShippedRewrites.shipped_entrypoint_relation_iff,
      ``ShippedRewrites.shipped_circuit_relation_iff,
      ``ShippedEntrypoint.shipped_entrypoint_run_sound,
      ``ShippedEntrypoint.shipped_entrypoint_run_complete,
      ``ShippedCircuit.shipped_circuit_run_sound, ``ShippedCircuit.shipped_circuit_run_complete,
      ``ShippedCertificate.check_sound, ``ShippedCertificate.checkCircuit_sound,
      ``ShippedCertificate.checked_bytes_accepted_iff,
      ``ShippedCertificate.checked_circuit_accepted_iff, ``bounded_apply, ``counter_advance,
      ``supply_add, ``bounded_circuit, ``relation_iff, ``returns_sound,
      ``bounded_apply_decides, ``supply_add_decides] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private def fileBytes (json : Json) : ArtifactBytes.Bytes :=
  (json.pretty ++ "\n").toUTF8.data.toList

private def rowsOf (json : Json) : Except String (Array Json) :=
  Native.arrayField json "instructions"

private def dropLast (json : Json) (opcode : String) : Except String Json := do
  let fields ← json.getObj?
  let rows ← rowsOf json
  let matching := rows.toList.zipIdx.filter fun row =>
    (row.1.getObjValAs? String "op").toOption == some opcode
  let some (_, index) := matching.getLast? | throw s!"no {opcode} row to remove"
  pure (.obj (fields.insert "instructions" (.arr (rows.eraseIdx! index))))

/-- Check one file, then require rejection without its last range check,
without its last assertion, and with the rewrites switched off. -/
private def replayFile (name : String) (path : System.FilePath) (changed : _root_.Bool)
    (baseline : Json) (admits decodes : ArtifactBytes.Bytes → _root_.Bool) : IO Unit := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless admits bytes do throw (IO.userError s!"{name}: shipped bytes failed the check")
  let shipped ← IO.ofExcept (ArtifactBytes.parse bytes)
  unless fileBytes shipped == bytes do
    throw (IO.userError s!"{name}: re-encoding changed the unaltered file")
  let before := (← IO.ofExcept (rowsOf baseline)).size
  let after := (← IO.ofExcept (rowsOf shipped)).size
  unless (bytes != fileBytes baseline) == changed do
    throw (IO.userError s!"{name}: unexpected effect of the default rewrites")
  if changed && admits (fileBytes baseline) then
    throw (IO.userError s!"{name}: accepted the relation built with rewrites off")
  for opcode in ["constrain_bits", "assert"] do
    let altered := fileBytes (← IO.ofExcept (dropLast shipped opcode))
    unless decodes altered do throw (IO.userError s!"{name}: altered file no longer decodes")
    if admits altered then throw (IO.userError s!"{name}: accepted a removed {opcode} row")
  IO.println s!"{name}: rewrites off {before} rows, shipped {after} rows, {bytes.length} bytes"

private def replayOperation (name : String) (operation : Operation) (path : System.FilePath)
    (changed : _root_.Bool) : IO Unit := do
  let baseline ← IO.ofExcept ((Zkir.lowerEntrypoint operation.state operation.source).mapError
    (·.message))
  replayFile name path changed baseline (check operation.state operation.source)
    (fun bytes => (decodeScalarCallBytes bytes).isOk)

/-- Run the source that the kernel cannot evaluate, once accepted and once refused. -/
private def replayCounterSource : IO Unit := do
  let run (next : Nat) := counterAdvance.source.run (context fun _ => scalar 0)
    [("expected", .uint 255 next), ("$helper1", .uint 255 7), ("$helper4", .uint 255 next)]
    {cells := [("count", .uint 255 7)]}
  unless (run 8).isOk && !(run 9).isOk do
    throw (IO.userError "PrivateStateCounter.advance: unexpected source result")

def replay (directory : System.FilePath) : IO Unit := do
  replayOperation "BoundedScalars.apply" boundedApply
    (directory / "BoundedScalars.apply.zkir") _root_.Bool.true
  replayOperation "PrivateStateCounter.advance" counterAdvance
    (directory / "NoctiumExamples.PrivateStateCounter.advance.zkir") _root_.Bool.true
  replayOperation "PublicSupply.addSupply" supplyAdd
    (directory / "OpenZeppelinPort.PublicSupply.addSupply.zkir") _root_.Bool.false
  let baseline ← IO.ofExcept ((Zkir.lowerCircuit boundedRelation).mapError (·.message))
  replayFile "boundedRelation" (directory / "boundedRelation.zkir") _root_.Bool.true baseline
    (checkCircuit boundedRelation)
    (fun bytes => ((ArtifactBytes.parse bytes).bind NativeRelationJson.decode).isOk)
  replayCounterSource
  IO.println "Shipped operations passed. Removed checks and removed assertions rejected."

end Noctium.ShippedOperationsReplay

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the artifact directory")
  Noctium.ShippedOperationsReplay.replay directory
