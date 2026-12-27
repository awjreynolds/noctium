import proofs.ShippedOperations

/-! Replay the shipped-artifact theorems on the files an ordinary build
wrote. The pinned statements spell out the claim, so weakening a definition or
a theorem stops this file from compiling. -/

namespace Noctium.ShippedOperationsReplay

open Lean Backend Verification NativeRelation ScalarNormalization ShippedOperations
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ShippedApplicability (stateRefusal)
open ShippedCertificate (check checkCircuit)

/-- The claim for one ledger operation, with no project definition of the
accepted execution left folded. The operations are any whose fields are the
public inputs of the circuit. The compiled plan is not mentioned. -/
def Pinned (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ call,
    decodeScalarCallBytes bytes = .ok call ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (inputs : Assignment) (initial : LedgerState)
        (slots next : List NativeState.Slot) (returned : List Scalar),
        CanonicalInputs operation.source.circuit values inputs →
        GenericStateEncoding.AdmittedState operation.state initial slots →
        ((∃ assignment, CanonicalInputs operation.source.circuit values assignment ∧
            ∃ streams publicGroups operations finalReads,
            CircuitSatisfies hash call.body streams assignment publicGroups ∧
            publicGroups.flatten = (operations.map NativeState.Op.fields).flatten ∧
            (∀ op ∈ operations, ShippedTranscript.Fits op) ∧
            call.body.returns assignment = returned ∧
            NativeState.run operations (GenericStateEncoding.initial slots) =
              some ⟨[.vector next], finalReads⟩) ↔
          ∃ result after, operation.source.run ctx values initial = .ok (result, after) ∧
            GenericStateEncoding.encodeState operation.state after = some next ∧
            returned = (result.drop operation.source.circuit.outputs.length).map
              fun binding => scalar (valueNumber binding.2))

/-- The claim for one operation whose effects run under guards. The operations
are any whose fields the artifact consumes, and it skips each group whose guard
is false. The compiled plan is not mentioned. -/
def GuardedPinned (operation : Operation) (bytes : ArtifactBytes.Bytes) : Prop :=
  ∃ rows,
    (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
    ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
      ∀ (values : EvalEnv) (inputs : Assignment) (initial : LedgerState)
        (slots next : List NativeState.Slot) (returned : List Scalar),
        CanonicalInputs operation.source.circuit values inputs →
        GenericStateEncoding.AdmittedState operation.state initial slots →
        ((∃ assignment, CanonicalInputs operation.source.circuit values assignment ∧
            ∃ operations finalReads observations,
            (∀ row ∈ rows, GuardedImpactTranscript.ordinaryHolds hash assignment row) ∧
            GuardedStatementConsumption.consumeArtifact bytes assignment
              ⟨operations.flatMap ImpactStatementScalar.opFields,
                finalReads.map NativeState.Cell.value⟩ = some observations ∧
            (∀ op ∈ operations, ShippedTranscript.Fits op) ∧
            GuardedOutputRows.emittedReturnValues assignment rows = returned ∧
            NativeState.run operations (GenericStateEncoding.initial slots) =
              some ⟨[.vector next], finalReads⟩) ↔
          ∃ result after, operation.source.run ctx values initial = .ok (result, after) ∧
            GenericStateEncoding.encodeState operation.state after = some next ∧
            returned = (result.drop operation.source.circuit.outputs.length).map
              fun binding => scalar (valueNumber binding.2))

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

theorem transcript_apply
    (accepted : check ScalarCellTranscript.state transcriptApply.source bytes =
      _root_.Bool.true) :
    Pinned transcriptApply bytes :=
  transcript_apply_exact accepted

/-- One call that returns 65505 and nothing else, and one that is refused. -/
theorem transcript_returns
    (accepted : check ScalarCellTranscript.state transcriptApply.source bytes =
      _root_.Bool.true) :
    ∃ call,
      decodeScalarCallBytes bytes = .ok call ∧
      ∀ hash,
        let takes (delta after : Nat) (returned : List Scalar) :=
          ShippedCertificate.Accepted transcriptApply.source call hash
            [("delta", .uint 255 delta)] [.cell (NativeState.sized 2 (scalar 65500))]
            [.cell (NativeState.sized 2 (scalar after))] returned
        takes 5 65505 [scalar 65505] ∧
        (∀ after returned, takes 5 after returned → returned = [scalar 65505]) ∧
        ∀ after returned, ¬ takes 255 after returned := by
  obtain ⟨call, parsed, decided⟩ := transcript_apply_decides accepted
  exact ⟨call, parsed, fun hash => ⟨(decided hash).1,
    fun _ _ execution => ((decided hash).2.1 _ _ execution).2, fun _ _ => (decided hash).2.2 _ _⟩⟩

theorem guarded_round_trip
    (accepted : ShippedGuardedCertificate.check GuardedScalarMapAdmission.state
      guardedRoundTrip.source bytes = _root_.Bool.true) :
    GuardedPinned guardedRoundTrip bytes :=
  guarded_round_trip_exact accepted

theorem partial_update
    (accepted : ShippedGuardedCertificate.check Issue43GuardedPartialWrites.state
      partialUpdate.source bytes = _root_.Bool.true) :
    GuardedPinned partialUpdate bytes :=
  partial_update_exact accepted

/-- The same inputs with the guard true and false. The first call stores and
returns 5. The second leaves the map empty and returns 0. -/
theorem round_trip_guard
    (accepted : ShippedGuardedCertificate.check GuardedScalarMapAdmission.state
      guardedRoundTrip.source bytes = _root_.Bool.true) :
    ∃ rows,
      (GuardedZkirArtifact.decodeBytes bytes).map GuardedZkirArtifact.View.rows = .ok rows ∧
      ∀ hash,
        let takes (enabled : _root_.Bool) (after : List (NativeState.Cell × NativeState.Cell))
            (returned : List Scalar) :=
          ShippedGuardedCertificate.Accepted guardedRoundTrip.source bytes rows hash
            [("account", .native 7), ("amount", .uint 255 5), ("enabled", .bool enabled)]
            [.map []] [.map after] returned
        (∀ after returned, takes _root_.Bool.true after returned ↔
          after = [(NativeState.field (scalar 7), NativeState.sized 1 (scalar 5))] ∧
            returned = [scalar 5]) ∧
        ∀ after returned, takes _root_.Bool.false after returned ↔
          after = [] ∧ returned = [scalar 0] := by
  obtain ⟨rows, parsed, decided⟩ := guarded_round_trip_decides accepted
  refine ⟨rows, parsed, fun hash => ⟨fun after returned => ?_,
    fun after returned => ?_⟩⟩
  · exact (decided hash _ (List.mem_cons_self) _ _).trans (by simp [eq_comm])
  · exact (decided hash _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _).trans
      (by simp [eq_comm])

/-- A prover chooses the assignment, so nothing outside the circuit makes the
inputs canonical. Whatever assignment the shipped call accepts carries inputs
within their source types, and the call is the source run of those inputs. -/
theorem any_assignment {state : List StateDecl} {source : Entrypoint}
    (accepted : check state source bytes = _root_.Bool.true)
    {call : NativeRelationJson.ScalarCall} (decoded : decodeScalarCallBytes bytes = .ok call)
    {ctx : EvalContext} {hash : Hash} (implementation : HashAgreement ctx hash)
    {assignment : Assignment} {initial : LedgerState} {slots next : List NativeState.Slot}
    {returned : List Scalar} (admitted : GenericStateEncoding.AdmittedState state initial slots)
    (ran : ShippedCertificate.AcceptedBy call hash assignment slots next returned) :
    let values := ShippedApplicability.assignedInputs source.circuit assignment
    CanonicalInputs source.circuit values assignment ∧
      ∃ result after, source.run ctx values initial = .ok (result, after) ∧
        GenericStateEncoding.encodeState state after = some next ∧
        returned = ShippedCertificate.returnedValues source result := by
  have canonical := ShippedCertificate.checked_bytes_canonical accepted decoded ran
  obtain ⟨_, parsed, exact⟩ := ShippedCertificate.checked_bytes_accepted_iff accepted
  cases Except.ok.inj (decoded.symm.trans parsed)
  exact ⟨canonical, (exact ctx hash implementation _ _ _ _ _ _ canonical admitted).mp
    ⟨assignment, canonical, ran⟩⟩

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

/-- Soundness for any public groups, not only those of the named operations. -/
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
      source.circuit.run ctx values = .ok outputs ∧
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
      ``ShippedCertificate.checked_circuit_accepted_iff,
      ``ShippedCertificate.checked_bytes_canonical, ``any_assignment,
      ``ShippedGuardedCertificate.checked_bytes_canonical,
      ``ShippedGuarded.guarded_entrypoint_run_sound,
      ``ShippedGuardedWitness.guarded_run_complete, ``ShippedGuardedCertificate.check_sound,
      ``ShippedGuardedCertificate.checked_bytes_accepted_iff, ``guarded_round_trip,
      ``partial_update, ``round_trip_guard, ``guarded_round_trip_decides,
      ``partial_update_decides, ``bounded_apply, ``counter_advance, ``supply_add,
      ``transcript_apply, ``transcript_returns, ``bounded_circuit,
      ``relation_iff, ``returns_sound, ``bounded_apply_decides, ``supply_add_decides,
      ``transcript_apply_decides] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private def fileBytes (json : Json) : ArtifactBytes.Bytes :=
  (json.pretty ++ "\n").toUTF8.data.toList

private def rowsOf (json : Json) : Except String (Array Json) :=
  Native.arrayField json "instructions"

private def withRows (json : Json) (rows : Array Json) : Except String Json := do
  pure (.obj ((← json.getObj?).insert "instructions" (.arr rows)))

/-- Positions of the rows with this opcode that satisfy `selected`. -/
private def positions (rows : Array Json) (opcode : String)
    (selected : Json → _root_.Bool := fun _ => _root_.Bool.true) : List Nat :=
  (rows.toList.zipIdx.filter fun row =>
    (row.1.getObjValAs? String "op").toOption == some opcode && selected row.1).map (·.2)

private def dropLast (json : Json) (opcode : String) : Except String Json := do
  let rows ← rowsOf json
  let some index := (positions rows opcode).getLast? | throw s!"no {opcode} row to remove"
  withRows json (rows.eraseIdx! index)

private def setLast (json : Json) (opcode key : String) (value : Json)
    (selected : Json → _root_.Bool := fun _ => _root_.Bool.true) : Except String Json := do
  let rows ← rowsOf json
  let some index := (positions rows opcode selected).getLast? | throw s!"no {opcode} row to change"
  let row ← rows[index]!.getObj?
  withRows json (rows.set! index (.obj (row.insert key value)))

private def guardedBySource (row : Json) : _root_.Bool :=
  match row.getObjValAs? String "guard" with
  | .ok guard => guard.startsWith "%"
  | .error _ => _root_.Bool.false

/-- The file with its last two transcript rows exchanged. -/
private def swapEffects (json : Json) : Except String Json := do
  let rows ← rowsOf json
  let last :: before :: _ := (positions rows "impact").reverse | throw "fewer than two impact rows"
  withRows json ((rows.set! last rows[before]!).set! before rows[last]!)

/-- One emitted file with the check under test and the decoder that every
altered copy still has to pass. -/
private structure Artifact where
  name : String
  path : System.FilePath
  admits : ArtifactBytes.Bytes → _root_.Bool
  decodes : ArtifactBytes.Bytes → _root_.Bool
  /-- Why the check refuses the contract state whatever the file holds. -/
  refusal : Option String

private def Artifact.parse (artifact : Artifact) : IO Json := do
  IO.ofExcept (ArtifactBytes.parse (← IO.FS.readBinFile artifact.path).data.toList)

/-- Require that a changed copy of the file decodes and fails the check. -/
private def Artifact.refuses (artifact : Artifact) (change : String)
    (alter : Json → Except String Json) : IO Unit := do
  let shipped ← artifact.parse
  let altered := fileBytes (← IO.ofExcept (alter shipped))
  if altered == fileBytes shipped then
    throw (IO.userError s!"{artifact.name}: {change} left the file unchanged")
  unless artifact.decodes altered do
    throw (IO.userError s!"{artifact.name}: {change} no longer decodes")
  if artifact.admits altered then
    throw (IO.userError s!"{artifact.name}: accepted {change}")

/-- Check one file, then require rejection without its last range check,
without its last assertion, and with the rewrites switched off. -/
private def Artifact.replay (artifact : Artifact) (changed : _root_.Bool)
    (baseline : Json) : IO Unit := do
  let name := artifact.name
  let bytes := (← IO.FS.readBinFile artifact.path).data.toList
  unless artifact.admits bytes do
    throw (IO.userError s!"{name}: {artifact.refusal.getD "shipped bytes failed the check"}")
  let shipped ← artifact.parse
  unless fileBytes shipped == bytes do
    throw (IO.userError s!"{name}: re-encoding changed the unaltered file")
  let before := (← IO.ofExcept (rowsOf baseline)).size
  let after := (← IO.ofExcept (rowsOf shipped)).size
  unless (bytes != fileBytes baseline) == changed do
    throw (IO.userError s!"{name}: unexpected effect of the default rewrites")
  if changed && artifact.admits (fileBytes baseline) then
    throw (IO.userError s!"{name}: accepted the relation built with rewrites off")
  for opcode in ["constrain_bits", "assert"] do
    artifact.refuses s!"a removed {opcode} row" (dropLast · opcode)
  IO.println s!"{name}: rewrites off {before} rows, shipped {after} rows, {bytes.length} bytes"

/-- Require rejection of files that return another value, or none. -/
private def Artifact.replayReturns (artifact : Artifact) (other : String) : IO Unit := do
  for values in [[other], []] do
    artifact.refuses s!"returned values {values}" (setLast · "output" "vals" (toJson values))

/-- Require rejection of files that always run an effect or read that the
source guards, or that publish the transcript rows in another order. -/
private def Artifact.replayGuards (artifact : Artifact) (reads : _root_.Bool) : IO Unit := do
  artifact.refuses "a transcript row without its guard"
    (setLast · "impact" "guard" "0x01" guardedBySource)
  artifact.refuses "a changed effect order" swapEffects
  if reads then
    artifact.refuses "a ledger read without its guard"
      (setLast · "public_input" "guard" .null guardedBySource)

private def baselineOf (operation : Operation) : IO Json :=
  IO.ofExcept ((Zkir.lowerEntrypoint operation.state operation.source).mapError (·.message))

private def strictArtifact (name : String) (operation : Operation) (path : System.FilePath) :
    Artifact :=
  ⟨name, path, check operation.state operation.source,
    fun bytes => (decodeScalarCallBytes bytes).isOk, stateRefusal operation.state⟩

/-- The strict decoder refuses guarded files, so these use the guarded one. -/
private def guardedArtifact (name : String) (operation : Operation) (path : System.FilePath) :
    Artifact :=
  ⟨name, path, ShippedGuardedCertificate.check operation.state operation.source,
    fun bytes => (GuardedZkirArtifact.decodeBytes bytes).isOk, stateRefusal operation.state⟩

/-- Run the source that the kernel cannot evaluate, once accepted and once refused. -/
private def replayCounterSource : IO Unit := do
  let run (next : Nat) := counterAdvance.source.run (context fun _ => scalar 0)
    [("expected", .uint 255 next), ("$helper1", .uint 255 7), ("$helper4", .uint 255 next)]
    {cells := [("count", .uint 255 7)]}
  unless (run 8).isOk do throw (IO.userError "PrivateStateCounter.advance: valid increment failed")
  let .error "helper assertion failed" := run 9 |
    throw (IO.userError "PrivateStateCounter.advance: unexpected source result")

private def replayUnguarded (directory : System.FilePath) : IO Unit := do
  for (name, operation, file, changed) in [
      ("BoundedScalars.apply", boundedApply, "BoundedScalars.apply.zkir", _root_.Bool.true),
      ("PrivateStateCounter.advance", counterAdvance,
        "NoctiumExamples.PrivateStateCounter.advance.zkir", _root_.Bool.true),
      ("PublicSupply.addSupply", supplyAdd, "OpenZeppelinPort.PublicSupply.addSupply.zkir",
        _root_.Bool.false)] do
    (strictArtifact name operation (directory / file)).replay changed (← baselineOf operation)
  let transcript := strictArtifact "ScalarCellTranscript.apply" transcriptApply
    (directory / "ScalarCellTranscript.apply.zkir")
  transcript.replay _root_.Bool.false (← baselineOf transcriptApply)
  transcript.replayReturns "%input_before"

private def replayGuarded (directory : System.FilePath) : IO Unit := do
  let roundTrip := guardedArtifact "GuardedScalarMapAdmission.guardedRoundTrip" guardedRoundTrip
    (directory / "GuardedScalarMapAdmission.guardedRoundTrip.zkir")
  roundTrip.replay _root_.Bool.false (← baselineOf guardedRoundTrip)
  roundTrip.replayReturns "%input_amount"
  roundTrip.replayGuards _root_.Bool.true
  let partialWrites := guardedArtifact "Issue43GuardedPartialWrites.update" partialUpdate
    (directory / "Issue43GuardedPartialWrites.update.zkir")
  partialWrites.replay _root_.Bool.true (← baselineOf partialUpdate)
  partialWrites.replayGuards _root_.Bool.false

def replay (directory : System.FilePath) : IO Unit := do
  replayUnguarded directory
  replayGuarded directory
  let baseline ← IO.ofExcept ((Zkir.lowerCircuit boundedRelation).mapError (·.message))
  let standalone : Artifact := ⟨"boundedRelation", directory / "boundedRelation.zkir",
    checkCircuit boundedRelation,
    fun bytes => ((ArtifactBytes.parse bytes).bind NativeRelationJson.decode).isOk, none⟩
  standalone.replay _root_.Bool.true baseline
  replayCounterSource
  IO.println ("Shipped operations passed. Removed checks, removed assertions, altered " ++
    "returns, removed guards and reordered effects rejected.")

/-! One of the test contracts already declares `main`, so the replay runs
while this file is elaborated. A failure is a compile error. -/

#eval show IO Unit from do
  let some directory ← IO.getEnv "SHIPPED_ARTIFACTS"
    | throw (IO.userError "SHIPPED_ARTIFACTS must name the artifact directory")
  replay directory

end Noctium.ShippedOperationsReplay
