import Noctium.Verification.HelperRules
import proofs.HelperLowering
import tests.HelperLowering

/-! Replay the helper theorems on the files an ordinary build wrote. The pinned
statement spells out the claim, so weakening a definition stops this file from
compiling. -/

namespace Noctium.HelperLoweringReplay

open Lean Backend Verification NativeRelation ScalarNormalization
open HelperCertificate (inspect)
open HelperLowering (compiled program Vault)
open HelperLoweringProof
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ShippedCertificate (check)

/-- An accepted execution of the bytes is a finished run of the source helper. -/
theorem pinned {name : String} {left : Nat} {bytes : ArtifactBytes.Bytes}
    (lowered : inspect program name (compiled name) = .ok left)
    (shipped : check Vault.state (compiled name) bytes = _root_.Bool.true) :
    ∃ call,
      decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (initial : LedgerState) (slots next : List NativeState.Slot)
          (returned : List Scalar),
          GenericStateEncoding.AdmittedState Vault.state initial slots →
          ((∃ assignment, CanonicalInputs (compiled name).circuit values assignment ∧
              ∃ streams publicGroups operations finalReads,
              CircuitSatisfies hash call.body streams assignment publicGroups ∧
              publicGroups.flatten = (operations.map NativeState.Op.fields).flatten ∧
              (∀ op ∈ operations, ShippedTranscript.Fits op) ∧
              call.body.returns assignment = returned ∧
              NativeState.run operations (GenericStateEncoding.initial slots) =
                some ⟨[.vector next], finalReads⟩) ↔
            ∃ value after,
              HelperSource.run program name ctx.poseidon2 values initial = .ok (value, after) ∧
              GenericStateEncoding.encodeState Vault.state after = some next ∧
              returned = (((compiled name).returns.map fun result => (result.name, result.ty)).zip
                value.leaves).map fun item =>
                  scalar (valueNumber (HelperSource.encode item.1.2 item.2))) := by
  obtain ⟨call, parsed, exact⟩ := follows lowered shipped
  refine ⟨call, parsed, fun ctx hash agreement values initial slots next returned
    admitted => (exact ctx hash agreement values initial slots next returned admitted).trans ?_⟩
  simp [HelperShipped.returnedLeaves, HelperCertificate.named, HelperCertificate.shape,
    Function.comp_def]

run_cmd do
  for root in [``pinned, ``transfer_decides, ``batch_follows,
      ``HelperLowering.transfer_aliased, ``HelperLowering.transfer_overflow,
      ``HelperCertificate.checked_entrypoint, ``HelperCertificate.checked_circuit,
      ``HelperRules.call_rule, ``HelperRules.call_isolated, ``HelperRules.shadow_rule,
      ``HelperRules.argument_failure, ``HelperRules.helper_failure, ``HelperRules.loop_zero,
      ``HelperRules.loop_step, ``HelperRules.loop_append, ``HelperRules.loop_failure,
      ``HelperRules.loop_invariant, ``HelperRules.index_rule, ``HelperRules.equality_rule,
      ``HelperRules.equality_no_leaves, ``HelperRules.slice_rule, ``HelperRules.stored_rule,
      ``HelperRules.cell_read_after_write, ``HelperRules.cell_last_write,
      ``HelperRules.cell_other, ``HelperRules.map_read_after_write,
      ``HelperRules.map_last_write, ``HelperRules.map_other_key] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

private def fileBytes (json : Json) : ArtifactBytes.Bytes :=
  (json.pretty ++ "\n").toUTF8.data.toList

private def rowsOf (json : Json) : Except String (Array Json) :=
  Native.arrayField json "instructions"

private def positions (rows : Array Json) (opcode : String) : List Nat :=
  (rows.toList.zipIdx.filter fun row =>
    (row.1.getObjValAs? String "op").toOption == some opcode).map (·.2)

private def withRows (json : Json) (change : Array Json → Except String (Array Json)) :
    Except String Json := do
  pure (.obj ((← json.getObj?).insert "instructions" (.arr (← change (← rowsOf json)))))

private def dropLast (opcode : String) (rows : Array Json) : Except String (Array Json) := do
  let some index := (positions rows opcode).getLast? | throw s!"no {opcode} row to remove"
  pure (rows.eraseIdx! index)

/-- Exchange the last two ledger effects, which reorders the final helper call. -/
private def swapEffects (rows : Array Json) : Except String (Array Json) := do
  let last :: before :: _ := (positions rows "impact").reverse | throw "fewer than two impact rows"
  pure ((rows.set! last rows[before]!).set! before rows[last]!)

/-- Return another value of the call. -/
private def otherReturn (rows : Array Json) : Except String (Array Json) := do
  let some index := (positions rows "output").getLast? | throw "no output row"
  let row ← rows[index]!.getObj?
  pure (rows.set! index (.obj (row.insert "vals" (toJson ["0x07"]))))

private def replay (directory : System.FilePath) (name : String) : IO Unit := do
  let source := compiled name
  let .ok _ := inspect program name source | throw (IO.userError s!"{name}: helper check failed")
  let path := directory / s!"HelperLowering.Vault.{name}.zkir"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless check Vault.state source bytes do
    throw (IO.userError s!"{name}: shipped bytes failed the check")
  let shipped ← IO.ofExcept (ArtifactBytes.parse bytes)
  unless fileBytes shipped == bytes do
    throw (IO.userError s!"{name}: re-encoding changed the unaltered file")
  for (change, alter) in [("a removed range check", dropLast "constrain_bits"),
      ("a removed assertion", dropLast "assert"), ("a changed effect order", swapEffects),
      ("another returned value", otherReturn)] do
    let altered := fileBytes (← IO.ofExcept (withRows shipped alter))
    if altered == bytes then throw (IO.userError s!"{name}: {change} left the file unchanged")
    unless (decodeScalarCallBytes altered).isOk do
      throw (IO.userError s!"{name}: {change} no longer decodes")
    if check Vault.state source altered then throw (IO.userError s!"{name}: accepted {change}")
  IO.println s!"{name}: {(← IO.ofExcept (rowsOf shipped)).size} rows, {bytes.length} bytes"

#eval show IO Unit from do
  let some directory ← IO.getEnv "HELPER_ARTIFACTS"
    | throw (IO.userError "HELPER_ARTIFACTS must name the artifact directory")
  for name in ["transfer", "batch"] do replay directory name
  IO.println "Helper lowering passed. Altered relation files rejected."

end Noctium.HelperLoweringReplay
