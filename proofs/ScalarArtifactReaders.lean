import proofs.BoundedScalarsRawABI
import Noctium.Verification.ShippedCertificate
import Noctium.Verification.RangeDedupAcceptedEntrypoint

namespace Noctium.ScalarArtifactReaders

open Lean Backend Verification NativeRelation NativeRelationJson

private def instructions (json : Json) (expected : Program) : Except String Unit := do
  let rows ← Native.arrayField json "instructions"
  unless (← rows.toList.mapM decodeInstruction) == expected.instructions do
    throw "decoded instruction sequence differs from the relation"

private def call (bytes : ArtifactBytes.Bytes) (mode : Zkir.Rewrites) : Except String Unit := do
  let raw ← (Zkir.lowerEntrypoint BoundedScalars.state BoundedScalarsVerification.applyEntry mode).mapError
    (·.message)
  unless bytes == (raw.pretty ++ "\n").toUTF8.data.toList do throw "wrong scalar emission"
  let decoded ← ScalarCellZkirByteBinding.decodeScalarCallBytes bytes
  unless decide (decoded = (← decodeScalarCall raw)) do throw "wrong scalar byte decoding"
  instructions raw decoded.body

def check (plan emitted optimized standalone : ArtifactBytes.Bytes) : Except String Unit := do
  let selected := BoundedScalarsVerification.applyEntry
  unless BoundedScalarsIdentity.check BoundedScalarsRelation.program BoundedScalarsImpact.referencePlan
      plan emitted do throw "wrong bounded certificate"
  let decoded ← BoundedScalarsOperation.decode emitted
  unless decide (decoded = ⟨[], BoundedScalarsRelation.program⟩) do throw "wrong bounded call"
  unless ShippedCertificate.check BoundedScalars.state selected emitted do throw "wrong shipped call"
  call emitted .rangeAndAssertions
  call optimized .includingComparisons
  let baseline ← (Zkir.lowerEntrypoint BoundedScalars.state selected).mapError (·.message)
  let original ← decodeScalarCall baseline
  instructions baseline original.body
  let rows ← Native.arrayField baseline "instructions"
  let reduced ← (Backend.RangeDedup.run rows).toList.mapM decodeInstruction
  let shipped := Backend.RangeDedup.removeDuplicateAssertions (Backend.RangeDedup.run rows)
  unless reduced == (← decodeScalarCall (baseline.setObjVal! "instructions"
      (.arr (Backend.RangeDedup.run rows)))).body.instructions &&
      (← shipped.toList.mapM decodeInstruction) == decoded.body.instructions do
    throw "range and assertion passes changed the decoded relation"
  let compared ← ScalarCellZkirByteBinding.decodeScalarCallBytes optimized
  unless (← (Backend.RangeDedup.reuseComparisons shipped).toList.mapM decodeInstruction) ==
      compared.body.instructions do throw "wrong comparison reuse"
  unless ShippedCertificate.checkCircuit boundedRelation standalone do throw "wrong shipped circuit"
  let circuit ← (Zkir.lowerCircuit boundedRelation).mapError (·.message)
  let program ← decode circuit
  instructions circuit program
  let actual ← decode (← ArtifactBytes.parse standalone)
  unless actual.instructions == (← (ShippedRewrites.rewrittenRows
      (← Native.arrayField circuit "instructions")).toList.mapM decodeInstruction) do
    throw "standalone instruction mismatch"

end Noctium.ScalarArtifactReaders
