import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

/-- Replay declaration data in a new kernel. The caller independently pins
both complete exports before invoking this checker. -/
def main (args : List String) : IO Unit := do
  let [model, proof] := args | throw (IO.userError "expected reviewed model and proof exports")
  let roots := [`BoundedScalarsObservedHistoryCertificate.call_decoded,
                `BoundedScalarsObservedHistoryCertificate.plan_schedule,
                `BoundedScalarsObservedHistoryCertificate.source_history,
                `BoundedScalarsObservedHistoryCertificate.history_shape]
  let env ← GenericStateExportAudit.replayExports model proof [] roots
  for root in roots do
    let some (.thmInfo _) := env.toKernelEnv.find? root |
      throw (IO.userError s!"expected theorem {root}")
    discard <| IO.ofExcept (Audit.axiomsIn env root)
  IO.println "Fresh kernel checked the scalar history theorem specialized to reviewed bytes and its axioms."
