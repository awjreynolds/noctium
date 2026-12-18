import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

def main (args : List String) : IO Unit := do
  let [operation, model, proof] := args | throw (IO.userError "expected operation, model and proof exports")
  let policyAnchors (policy : Name) := [`Noctium.Verification.FunctionalObligation,
      `Noctium.Verification.PrivacyObligation, policy]
  let (anchors, roots) ← match operation with
    | "source-execution" => pure ([`String.toList],
        [`Noctium.FoundationSourceExecution.bounded_execution,
         `Noctium.FoundationSourceExecution.bounded_decision,
         `Noctium.FoundationSourceExecution.claim_execution,
         `Noctium.FoundationSourceExecution.claim_decision,
         `Noctium.FoundationSourceExecution.crossed_entrypoints])
    | "source-bridge" => pure ([`String.toList],
        [`Noctium.FoundationSourceBridge.bounded, `Noctium.FoundationSourceBridge.claim])
    | "BoundedScalars.apply" => pure (policyAnchors `Noctium.BoundedScalarsVerification.policy,
        [`Noctium.BoundedScalarsElaboration.exact_declaration,
         `Noctium.BoundedScalarsElaboration.decision,
         `Noctium.BoundedScalarsElaboration.rejects_swapped_visibility,
         `Noctium.BoundedScalarsElaboration.rejects_changed_total_guard,
         `Noctium.BoundedScalarsElaboration.rejects_added_return])
    | "PrivateClaim.claim" => pure (policyAnchors `Noctium.PrivateClaimVerification.policy,
        [`Noctium.PrivateClaimElaboration.exact_declaration,
         `Noctium.PrivateClaimElaboration.decision,
         `Noctium.PrivateClaimElaboration.rejects_bypassed_absence,
         `Noctium.PrivateClaimElaboration.rejects_public_direction])
    | _ => throw (IO.userError "unknown Foundation operation")
  let env ← GenericStateExportAudit.replayExports model proof anchors roots
  let entries ← roots.mapM fun root => do
    let some (.thmInfo theoremInfo) := env.toKernelEnv.find? root |
      throw (IO.userError s!"expected theorem {root}")
    let axioms ← IO.ofExcept (Audit.axiomsIn env root)
    let text ← PrettyPrinter.ppExprLegacy env {} {} (({} : Options).setBool `pp.fullNames true) theoremInfo.type
    pure (root.toString, Json.mkObj [("axioms", toJson (axioms.map Name.toString)),
                                     ("proposition", toJson text.pretty)])
  IO.println (Json.mkObj entries).compress
