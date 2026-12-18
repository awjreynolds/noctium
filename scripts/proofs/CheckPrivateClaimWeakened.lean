import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

/-- Audit.check maps a kernel comparison error and a genuine type mismatch to
the same diagnostic. Require a completed comparison on the same exports. -/
def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL WEAKENED")
  let policy := `Noctium.PrivateClaimVerification.policy
  let proof := `PrivateClaimAuditNegative.weakened
  let env ← GenericStateExportAudit.replayExports model candidate
    [``FunctionalObligation, ``PrivacyObligation, policy] [proof]
  let some (.thmInfo theoremInfo) := env.toKernelEnv.find? proof |
    throw (IO.userError "expected a theorem for the weakened proposition")
  let expected := mkApp (mkConst ``FunctionalObligation) (mkConst policy)
  match Kernel.isDefEq env {} theoremInfo.type expected with
  | .ok false => pure ()
  | .ok true => throw (IO.userError "weakened proposition matches the functional obligation")
  | .error _ => throw (IO.userError "kernel failed to compare the weakened proposition")
