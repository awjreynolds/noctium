import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def anchor : Name := `Noctium.SDKScalarRegistration.Preservation
private def proof : Name := `Noctium.SDKScalarRegistration.preservation

/-- Check the fixed ScalarWitness elaboration statement from separate exports.
The caller verifies the trusted model digest before invoking this kernel replay. -/
def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
  let env ← GenericStateExportAudit.replayExports model candidate [anchor] [proof]
  let some (.defnInfo statement) := env.toKernelEnv.find? anchor |
    throw (IO.userError s!"expected definition {anchor}")
  unless statement.type == mkSort .zero && statement.levelParams.isEmpty do
    throw (IO.userError s!"expected monomorphic Prop {anchor}")
  let some (.thmInfo term) := env.toKernelEnv.find? proof |
    throw (IO.userError s!"expected theorem {proof}")
  unless term.levelParams.isEmpty && term.type == mkConst anchor do
    throw (IO.userError s!"wrong statement for {proof}")
  let axioms ← IO.ofExcept (Audit.axiomsIn env proof)
  let options := ({} : Options).setBool `pp.fullNames true
  let text ← try
      pure (← PrettyPrinter.ppExprLegacy env {} {} options statement.value).pretty
    catch _ => pure (toString statement.value)
  IO.println <| (Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)), ("role", toJson ("elaboration" : String)),
    ("proofDeclaration", toJson proof.toString), ("obligationDeclaration", toJson anchor.toString),
    ("policyDeclaration", toJson anchor.toString), ("proposition", toJson anchor.toString),
    ("policyNormalizedProposition", toJson text), ("axioms", toJson (axioms.map Name.toString))
  ]).compress
