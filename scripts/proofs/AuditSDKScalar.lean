import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def roles : List (Name × Name) := [
  (`Noctium.SDKScalarVerification.Soundness, `Noctium.SDKScalarVerification.soundness),
  (`Noctium.SDKScalarVerification.Completeness, `Noctium.SDKScalarVerification.completeness)]

/-- Only declaration data enters the fresh kernel. The policy and both
proposition bodies come from a separate pinned model export. -/
def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
  let env ← GenericStateExportAudit.replayExports model candidate
    (roles.map Prod.fst) (roles.map Prod.snd)
  let records ← roles.mapM fun (anchor, proof) => do
    let some (.defnInfo statement) := env.toKernelEnv.find? anchor |
      throw (IO.userError s!"expected definition {anchor}")
    let some (.thmInfo term) := env.toKernelEnv.find? proof |
      throw (IO.userError s!"expected theorem {proof}")
    unless statement.type == mkSort .zero && statement.levelParams.isEmpty &&
        term.levelParams.isEmpty && term.type == mkConst anchor do
      throw (IO.userError s!"wrong statement for {proof}")
    let axioms ← IO.ofExcept (Audit.axiomsIn env proof)
    let options := ({} : Options).setBool `pp.fullNames true
    let text ← try
        pure (← PrettyPrinter.ppExprLegacy env {} {} options statement.value).pretty
      catch _ => pure (toString statement.value)
    pure <| Json.mkObj [
      ("schemaVersion", toJson (1 : Nat)), ("role", toJson ("native-" ++ proof.getString!)),
      ("proofDeclaration", toJson proof.toString), ("obligationDeclaration", toJson anchor.toString),
      ("policyDeclaration", toJson anchor.toString), ("proposition", toJson anchor.toString),
      ("policyNormalizedProposition", toJson text), ("axioms", toJson (axioms.map Name.toString))]
  IO.println (toJson records).compress
