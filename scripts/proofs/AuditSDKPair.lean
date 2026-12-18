import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def roles : List (Name × Name) := [
  (`Noctium.SDKPairWitnessVerification.Soundness, `Noctium.SDKPairWitnessVerification.soundness),
  (`Noctium.SDKPairWitnessVerification.Completeness, `Noctium.SDKPairWitnessVerification.completeness)]

private def sourceOnly : Name := `Noctium.SDKPairWitnessVerification.accepted

/-- The native theorem must refer directly to the reviewed proposition.
A theorem about the source result alone omits the decoded operation. -/
private def checkRole (env : Environment) (anchor proof : Name) :
    Except String (Lean.Expr × Array Name) := do
  let some (.defnInfo statement) := env.toKernelEnv.find? anchor |
    throw s!"expected definition {anchor}"
  let some (.thmInfo term) := env.toKernelEnv.find? proof |
    throw s!"expected theorem {proof}"
  unless statement.type == mkSort .zero && statement.levelParams.isEmpty &&
      term.levelParams.isEmpty do
    throw s!"invalid role declarations for {proof}"
  unless term.type == mkConst anchor do
    throw s!"wrong statement for {proof}"
  return (statement.value, ← Audit.axiomsIn env proof)

/-- Reject only at the statement comparison. A missing theorem or failed
kernel replay cannot stand in for a successful negative control. -/
private def expectWrongStatement (env : Environment) (anchor proof : Name) : IO Unit := do
  match checkRole env anchor proof with
  | .error message =>
    unless message == s!"wrong statement for {proof}" do
      throw (IO.userError message)
  | .ok _ => throw (IO.userError s!"accepted {proof} as {anchor}")

/-- The caller pins the model separately. Only exported declaration data
enters the fresh kernel, including the source theorem used as a control. -/
def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
  let env ← GenericStateExportAudit.replayExports model candidate
    (roles.map Prod.fst) (sourceOnly :: roles.map Prod.snd)
  let records ← roles.mapM fun (anchor, proof) => do
    let (statement, axioms) ← IO.ofExcept (checkRole env anchor proof)
    for (_, other) in roles do
      if other != proof then expectWrongStatement env anchor other
    expectWrongStatement env anchor sourceOnly
    let options := ({} : Options).setBool `pp.fullNames true
    let text ← try
        pure (← PrettyPrinter.ppExprLegacy env {} {} options statement).pretty
      catch _ => pure (toString statement)
    pure <| Json.mkObj [
      ("schemaVersion", toJson (1 : Nat)), ("role", toJson ("native-" ++ proof.getString!)),
      ("proofDeclaration", toJson proof.toString), ("obligationDeclaration", toJson anchor.toString),
      ("policyDeclaration", toJson anchor.toString), ("proposition", toJson anchor.toString),
      ("policyNormalizedProposition", toJson text), ("axioms", toJson (axioms.map Name.toString))]
  IO.println (toJson records).compress
