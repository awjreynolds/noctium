import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

/- PairCaller inspects a foreign claim and the initializer evaluates constructor
expressions. Each has dedicated propositions. Neither proves a generic entrypoint
AuditPolicy. The invoking checker must independently pin each model export. -/
private structure Role where
  label : String
  anchor : Name
  proof : Name

private def selection (operation layer : String) : IO (List Role × Name) := do
  let (ns, nativeControl) ← match operation with
    | "--caller" => pure (`Noctium.SDKPairCallerVerification, "functional")
    | "--initializer" => pure (`Noctium.SDKInitializerVerification, "accepted")
    | _ => throw (IO.userError "expected --caller or --initializer")
  let role := fun label anchor proof => Role.mk label (ns.str anchor) (ns.str proof)
  match layer with
  | "--source" =>
    return ([role "functional" "Functional" "functional", role "privacy" "Privacy" "privacy"],
      ns.str "accepted")
  | "--native" =>
    return ([role "native-soundness" "Soundness" "soundness",
      role "native-completeness" "Completeness" "completeness"], ns.str nativeControl)
  | _ => throw (IO.userError "expected --source or --native")

private def theoremType (env : Environment) (proof : Name) : IO Lean.Expr := do
  let some (.thmInfo term) := env.toKernelEnv.find? proof |
    throw (IO.userError s!"expected theorem {proof}")
  unless term.levelParams.isEmpty do throw (IO.userError s!"polymorphic theorem {proof}")
  return term.type

/-- Replay each export pair in a fresh kernel. A missing control theorem or
failed replay is an error. Both controls must reach the exact type comparison. -/
def main (args : List String) : IO Unit := do
  let [model, candidate, operation, layer] := args |
    throw (IO.userError "expected MODEL PROOFS (--caller | --initializer) (--source | --native)")
  let (roles, weaker) ← selection operation layer
  let env ← GenericStateExportAudit.replayExports model candidate
    (roles.map Role.anchor) (weaker :: roles.map Role.proof)
  let records ← roles.mapM fun role => do
    let some (.defnInfo statement) := env.toKernelEnv.find? role.anchor |
      throw (IO.userError s!"expected definition {role.anchor}")
    unless statement.type == mkSort .zero && statement.levelParams.isEmpty do
      throw (IO.userError s!"expected proposition {role.anchor}")
    let required := mkConst role.anchor
    unless (← theoremType env role.proof) == required do
      throw (IO.userError s!"wrong statement for {role.proof}")
    for other in weaker :: roles.map Role.proof do
      if other != role.proof && (← theoremType env other) == required then
        throw (IO.userError s!"accepted {other} as {role.anchor}")
    let axioms ← IO.ofExcept (Audit.axiomsIn env role.proof)
    let options := ({} : Options).setBool `pp.fullNames true
    let text ← try
        pure (← PrettyPrinter.ppExprLegacy env {} {} options statement.value).pretty
      catch _ => pure (toString statement.value)
    pure <| Json.mkObj [
      ("schemaVersion", toJson (1 : Nat)), ("role", toJson role.label),
      ("proofDeclaration", toJson role.proof.toString), ("obligationDeclaration", toJson role.anchor.toString),
      ("policyDeclaration", toJson role.anchor.toString), ("proposition", toJson role.anchor.toString),
      ("policyNormalizedProposition", toJson text), ("axioms", toJson (axioms.map Name.toString))]
  IO.println (toJson records).compress
