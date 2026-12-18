import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def roles : List (Name × Name) := [
  (`Noctium.BoundedScalarsPolicyModel.soundness, `Noctium.BoundedScalarsPolicyBridge.soundness),
  (`Noctium.BoundedScalarsPolicyModel.completeness, `Noctium.BoundedScalarsPolicyBridge.completeness),
  (`Noctium.BoundedScalarsPolicyModel.rejected, `Noctium.BoundedScalarsPolicyBridge.rejected),
  (`Noctium.BoundedScalarsPolicyModel.progress, `Noctium.BoundedScalarsPolicyBridge.progress),
  (`Noctium.BoundedScalarsPolicyModel.public_transcript, `Noctium.BoundedScalarsPolicyBridge.public_transcript)]

/-- Compare every candidate against all five independently exported statements.
The four wrong pairings per theorem must return false, never a kernel error. -/
private def check (env : Environment) (anchor proof : Name) : IO Json := do
  let some (.thmInfo candidate) := env.toKernelEnv.find? proof |
    throw (IO.userError s!"expected a theorem at {proof}")
  unless candidate.levelParams.isEmpty do
    throw (IO.userError s!"unexpected universe parameters for {proof}")
  for (name, _) in roles do
    let some (.defnInfo statement) := env.toKernelEnv.find? name |
      throw (IO.userError s!"expected an independent statement at {name}")
    unless statement.type == mkSort .zero && statement.levelParams.isEmpty do
      throw (IO.userError s!"expected closed proposition at {name}")
    match Kernel.isDefEq env {} candidate.type statement.value with
    | .ok same =>
      unless same == (name == anchor) do
        throw (IO.userError s!"wrong statement pairing {proof} and {name}")
    | .error _ => throw (IO.userError s!"kernel comparison failed for {proof} and {name}")
  let axioms ← IO.ofExcept (Audit.axiomsIn env proof)
  let text ← PrettyPrinter.ppExprLegacy env {} {} (({} : Options).setBool `pp.fullNames true) candidate.type
  return Json.mkObj [
    ("statement", toJson anchor.toString), ("proof", toJson proof.toString),
    ("axioms", toJson (axioms.map Name.toString)), ("proposition", toJson text.pretty)]

/-- The caller must authenticate the model export before replay. Neither
producer module is imported into this process. -/
def main (args : List String) : IO Unit := do
  let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
  let env ← GenericStateExportAudit.replayExports model candidate
    (roles.map Prod.fst) (roles.map Prod.snd)
  let rows ← roles.mapM fun (anchor, proof) => check env anchor proof
  IO.println (toJson rows).compress
