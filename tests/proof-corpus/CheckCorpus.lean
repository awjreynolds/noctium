import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

/-- Compare one submitted proof with one frozen statement. A failed kernel
comparison is reported apart from a genuine difference. -/
private def check (env : Environment) (anchor proof : Name) : Except String (Lean.Expr × Array Name) := do
  let some (.defnInfo model) := env.toKernelEnv.find? anchor | throw "missing_statement"
  let some (.thmInfo candidate) := env.toKernelEnv.find? proof | throw "expected_theorem"
  unless model.levelParams.isEmpty && candidate.levelParams.isEmpty && model.type == mkSort .zero do
    throw "unexpected_statement_type"
  match Kernel.isDefEq env {} candidate.type model.value with
  | .ok true => pure ()
  | .ok false => throw "wrong_statement"
  | .error _ => throw "comparison_failed"
  return (candidate.type, ← Audit.axiomsIn env proof)

/-- Replay the exported proofs in an empty kernel. PAIRS is a JSON list of
`[anchor, proof]` names. No proof module is imported here. -/
def main (args : List String) : IO UInt32 := do
  try
    let [model, candidate, pairsPath] := args | throw (IO.userError "expected MODEL PROOFS PAIRS")
    let pairs : List (String × String) ← IO.ofExcept <|
      (Json.parse (← IO.FS.readFile pairsPath)).bind fromJson?
    let names := pairs.map fun (anchor, proof) => (anchor.toName, proof.toName)
    if names.isEmpty then throw (IO.userError "empty_corpus")
    let env ← GenericStateExportAudit.replayExports model candidate
      (names.map Prod.fst).eraseDups (names.map Prod.snd).eraseDups
    let rows := names.map fun (anchor, proof) =>
      let result := match check env anchor proof with
        | .ok (proposition, axioms) => [("proposition", toJson (toString proposition)),
            ("axioms", toJson (axioms.map Name.toString))]
        | .error error => [("error", toJson error)]
      Json.mkObj ([("anchor", toJson anchor.toString), ("proof", toJson proof.toString)] ++ result)
    IO.println (toJson rows).compress
    return 0
  catch error =>
    IO.eprintln (toString error)
    return 1
