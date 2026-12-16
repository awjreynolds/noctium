import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

private def roles : List (Name × Name) := [
  (`MintAudit.source, `OpenZeppelinPort.ConfidentialTokenMintSupply.mint_operation_success),
  (`MintAudit.credit, `OpenZeppelinPort.ConfidentialTokenMintSupply.mint_recipient_credit),
  (`MintAudit.processor, `OpenZeppelinPort.ConfidentialTokenMintProcessorOperation.checked_processor_credits_recipient),
  (`MintAudit.packed, `OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.packed_mint)]

private def check (env : Environment) (anchor proof : Name) : IO Json := do
  let some (.defnInfo model) := env.toKernelEnv.find? anchor |
    throw (IO.userError s!"missing_statement: {anchor}")
  let some (.thmInfo candidate) := env.toKernelEnv.find? proof |
    throw (IO.userError s!"expected_theorem: {proof}")
  unless model.levelParams.isEmpty && candidate.levelParams.isEmpty &&
      model.type == mkSort .zero do
    throw (IO.userError s!"unexpected_statement_type: {anchor}")
  match Kernel.isDefEq env {} candidate.type model.value with
  | .ok true => pure ()
  | _ => throw (IO.userError s!"wrong_statement: {proof}")
  let axioms ← match Audit.axiomsIn env proof with
    | .ok names => pure names
    | .error error => throw (IO.userError error)
  return Json.mkObj [
    ("anchor", toJson anchor.toString), ("proof", toJson proof.toString),
    ("axioms", toJson (axioms.map Name.toString)),
    ("proposition", toJson (toString candidate.type)),
    ("modelProposition", toJson (toString model.value))]

def main (args : List String) : IO UInt32 := do
  try
    let [model, candidate] := args | throw (IO.userError "expected MODEL PROOFS")
    let env ← GenericStateExportAudit.replayExports model candidate
      (roles.map Prod.fst) (roles.map Prod.snd)
    let results ← roles.mapM fun (anchor, proof) => check env anchor proof
    IO.println (toJson results).compress
    return 0
  catch error =>
    IO.eprintln (toString error)
    return 1
