import proofs.ConfidentialTokenMintProcessorStatement
import proofs.ConfidentialTokenMintProcessorOperation
import proofs.ConfidentialTokenMintOperation
import Lean

/- The model roots contain the statements alone. The candidate export supplies
the original proof terms separately. Review the model before trusting its pin. -/
open Lean Elab Command in
run_cmd do
  for (name, root) in [
      (`MintAudit.source, ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_operation_success),
      (`MintAudit.credit, ``OpenZeppelinPort.ConfidentialTokenMintSupply.mint_recipient_credit),
      (`MintAudit.processor, ``OpenZeppelinPort.ConfidentialTokenMintProcessorOperation.checked_processor_credits_recipient),
      (`MintAudit.packed, ``OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.packed_mint)] do
    let some (.thmInfo info) := (← getEnv).find? root | throwError "missing theorem"
    unless info.levelParams.isEmpty do throwError "polymorphic role"
    liftCoreM <| addDecl (.defnDecl {
      name, levelParams := [], type := mkSort .zero, value := info.type,
      hints := .abbrev, safety := .safe })
