import Noctium.Verification.GenericStateExportAudit

open Lean Noctium.Verification

def main (args : List String) : IO Unit := do
  let [modelPath, proofPath] := args | throw (IO.userError "expected pinned model and proof exports")
  let anchors := [`Noctium.SDKTerminalPersistence.run, `Noctium.SDKTerminalPersistence.retryRuntime,
                  `Noctium.SDKTerminalPersistence.publish]
  let roots := [`Noctium.SDKTerminalPersistence.terminal_retry,
                `Noctium.SDKTerminalPersistence.late_reply_preserves,
                `Noctium.SDKTerminalPersistence.retry_runtime_retains]
  let env ← GenericStateExportAudit.replayExports modelPath proofPath anchors roots
  let entries ← roots.mapM fun name => do
    let some (.thmInfo info) := env.toKernelEnv.find? name |
      throw (IO.userError s!"expected terminal persistence theorem: {name}")
    let axioms ← IO.ofExcept (Audit.axiomsIn env name)
    unless axioms.all (Audit.approvedAxioms.contains ·) do
      throw (IO.userError s!"unapproved axioms in terminal persistence: {name}")
    let proposition ← PrettyPrinter.ppExprLegacy env {} {}
      (({} : Options).setBool `pp.fullNames true) info.type
    pure (name.toString, Json.mkObj [("proposition", toJson proposition.pretty),
      ("axioms", toJson ((axioms.qsort Name.lt).map Name.toString))])
  IO.println (Json.mkObj entries).compress
