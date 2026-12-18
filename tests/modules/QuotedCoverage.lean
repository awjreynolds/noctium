import tests.modules.QuotedLedger
import tests.modules.ReaderPolicy

open ModuleLedgerFixture Noctium.Verification

example (op : Op) : (policy op).subject.contract = ModuleLedger := rfl

run_cmd do
  for decl in [``Noctium.Authoring.QuoteModule.restored, ``exact_model, ``generated] do
    if let .error message := Audit.axiomsIn (← Lean.getEnv) decl then
      throwError "{message}"

-- The independent model is definitionally equal. The second generated
-- contract has identical entrypoints under a different contract identity.
#noctium_source_proof_coverage ModuleLedgerFixture.concrete
#noctium_source_proof_coverage ModuleLedgerQuote.ScopedLedger
