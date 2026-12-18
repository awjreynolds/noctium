import tests.modules.QuotedLedger
import tests.modules.ReaderPolicy

-- QuotedLedger imports no companion or policies. Compare its entire generated
-- term in the kernel before checking registrations against this declaration.
namespace ModuleLedgerQuote
open ModuleLedgerFixture Noctium.Verification

theorem exact_model : quoted = concrete := by rfl

theorem checked (op : Op) :
    FunctionalObligation (rebind (policy op) quoted exact_model) ∧
    PrivacyObligation (rebind (policy op) quoted exact_model) := by
  refine ⟨?_, privacy_for op⟩
  cases op with
  | inspect => exact readerFunctional
  | again => exact againFunctional
  | bounded => exact boundedFunctional
  | first => exact firstFunctional

run_cmd do
  for decl in [``restored, ``exact_model, ``checked] do
    if let .error message := Audit.axiomsIn (← Lean.getEnv) decl then
      throwError "{message}"

end ModuleLedgerQuote

#noctium_source_proof_coverage ModuleLedgerQuote.quoted
#noctium_source_proof_coverage ModuleLedger
