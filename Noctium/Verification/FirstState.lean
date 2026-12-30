import Noctium.Semantics
import Noctium.Field

namespace Noctium.Verification

/-- What one deployment is given and what the ledger holds after it. -/
structure Deployment where
  arguments : List Value := []
  allowed : Prop := True
  ledger : LedgerState

/-- Run the constructor on one value for each declared parameter, in order. -/
def deploy (contract : Contract) (ctx : EvalContext) (values : List Value) :
    Except String LedgerState :=
  let ctor := contract.constructor.getD {}
  ctor.run ctx ((ctor.parameters.map (·.name)).zip values) contract.state

/-- The constructor succeeds exactly for the allowed deployments, of which there is one at least.
The ledger is then exactly the given one. It refuses all other values of its parameters. -/
def FirstState {Given : Type} (contract : Contract) (deployment : Given → Deployment) : Prop :=
  (∃ given, (deployment given).allowed) ∧
    ∀ ctx, ctx.modulus = Field.modulus →
      ∀ values, values.length = (contract.constructor.getD {}).parameters.length →
        ∀ ledger, deploy contract ctx values = .ok ledger ↔
          ∃ given, (deployment given).allowed ∧ (deployment given).arguments = values ∧
            ledger = (deployment given).ledger

end Noctium.Verification
