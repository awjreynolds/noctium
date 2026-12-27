import Noctium.Migration
import Noctium.Backend.Zkir

/-! Lowering of a migration. Reads look a slot up in the prior version, writes in the next one. -/

namespace Noctium.Migration
open Backend

/-- The operations of the step, before they are placed in the contract's root. -/
def lowerPlan (migration : Migration) : Except Diagnostic Impact.Plan := do
  migration.validate {Capabilities.crypto with stateCells := true}
  let entry := migration.entrypoint
  Impact.finishPlan entry do
    if migration.prior.any (·.name.startsWith "_noctium_") then
      throw "source names beginning '_noctium_' are reserved by the native transcript producer"
    let read ← Impact.appendEffectsGuarded migration.priorState migration.reads [] {}
    Impact.appendEffectsGuarded migration.nextState migration.writes [] read

/-- The plan of the step with its checked ledger relation. -/
def lower (migration : Migration) (rewrites : Zkir.Rewrites := .disabled) :
    Except Diagnostic (Impact.Plan × Lean.Json) := do
  let entry := migration.entrypoint
  let plan ← migration.lowerPlan
  let nested ← Impact.nestPlan migration.nextState entry plan
  let (_, result) := (Zkir.lowerEntrypointBody entry nested).run {}
  let program := Zkir.ledgerCallProgram entry
    (Zkir.optimizedInstructions rewrites result.instructions)
  let expected ← Native.expectedEntrypointFromPlan nested entry
  let relation ← Zkir.validateProduced entry.span (Zkir.optimizedExpected rewrites expected) program
  pure (plan, relation)

end Noctium.Migration
