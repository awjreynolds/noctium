import Noctium.Verification.EntrySteps

namespace Noctium.Verification.Entry
open Outcomes (bind_ok)

@[entry_rule] theorem effect_blockTimeCompare {ctx : EvalContext} {env next : EvalEnv}
    {state after : LedgerState} {destination : String} {before : Bool}
    {deadline : Expr (.uint (2 ^ 64 - 1))}
    (ran : runEffectWithEnv ctx (.blockTimeCompare destination before deadline) env state =
      .ok (next, after)) :
    ∃ time limit : Nat, ctx.blockTimeSeconds = some time ∧ time < 2 ^ 64 ∧
      deadline.eval ctx env = .ok limit ∧
      (destination, Value.bool (if before then time < limit else limit < time)) :: env = next ∧
      state = after := by
  simp only [runEffectWithEnv, blockTimeResult] at ran
  obtain ⟨result, compared, ran⟩ := bind_ok.mp ran
  split at compared <;> first | contradiction | skip
  rename_i time found
  split at compared <;> first | contradiction | skip
  rename_i valid
  obtain ⟨limit, read, compared⟩ := bind_ok.mp compared
  split at compared <;> first | contradiction | skip
  cases compared
  cases ran
  exact ⟨time, limit, found, by omega, read, rfl, rfl⟩

end Noctium.Verification.Entry
