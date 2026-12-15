import proofs.ConfidentialTokenBurnPrefix
import proofs.ConfidentialTokenOutputFrame

namespace OpenZeppelinPort.ConfidentialTokenBurn

open Noctium ConfidentialTokenMintSupply MintTrace
open Noctium.Verification.SourceEffects

def burnSupplyValue : Expr (.uint uint128Max) :=
  .disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", 748, 26⟩
    (.usub (.ref "oldSupply" : Expr (.uint uint128Max)) (.ref "value" : Expr (.uint uint128Max)))

def burnSupplyWrite : Effect := .writeCell "totalSupply" (.uint uint128Max) burnSupplyValue

theorem burn_operations :
    burnEntry.name = "burn" ∧ burnEntry.pagedBindings = [] ∧ burnEntry.pagedBindingsV2 = [] ∧
    burnEntry.effectGuards.all Option.isNone = _root_.Bool.true ∧
    (burnEntry.effectGuards.isEmpty ||
      burnEntry.effectGuards.length == burnEntry.effects.length) = _root_.Bool.true ∧
    (∃ keys ty fields, burnEntry.effects.drop 12 =
      [mintSupplyRead, .writeCompositePath "balances" keys ty fields, burnSupplyWrite]) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  with_unfolding_all exact ⟨_, _, _, rfl⟩

private theorem balance_frame (ctx : EvalContext) (env env' : EvalEnv) (state next : LedgerState)
    (keys ty fields)
    (run : runEffectWithEnv ctx (.writeCompositePath "balances" keys ty fields) env state =
      .ok (env', next)) : env' = env ∧ next.cells = state.cells := by
  dsimp [runEffectWithEnv] at run
  repeat' first | exact ⟨rfl, rfl⟩ | mint_peel_success run | split at run

theorem burn_subtract (ctx : EvalContext) (env : EvalEnv) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyInput : env.lookup "oldSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max) :
    burnSupplyValue.eval ctx env =
      if supply < value then .error "unsigned subtraction underflow" else .ok (supply - value) := by
  have smallSupply := Nat.lt_of_le_of_lt supplyBound uint128_model_bounds.2.2
  have smallValue := Nat.lt_of_le_of_lt valueBound uint128_model_bounds.2.2
  have fits := Nat.le_trans (Nat.sub_le supply value) supplyBound
  have small := Nat.lt_of_le_of_lt fits uint128_model_bounds.2.2
  have policy := uint128_model_bounds.1
  by_cases tooMuch : supply < value
  all_goals
    simp [burnSupplyValue, Expr.eval, supplyInput, amount, Value.as, canonical_eq, modulus,
      supplyBound, valueBound, policy, smallSupply, smallValue, tooMuch] <;>
      unfold_semantics_scalar_helpers
  all_goals simp_all <;> rfl

private theorem burn_suffix (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runEffectsWithEnv ctx (burnEntry.effects.drop 12) env state = .ok (env', next)) :
    value ≤ supply ∧ next.cells = updateAssoc "totalSupply"
      (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨keys, ty, fields, suffix⟩ := burn_operations.2.2.2.2.2
  have smallSupply := Nat.lt_of_le_of_lt supplyBound uint128_model_bounds.2.2
  let readEnv : EvalEnv := ("oldSupply", .uint uint128Max supply) :: env
  have readOk : runEffectWithEnv ctx mintSupplyRead env state = .ok (readEnv, state) := by
    simp [runEffectWithEnv, mintSupplyRead, legacy, v2, supplyCell, Value.as,
      canonical_eq, modulus, supplyBound, uint128_model_bounds.1, smallSupply, readEnv]
    rfl
  rw [suffix, runEffectsWithEnv_cons_unpaged ctx legacy v2, readOk] at success
  simp only [Bind.bind, Except.bind] at success
  rw [runEffectsWithEnv_cons_unpaged ctx legacy v2] at success
  obtain ⟨⟨writtenEnv, written⟩, balance, success⟩ := bind_ok success
  obtain ⟨rfl, same⟩ := balance_frame ctx readEnv writtenEnv state written keys ty fields balance
  have writtenCell := (congrArg (fun cells => List.lookup "totalSupply" cells) same).trans supplyCell
  have arithmetic := burn_subtract ctx readEnv supply value modulus rfl
    (by simpa [readEnv, List.lookup_cons] using amount) supplyBound valueBound
  simp only at success
  rw [runEffectsWithEnv_cons_unpaged ctx legacy v2] at success
  by_cases tooMuch : supply < value
  · rw [ite_eq_left tooMuch] at arithmetic
    simp [runEffectWithEnv, burnSupplyWrite, legacy, writtenCell, Value.as, arithmetic,
      Bind.bind, Except.bind] at success
  · rw [ite_eq_right tooMuch] at arithmetic
    have writeOk : runEffectWithEnv ctx burnSupplyWrite readEnv written =
        .ok (readEnv, supplyUpdatedState written (supply - value)) := by
      simp [runEffectWithEnv, burnSupplyWrite, legacy, writtenCell, Value.as, arithmetic,
        supplyUpdatedState]
      rfl
    rw [writeOk] at success
    cases success
    exact ⟨Nat.le_of_not_lt tooMuch, by simp [supplyUpdatedState, same]⟩

private theorem effects_success (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (legacy : ctx.pagedBindings = []) (v2 : ctx.pagedBindingsV2 = [])
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : runEffectsWithGuardsAndEnv ctx burnEntry.effects burnEntry.effectGuards
      env state = .ok (env', next)) :
    value ≤ supply ∧ next.cells = updateAssoc "totalSupply"
      (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨_, _, _, noGuards, aligned, _⟩ := burn_operations
  rw [runEffectsWithGuardsAndEnv, aligned, noGuards] at success
  have completed : runEffectsWithEnv ctx burnEntry.effects env state = .ok (env', next) := by
    repeat' first | exact success | mint_peel_success success
  rw [← List.take_append_drop 12 burnEntry.effects] at completed
  unfold runEffectsWithEnv at completed
  rw [List.foldlM_append] at completed
  obtain ⟨⟨preEnv, preState⟩, prefixOk, suffixOk⟩ := bind_ok completed
  obtain ⟨cells, kept⟩ := burn_prefix_preserves ctx env preEnv state preState legacy v2 prefixOk
  have result := burn_suffix ctx preEnv env' preState next supply value legacy v2 modulus
    (by rw [cells]; exact supplyCell) (kept.trans amount) supplyBound valueBound suffixOk
  rw [cells] at result
  exact result

private def initial (state : LedgerState) : LedgerState :=
  {state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := []}

private def installed (ctx : EvalContext) : EvalContext :=
  {ctx with pagedBindings := burnEntry.pagedBindings, pagedBindingsV2 := burnEntry.pagedBindingsV2}

private theorem run_steps (ctx : EvalContext) (env outputs : EvalEnv) (state next : LedgerState)
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values finalEnv, burnEntry.circuit.run ctx env = .ok values ∧
      runEffectsWithGuardsAndEnv (installed ctx) burnEntry.effects burnEntry.effectGuards
        (values ++ env) (initial state) = .ok (finalEnv, next) := by
  unfold Entrypoint.run at success
  cases disclosure : Disclosure.entrypoint burnEntry with
  | error diagnostic => rw [disclosure] at success; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at success
    simp only [Bind.bind, Except.bind] at success
    cases circuit : burnEntry.circuit.run ctx env with
    | error msg => rw [circuit] at success; contradiction
    | ok values =>
      rw [circuit] at success
      dsimp only at success
      cases effects : runEffectsWithGuardsAndEnv (installed ctx) burnEntry.effects
          burnEntry.effectGuards (values ++ env) (initial state) with
      | error msg =>
        unfold installed initial at effects
        rw [effects] at success
        contradiction
      | ok frame =>
        obtain ⟨finalEnv, finalState⟩ := frame
        unfold installed initial at effects
        rw [effects] at success
        dsimp only at success
        cases returned : Entrypoint.evalReturns (installed ctx) burnEntry finalEnv with
        | error msg => unfold installed at returned; rw [returned] at success; contradiction
        | ok result =>
          unfold installed at returned
          rw [returned] at success
          cases success
          exact ⟨values, finalEnv, rfl, effects⟩

/-- A successful direct burn decrements the original public supply by exactly
the private input. The complete list of other cells is framed. This theorem
does not assert that the encrypted account debit has the same plaintext. -/
theorem burn_decreases_supply (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : burnEntry.run ctx env state = .ok (outputs, next)) :
    value ≤ supply ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
    next.cells = updateAssoc "totalSupply" (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨values, finalEnv, circuit, effects⟩ := run_steps ctx env outputs state next success
  have kept := ConfidentialTokenOutputFrame.input_unshadowed ctx burnEntry.circuit env values
    "value" circuit (by simp [amount])
  obtain ⟨enough, cells⟩ := effects_success (installed ctx) (values ++ env) finalEnv
    (initial state) next supply value burn_operations.2.1 burn_operations.2.2.1
    modulus supplyCell (kept.trans amount) supplyBound valueBound effects
  exact ⟨enough, by rw [cells]; simp [updateAssoc], cells⟩

theorem burn_underflow_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (supply value : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (insufficient : supply < value) :
    ¬ ∃ outputs next, burnEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, success⟩
  exact Nat.not_le_of_lt insufficient (burn_decreases_supply ctx env outputs state next
    supply value modulus supplyCell amount supplyBound valueBound success).1

end OpenZeppelinPort.ConfidentialTokenBurn
