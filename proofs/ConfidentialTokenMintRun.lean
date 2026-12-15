import proofs.ConfidentialTokenMintEffects
import proofs.ConfidentialTokenMintCircuit

namespace OpenZeppelinPort.ConfidentialTokenMintSupply
open Noctium

/-- The transaction-local queues cleared by Entrypoint.run before effects. -/
def mintInitial (state : LedgerState) : LedgerState :=
  { state with unshieldedInputs := [], unshieldedOutputs := [], unshieldedSpendClaims := [] }

/-- Entrypoint.run installs both versions of the entry's paged bindings before
evaluating effects. This mint entry has neither version. -/
def mintEffectContext (ctx : EvalContext) : EvalContext :=
  { ctx with pagedBindings := [], pagedBindingsV2 := [] }

theorem mint_entry_no_paged_bindings : mintEntry.pagedBindings = [] := by
  with_unfolding_all rfl

theorem mint_entry_no_paged_bindings_v2 : mintEntry.pagedBindingsV2 = [] := by
  with_unfolding_all rfl

private theorem mint_effect_context_unbound (ctx : EvalContext) :
    totalSupplyTargetUnbound (mintEffectContext ctx) := by
  simp [mintEffectContext, totalSupplyTargetUnbound]

theorem mint_returns_empty : mintEntry.returns = [] := by
  with_unfolding_all rfl

/-- The returned values come from the actual circuit, with no additional
entrypoint returns. The guarded effects consume those same values. -/
theorem mint_run_steps (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (outputs : EvalEnv) (next : LedgerState)
    (success : mintEntry.run ctx env state = .ok (outputs, next)) :
    Disclosure.entrypoint mintEntry = .ok () ∧
    mintEntry.circuit.run ctx env = .ok outputs ∧
    ∃ finalEnv, runMintEffects (mintEffectContext ctx) (outputs ++ env)
      (mintInitial state) = .ok (finalEnv, next) := by
  unfold Entrypoint.run Entrypoint.evalReturns at success
  rw [mint_returns_empty] at success
  cases d : Disclosure.entrypoint mintEntry with
  | error e => rw [d] at success; contradiction
  | ok u =>
    cases u
    rw [d] at success
    simp only [Bind.bind, Except.bind] at success
    cases c : mintEntry.circuit.run ctx env with
    | error e => rw [c] at success; contradiction
    | ok values =>
      rw [c] at success
      rw [mint_entry_no_paged_bindings, mint_entry_no_paged_bindings_v2] at success
      change (runMintEffects (mintEffectContext ctx) (values ++ env) (mintInitial state) >>= fun frame =>
        Except.ok (values ++ [], frame.2)) = _ at success
      cases h : runMintEffects (mintEffectContext ctx) (values ++ env) (mintInitial state) with
      | error e => rw [h] at success; contradiction
      | ok frame =>
        obtain ⟨finalEnv, last⟩ := frame
        rw [h] at success
        change Except.ok (values ++ [], last) = Except.ok (outputs, next) at success
        rw [List.append_nil] at success
        cases success
        exact ⟨rfl, rfl, finalEnv, h⟩

private theorem bind_ok {α β : Type} {first : Except String α}
    {next : α → Except String β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

theorem mint_output_names (ctx : EvalContext) (env outputs : EvalEnv)
    (run : mintEntry.circuit.run ctx env = .ok outputs) :
    outputs.map Prod.fst =
      ["result.nextC1X", "result.nextC1Y", "result.nextC2X", "result.nextC2Y",
       "result.memoX", "result.memoY", "result.memoAmount"] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ :=
    mint_circuit_success ctx env outputs run
  rfl

theorem mint_output_fresh (ctx : EvalContext) (env outputs : EvalEnv)
    (run : mintEntry.circuit.run ctx env = .ok outputs) (name : String)
    (fresh : name ∉ ["result.nextC1X", "result.nextC1Y", "result.nextC2X", "result.nextC2Y",
       "result.memoX", "result.memoY", "result.memoAmount"]) :
    (outputs ++ env).lookup name = env.lookup name := by
  rw [← mint_output_names ctx env outputs run] at fresh
  have noneFound : outputs.lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    exact bne_iff_ne.mpr (fun e => fresh (List.mem_map.mpr ⟨p, hp, e.symm⟩))
  rw [List.lookup_append, noneFound]
  rfl

/-- The successful source call necessarily ran the guarded prefix. Its final
state follows from the original supply, without assuming a post-prefix balance. -/
theorem mint_run_success (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (outputs : EvalEnv) (next : LedgerState) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (valueInput : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (success : mintEntry.run ctx env state = .ok (outputs, next)) :
    supply + value ≤ uint128Max ∧
    next.cells.lookup "totalSupply" = some (.uint uint128Max (supply + value)) ∧
    ∃ prefEnv prefState,
      runMintPrefix (mintEffectContext ctx) (outputs ++ env) (mintInitial state) = .ok (prefEnv, prefState) ∧
      next = supplyUpdatedState prefState (supply + value) := by
  obtain ⟨_, circuit, finalEnv, effects⟩ := mint_run_steps ctx env state outputs next success
  have amount := (mint_output_fresh ctx env outputs circuit "value" (by decide)).trans valueInput
  obtain ⟨fits, written⟩ := mint_guarded_success (mintEffectContext ctx) _
    (mintInitial state) supply value finalEnv next modulus (mint_effect_context_unbound ctx)
    supplyCell amount supplyBound valueBound effects
  refine ⟨fits, written, ?_⟩
  cases pre : runMintPrefix (mintEffectContext ctx) (outputs ++ env) (mintInitial state) with
  | error message => rw [mint_guarded_split, pre] at effects; contradiction
  | ok frame =>
    obtain ⟨prefEnv, prefState⟩ := frame
    rw [mint_guarded_representable (mintEffectContext ctx) _ (mintInitial state)
      supply value prefEnv prefState modulus (mint_effect_context_unbound ctx) supplyCell
      amount supplyBound valueBound pre fits] at effects
    cases effects
    exact ⟨prefEnv, prefState, rfl, rfl⟩

private def inputStep (inputs : List Input) (pair : String × Value) (_ : PUnit) :
    Except String (ForInStep PUnit) := do
  if !(inputs.any (·.name == pair.1)) then throw s!"undeclared input value '{pair.1}'"
  pure (.yield PUnit.unit)

private theorem input_schema (inputs : List Input) (env : EvalEnv) (stop : PUnit)
    (checked : forIn env PUnit.unit (inputStep inputs) = .ok stop) :
    ∀ pair ∈ env, pair.1 ∈ inputs.map Input.name := by
  induction env with
  | nil => simp
  | cons pair rest ih =>
    rw [List.forIn_cons] at checked
    cases h : inputs.any (·.name == pair.1) with
    | «false» =>
      have fail : inputStep inputs pair PUnit.unit =
          .error s!"undeclared input value '{pair.1}'" := by simp [inputStep, h]; rfl
      rw [fail] at checked
      contradiction
    | «true» =>
      have ok : inputStep inputs pair PUnit.unit = .ok (.yield PUnit.unit) := by
        simp [inputStep, h]; rfl
      rw [ok] at checked
      obtain ⟨x, mem, name⟩ := List.any_eq_true.mp h
      intro p belongs
      rcases List.mem_cons.mp belongs with eq | later
      · subst p
        exact List.mem_map.mpr ⟨x, mem, eq_of_beq name⟩
      · exact ih checked p later

/-- The circuit rejects undeclared inputs before the ledger reads append
their bindings. A caller cannot spoof the previous ciphertext or key. -/
theorem mint_input_fresh (ctx : EvalContext) (env outputs : EvalEnv)
    (run : mintEntry.circuit.run ctx env = .ok outputs) (name : String)
    (fresh : name ∉ ["recipient", "value", "recipientPk", "previousC1X",
        "previousC1Y", "previousC2X", "previousC2Y", "epoch", "$helper8"]) :
    env.lookup name = none := by
  have names : mintEntry.circuit.inputs.map Input.name =
      ["recipient", "value", "recipientPk", "previousC1X",
       "previousC1Y", "previousC2X", "previousC2Y", "epoch", "$helper8"] := by
    with_unfolding_all rfl
  rw [← names] at fresh
  unfold Circuit.run at run
  simp only [] at run
  split at run
  · contradiction
  split at run
  · contradiction
  rw [bind_ok] at run
  obtain ⟨stop, validated, _⟩ := run
  apply List.lookup_eq_none_iff.mpr
  intro pair belongs
  exact bne_iff_ne.mpr fun eq => fresh (eq.symm ▸ input_schema mintEntry.circuit.inputs env
    stop validated pair belongs)

end OpenZeppelinPort.ConfidentialTokenMintSupply
