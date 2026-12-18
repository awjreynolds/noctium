import proofs.PrivateClaimVerification

/-! Result order and persistence of spent keys across successful source calls.
The context is fixed. The history uses actual entrypoint results, with no
assumption about how a host handles failed ledger calls. -/

namespace Noctium.PrivateClaimHistory
open PrivateClaimProofs PrivateClaimVerification

abbrev Entries := List (Nat × _root_.Bool)

def lookup (values : Entries) (key : Nat) : Option Value :=
  (typedEntries values).lookup (.native key)

/-- Circuit errors precede the state guards. The guards precede membership,
which checks the presence of the key, independent of the stored bit. -/
theorem result (ctx : EvalContext) (input : InputValues) (canonical : CanonicalInputs ctx input)
    (root campaign : Nat) (values : Entries) (hr : root < ctx.modulus) (hc : campaign < ctx.modulus) :
    claimEntry.run ctx (inputEnvironment input) (state root campaign values) =
      match claimEntry.circuit.run ctx (inputEnvironment input) with
      | .error message => .error message
      | .ok _ =>
        if root = input.root ∧ campaign = input.campaign then
          match lookup values input.nullifier with
          | some _ => .error "state map key already present"
          | none => .ok ([("nullifier", .native input.nullifier)],
              state root campaign (recordValues input.nullifier values))
        else .error "state transition guard failed" := by
  cases circuit : claimEntry.circuit.run ctx (inputEnvironment input) with
  | error message =>
    simp only [Entrypoint.run, entry_disclosure_valid, circuit, Bind.bind, Except.bind]
  | ok outputs =>
    have exactOutput := successful_source_output ctx input canonical outputs circuit
    rw [exactOutput] at circuit
    by_cases rootMatches : root = input.root
    · subst root
      by_cases campaignMatches : campaign = input.campaign
      · subst campaign
        simp only [and_self, ↓reduceIte]
        cases found : lookup values input.nullifier with
        | none =>
          have step := accepted_claim_transition ctx (inputEnvironment input) input.root
            input.campaign input.nullifier values circuit rfl rfl canonical.root
            canonical.campaign canonical.nullifier found
          rw [recorded_is_canonical_state] at step
          exact step
        | some value =>
          simp only [Entrypoint.run, entry_disclosure_valid, clear_settlement_state]
          dsimp only [Bind.bind, Except.bind, Except.pure]
          rw [circuit]
          dsimp only [Bind.bind, Except.bind]
          simp only [List.cons_append, List.nil_append]
          rw [claim_entry_run_effects, effects_reject_existing ctx input values canonical value found]
      · simp only [campaignMatches, and_false, ↓reduceIte]
        exact wrong_campaign_claim_rejected ctx (inputEnvironment input) input.root campaign
          input.campaign input.nullifier values circuit rfl rfl canonical.root hc
          canonical.campaign campaignMatches
    · simp only [rootMatches, false_and, ↓reduceIte]
      exact wrong_root_claim_rejected ctx (inputEnvironment input) root input.root campaign
        input.nullifier values circuit rfl hr canonical.root rootMatches

/-- A finite chain of actual successful canonical claims. Inputs and outputs
at each link are independent of the original claim and of its replay. -/
inductive History (ctx : EvalContext) : LedgerState → LedgerState → Prop where
  | empty (s : LedgerState) : History ctx s s
  | step {input : InputValues} {before next final : LedgerState} {outputs : EvalEnv}
      (canonical : CanonicalInputs ctx input)
      (success : claimEntry.run ctx (inputEnvironment input) before = .ok (outputs, next))
      (rest : History ctx next final) : History ctx before final

/-- Any occupied key retains its original value throughout the history. -/
theorem preserves (ctx : EvalContext) (root campaign key : Nat)
    (hr : root < ctx.modulus) (hc : campaign < ctx.modulus)
    {before final : LedgerState} (history : History ctx before final)
    (values : Entries) (start : before = state root campaign values)
    (value : Value) (found : lookup values key = some value) :
    ∃ last, final = state root campaign last ∧ lookup last key = some value := by
  induction history generalizing values with
  | empty => exact ⟨values, start, found⟩
  | @step input before next final outputs canonical success _ ih =>
    rw [start] at success
    obtain ⟨rfl, rfl, unusedKey⟩ := accepted_authorized ctx input canonical root campaign values
      hr hc outputs next success
    have nextEq := (successful_claim_exact_state ctx input values canonical unusedKey outputs next success).2
    apply ih _ nextEq
    have distinct : key ≠ input.nullifier := by
      intro eq
      rw [eq, lookup, unusedKey] at found
      contradiction
    have frame := recorded_preserves_other_nullifier input.root input.campaign
      input.nullifier key values distinct
    rw [recorded_is_canonical_state] at frame
    exact frame.trans found

/-- Even a different private witness cannot reuse a successful claim's key.
A failed circuit or a configuration mismatch retains its earlier diagnostic. -/
theorem replay (ctx : EvalContext) (root campaign : Nat) (values : Entries)
    (hr : root < ctx.modulus) (hc : campaign < ctx.modulus)
    (first retry : InputValues) (initial : CanonicalInputs ctx first)
    (again : CanonicalInputs ctx retry) (same : retry.nullifier = first.nullifier)
    {outputs : EvalEnv} {next final : LedgerState}
    (accepted : claimEntry.run ctx (inputEnvironment first) (state root campaign values) =
      .ok (outputs, next)) (history : History ctx next final) :
    claimEntry.run ctx (inputEnvironment retry) final =
      .error (match claimEntry.circuit.run ctx (inputEnvironment retry) with
        | .error message => message
        | .ok _ => if root = retry.root ∧ campaign = retry.campaign then
            "state map key already present" else "state transition guard failed") := by
  obtain ⟨rfl, rfl, unusedKey⟩ := accepted_authorized ctx first initial root campaign values
    hr hc outputs next accepted
  have nextEq := (successful_claim_exact_state ctx first values initial unusedKey outputs next accepted).2
  have marked := recorded_lookup first.root first.campaign first.nullifier values
  rw [recorded_is_canonical_state] at marked
  obtain ⟨last, finalEq, found⟩ := preserves ctx first.root first.campaign first.nullifier
    hr hc history _ nextEq (.bool Bool.true) marked
  rw [finalEq, result ctx retry again _ _ last hr hc]
  cases claimEntry.circuit.run ctx (inputEnvironment retry) with
  | error => rfl
  | ok =>
    simp only [same, found]
    split <;> rfl

/- A synthetic oracle returns the secret only for the nullifier domain. This
exercises distinct successful keys without a cryptographic assumption. -/
private def exampleContext : EvalContext :=
  {fixtureContext with poseidon2 := fun domain left _ => .ok (if domain == 3 then left else 0)}

private def sample (key : Nat) : InputValues :=
  {fixtureValues with secret := key, nullifier := key}

private def changed : InputValues := {sample 1 with sibling0 := 8, direction1 := Bool.false}

theorem nonempty_history :
    let s1 := state 0 0 [(1, Bool.true)]
    let s2 := state 0 0 [(2, Bool.true), (1, Bool.true)]
    let s3 := state 0 0 [(3, Bool.true), (2, Bool.true), (1, Bool.true)]
    (sample 1).sibling0 ≠ changed.sibling0 ∧
    claimEntry.run exampleContext (inputEnvironment (sample 1)) (state 0 0 []) =
      .ok ([("nullifier", .native 1)], s1) ∧
    claimEntry.run exampleContext (inputEnvironment (sample 2)) s1 =
      .ok ([("nullifier", .native 2)], s2) ∧
    claimEntry.run exampleContext (inputEnvironment (sample 3)) s2 =
      .ok ([("nullifier", .native 3)], s3) ∧
    History exampleContext s1 s3 ∧
    claimEntry.run exampleContext (inputEnvironment changed) s3 =
      .error "state map key already present" := by
  intro s1 s2 s3
  have first : claimEntry.run exampleContext (inputEnvironment (sample 1)) (state 0 0 []) =
      .ok ([("nullifier", .native 1)], s1) := by with_unfolding_all rfl
  have second : claimEntry.run exampleContext (inputEnvironment (sample 2)) s1 =
      .ok ([("nullifier", .native 2)], s2) := by with_unfolding_all rfl
  have third : claimEntry.run exampleContext (inputEnvironment (sample 3)) s2 =
      .ok ([("nullifier", .native 3)], s3) := by with_unfolding_all rfl
  have steps := History.step (by constructor <;> decide) second
    (.step (by constructor <;> decide) third (.empty s3))
  refine ⟨by decide, first, second, third, steps, ?_⟩
  rw [replay exampleContext 0 0 [] (by decide) (by decide) (sample 1) changed
    (by constructor <;> decide) (by constructor <;> decide) rfl first steps]
  with_unfolding_all rfl

end Noctium.PrivateClaimHistory
