import proofs.PrivateClaimVerification

/-! Check the elaborated PrivateClaim fixture against its reviewed declaration
and decision rule for canonical source inputs and configured state. -/
namespace Noctium.PrivateClaimElaboration

open PrivateClaimProofs

def eraseLocations (contract : Contract) : Contract :=
  { contract with
    span := {}
    state := contract.state.map fun field => { field with span := {} }
    entrypoints := contract.entrypoints.map fun operation =>
      { operation with
        span := {}
        effectSpans := []
        returns := operation.returns.map fun result => { result with span := {} }
        circuit := { operation.circuit with
          span := {}
          inputs := operation.circuit.inputs.map fun argument => { argument with span := {} }
          outputs := operation.circuit.outputs.map fun result => { result with span := {} } } } }

def reviewed : Contract :=
  let circuit : Circuit := {
    name := "claimRelation"
    inputs := [⟨"root", .native, .«public», {}⟩,
      ⟨"campaign", .native, .«public», {}⟩,
      ⟨"suppliedNullifier", .native, .«public», {}⟩,
      ⟨"secret", .native, .«private», {}⟩,
      ⟨"sibling0", .native, .«private», {}⟩,
      ⟨"sibling1", .native, .«private», {}⟩,
      ⟨"direction0", .bool, .«private», {}⟩,
      ⟨"direction1", .bool, .«private», {}⟩]
    constraints := [.eq rootExpression (.ref "root"),
      .eq nullifierExpression (.ref "suppliedNullifier")]
    outputs := [⟨"nullifier", .native, .ref "suppliedNullifier", {}⟩] }
  { name := "PrivateClaim"
    «constructor» := some {
      parameters := [⟨"root", .scalar .native⟩, ⟨"campaign", .scalar .native⟩]
      initializers := [
        ⟨"acceptedRoot", .scalar .native, .scalar (.ref (ty := .native) "root")⟩,
        ⟨"campaignId", .scalar .native, .scalar (.ref (ty := .native) "campaign")⟩] }
    state := [{ name := "acceptedRoot", kind := .cell .native },
      { name := "campaignId", kind := .cell .native },
      { name := "spent", kind := .map .native .bool }]
    entrypoints := [{
      name := "claim"
      circuit := circuit
      effectGuards := [none, none, none, none, none, none]
      effects := [.readCell "acceptedRoot" "storedRoot" .native,
        .require (.eq (.ref "storedRoot" : Expr .native) (.ref "root")),
        .readCell "campaignId" "storedCampaign" .native,
        .require (.eq (.ref "storedCampaign" : Expr .native) (.ref "campaign")),
        .requireAbsent "spent" .native (.ref "nullifier"),
        .writeMap "spent" .native .bool (.ref "nullifier") (.bool Bool.true)] }] }

theorem exact_declaration : eraseLocations PrivateClaim = reviewed := by
  with_unfolding_all rfl

/-- Interpret the hash expressions and state checks directly. A stored key
blocks the claim regardless of its bit. Refusals do not supply a successor. -/
def meaning (ctx : EvalContext) (input : InputValues) (root campaign : Nat)
    (values : List (Nat × _root_.Bool)) : Option (EvalEnv × LedgerState) :=
  if (rootExpression.eval ctx (inputEnvironment input)).toOption = some input.root ∧
      (nullifierExpression.eval ctx (inputEnvironment input)).toOption = some input.nullifier ∧
      root = input.root ∧ campaign = input.campaign ∧
      ((typedEntries values).lookup (.native input.nullifier)).isNone then
    some ([("nullifier", .native input.nullifier)],
      state root campaign (recordValues input.nullifier values))
  else none

private theorem supplied_equality (ctx : EvalContext) (env : EvalEnv) (left : Expr .native)
    (name : String) (value : Nat) (bound : value < ctx.modulus)
    (supplied : env.lookup name = some (.native value)) (computed : left.eval ctx env = .ok value) :
    (Expr.eq left (.ref name)).eval ctx env = .ok Bool.true := by
  have ref : (Expr.ref name : Expr .native).eval ctx env = .ok value := by
    simp only [Expr.eval, supplied, Value.as]
    change (if !(decide (value < ctx.modulus)) then _ else _) = _
    simp [bound]
    rfl
  simp only [Expr.eval, computed, ref]
  change pure (value == value) = (Except.ok Bool.true : Except String _root_.Bool)
  simp
  rfl

private theorem ok_of_toOption {result : Except String Nat} {value : Nat}
    (success : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

theorem decision (ctx : EvalContext) (input : InputValues) (canonical : CanonicalInputs ctx input)
    (root campaign : Nat) (values : List (Nat × _root_.Bool))
    (rootBound : root < ctx.modulus) (campaignBound : campaign < ctx.modulus) :
    (claimEntry.run ctx (inputEnvironment input) (state root campaign values)).toOption =
      meaning ctx input root campaign values := by
  unfold meaning
  split
  · next enabled =>
      obtain ⟨rootHash, nullifierHash, rootMatches, campaignMatches, unspent⟩ := enabled
      subst root campaign
      have circuit := source_circuit_accepts_constraints ctx input canonical (by
        rw [source_constraints]
        have rootCheck := supplied_equality ctx _ rootExpression "root" input.root canonical.root
          (by rfl) (ok_of_toOption rootHash)
        have nullifierCheck := supplied_equality ctx _ nullifierExpression "suppliedNullifier"
          input.nullifier canonical.nullifier (by rfl) (ok_of_toOption nullifierHash)
        simp only [runConstraints, rootCheck, nullifierCheck])
      rw [accepted_claim_transition ctx _ _ _ _ values circuit (by rfl) (by rfl)
        canonical.root canonical.campaign canonical.nullifier (Option.isNone_iff_eq_none.mp unspent),
        recorded_is_canonical_state]
      rfl
  · next refused =>
      cases result : claimEntry.run ctx (inputEnvironment input) (state root campaign values) with
      | error => rfl
      | ok pair =>
        obtain ⟨outputs, after⟩ := pair
        have ⟨rootHash, nullifierHash⟩ :=
          successful_contract_root_and_nullifier ctx input canonical _ _ outputs result
        have ⟨rootMatches, campaignMatches, unspent⟩ := PrivateClaimVerification.accepted_authorized
          ctx input canonical root campaign values rootBound campaignBound outputs after result
        exact False.elim (refused ⟨congrArg Except.toOption rootHash,
          congrArg Except.toOption nullifierHash, rootMatches, campaignMatches,
          Option.isNone_iff_eq_none.mpr unspent⟩)

private def edited (change : Entrypoint → Entrypoint) : Contract :=
  { PrivateClaim with entrypoints := PrivateClaim.entrypoints.map change }

theorem rejects_bypassed_absence : eraseLocations (edited fun operation =>
    { operation with effects := operation.effects.set 4 (.require (.bool Bool.true)) }) ≠ reviewed := by
  intro same
  have check := congrArg (fun (contract : Contract) =>
    match (contract.entrypoints.head?).bind (fun operation => operation.effects[4]?) with
    | some (.requireAbsent ..) => Bool.true
    | _ => Bool.false) same
  change Bool.false = Bool.true at check
  contradiction

theorem rejects_public_direction : eraseLocations (edited fun operation =>
    let inputs := operation.circuit.inputs.map fun argument =>
      if argument.name = "direction0" then { argument with visibility := .«public» } else argument
    { operation with circuit := { operation.circuit with inputs } }) ≠ reviewed := by
  intro same
  have check := congrArg (fun (contract : Contract) =>
    contract.entrypoints.flatMap (fun operation => operation.circuit.inputs.map (·.visibility))) same
  change [Visibility.«public», .«public», .«public», .«private», .«private», .«private»,
    .«public», .«private»] =
    [Visibility.«public», .«public», .«public», .«private», .«private», .«private»,
      .«private», .«private»] at check
  contradiction

end Noctium.PrivateClaimElaboration
