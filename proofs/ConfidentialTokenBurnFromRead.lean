import proofs.ConfidentialTokenBurnFromEscrow
import proofs.ConfidentialTokenBurnFromKey
import proofs.ConfidentialTokenBurnPrefix

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenBurn (readOnly reads_preserve)

private def pointNames := [
  "oldEscrow_spenderCtC1X", "oldEscrow_spenderCtC1Y",
  "oldEscrow_spenderCtC2X", "oldEscrow_spenderCtC2Y",
  "oldEscrow_ownerCtC1X", "oldEscrow_ownerCtC1Y",
  "oldEscrow_ownerCtC2X", "oldEscrow_ownerCtC2Y"]

private def escrowNames := pointNames ++ [
  "oldEscrow_ownerMemoEphemeralX", "oldEscrow_ownerMemoEphemeralY",
  "oldEscrow_ownerMemoAmount"]

private def escrowRead : Effect :=
  .readCompositePath "escrow" "oldEscrow" (escrowPath 978 17 40)
    (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
    (escrowNames.map fun name => (name, Ty.native))

private def checkCoordinate (field point : String) (index : Nat) : Effect :=
  .require (.eq (.ref field) (.jubjubCoordinate (.ref point) index))

private def escrowChecks : List Effect := [
  escrowRead,
  checkCoordinate "oldEscrow_spenderCtC1X" "spenderC1" 0,
  checkCoordinate "oldEscrow_spenderCtC1Y" "spenderC1" 1,
  checkCoordinate "oldEscrow_spenderCtC2X" "spenderC2" 0,
  checkCoordinate "oldEscrow_spenderCtC2Y" "spenderC2" 1,
  checkCoordinate "oldEscrow_ownerCtC1X" "ownerC1" 0,
  checkCoordinate "oldEscrow_ownerCtC1Y" "ownerC1" 1,
  checkCoordinate "oldEscrow_ownerCtC2X" "ownerC2" 0,
  checkCoordinate "oldEscrow_ownerCtC2Y" "ownerC2" 1]

private def prior := burnFromEntry.effects.take 16

private theorem checks_shape : burnFromEntry.effects.take 25 = prior ++ escrowChecks := by
  unfold prior escrowChecks escrowRead checkCoordinate escrowNames pointNames escrowPath burnFromEntry
  with_unfolding_all rfl

private theorem split_checks {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {after : EvalEnv × LedgerState}
    (run : runEffectsWithEnv ctx (prior ++ escrowChecks) env state = .ok after) :
    ∃ middle ledger,
      runEffectsWithEnv ctx prior env state = .ok (middle, ledger) ∧
      runEffectsWithEnv ctx escrowChecks middle ledger = .ok after := by
  unfold runEffectsWithEnv at run
  rw [List.foldlM_append] at run
  obtain ⟨⟨middle, ledger⟩, before, checks⟩ := bind_ok run
  exact ⟨middle, ledger, before, checks⟩

private theorem read_escrow {ctx : EvalContext} {env e : EvalEnv} {state s : LedgerState}
    {owner spender : List Nat}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (success : runEffectWithEnv ctx escrowRead env state = .ok (e, s)) :
    ∃ owners spenders, ∃ coords : List Nat,
      state.trees.lookup "escrow" = some (.map owners) ∧
      owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
      spenders.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
        (coords.map Value.native)) ∧
      coords.length = 11 ∧ e = env ++ escrowNames.zip (coords.map Value.native) := by
  simp only [escrowRead, runEffectWithEnv, bind_pure_comp] at success
  obtain ⟨path, hp, success⟩ := bind_ok success
  rw [escrow_path_eval ownerInput spenderInput hp] at success
  split at success <;> try contradiction
  rename_i root rootLookup
  cases root <;> try contradiction
  rename_i owners
  have twoKeys : (mint_semantics_helper% treeLookup) (.map owners)
      [.bytes 32 owner, .bytes 32 spender] =
      (owners.lookup (.bytes 32 owner)).bind (fun child =>
        (mint_semantics_helper% treeLookup) child [.bytes 32 spender]) := rfl
  rw [twoKeys] at success
  cases ownerLookup : owners.lookup (.bytes 32 owner) with
  | none => rw [ownerLookup] at success; contradiction
  | some child =>
    rw [ownerLookup] at success
    cases child <;> try contradiction
    rename_i spenders
    have lastKey : (mint_semantics_helper% treeLookup) (.map spenders) [.bytes 32 spender] =
        spenders.lookup (.bytes 32 spender) := by
      change (spenders.lookup (.bytes 32 spender)).bind some = _
      simp
    simp only [Option.bind_some, lastKey] at success
    split at success <;> try contradiction
    rename_i found fields selected
    split at success <;> try contradiction
    rename_i matchesType
    have h := eq_of_beq matchesType
    subst found
    obtain ⟨added, bindings, doneRun⟩ := bind_ok success
    cases doneRun
    obtain ⟨coords, count, rfl, rfl⟩ := native_fields (names := escrowNames) bindings
    exact ⟨owners, spenders, coords, rootLookup, ownerLookup, selected, count, rfl⟩

private theorem coordinate_eq {ctx : EvalContext} {env : EvalEnv}
    {field point : String} {x a b i : Nat}
    (guard : (Expr.eq (.ref field) (.jubjubCoordinate (.ref point) i)).eval ctx env =
      .ok _root_.Bool.true)
    (lhs : env.lookup field = some (.native x))
    (rhs : env.lookup point = some (.jubjubPoint a b)) :
    x = if i = 0 then a else b := by
  simp only [Expr.eval, lhs, rhs, Value.as, sameValue_native_eq] at guard
  repeat' first | contradiction | simp only [pure_bind] at guard | split at guard
  all_goals simpa using eq_of_beq (Except.ok.inj guard)

theorem matched_point {ctx : EvalContext} {env added : EvalEnv}
    {xName yName point : String} {x y : Nat} {p : Nat × Nat}
    (xGuard : (Expr.eq (.ref xName) (.jubjubCoordinate (.ref point) 0)).eval ctx (env ++ added) =
      .ok _root_.Bool.true)
    (yGuard : (Expr.eq (.ref yName) (.jubjubCoordinate (.ref point) 1)).eval ctx (env ++ added) =
      .ok _root_.Bool.true)
    (pointAt : env.lookup point = some (.jubjubPoint p.1 p.2))
    (freshX : env.lookup xName = none) (freshY : env.lookup yName = none)
    (xAt : added.lookup xName = some (.native x))
    (yAt : added.lookup yName = some (.native y)) :
    x = p.1 ∧ y = p.2 := by
  have found : (env ++ added).lookup point = some (.jubjubPoint p.1 p.2) := by
    simp [List.lookup_append, pointAt]
  exact ⟨coordinate_eq xGuard (by simp [List.lookup_append, freshX, xAt]) found,
    coordinate_eq yGuard (by simp [List.lookup_append, freshY, yAt]) found⟩

/-- The same escrow read authenticates both ciphertexts. Each projection
needs only its two corresponding input points. -/
private def CheckedInputs (state : LedgerState) (owner spender : List Nat) (env : EvalEnv) : Prop :=
  (∀ one two : Nat × Nat,
    env.lookup "spenderC1" = some (.jubjubPoint one.1 one.2) →
    env.lookup "spenderC2" = some (.jubjubPoint two.1 two.2) →
    SpenderEscrow state owner spender one two) ∧
  (∀ one two : Nat × Nat,
    env.lookup "ownerC1" = some (.jubjubPoint one.1 one.2) →
    env.lookup "ownerC2" = some (.jubjubPoint two.1 two.2) →
    OwnerEscrow state owner spender one two)

/-- All fields read from the source ledger, including the three memo leaves. -/
def StoredRecord (state : LedgerState) (owner spender coords : List Nat) : Prop :=
  ∃ owners spenders,
    state.trees.lookup "escrow" = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (coords.map Value.native)) ∧ coords.length = 11

private theorem escrow_checks_match {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {owner spender : List Nat} {after : EvalEnv × LedgerState}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (fresh : ∀ name ∈ pointNames, env.lookup name = none)
    (checks : runEffectsWithEnv ctx escrowChecks env state = .ok after) :
    (∃ coords, StoredRecord state owner spender coords) ∧ CheckedInputs state owner spender env := by
  unfold escrowChecks checkCoordinate at checks
  obtain ⟨_, _, record, checks⟩ := next_input (by rfl) checks
  obtain ⟨owners, spenders, coords, root, account, selected, count, rfl⟩ :=
    read_escrow ownerInput spenderInput record
  refine ⟨⟨coords, owners, spenders, root, account, selected, count⟩, ?_⟩
  rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at count
  rcases rest with _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, memo⟩⟩⟩⟩ <;> simp at count
  obtain ⟨ha, checks⟩ := require_input checks
  obtain ⟨hb, checks⟩ := require_input checks
  obtain ⟨hc, checks⟩ := require_input checks
  obtain ⟨hd, checks⟩ := require_input checks
  obtain ⟨he, checks⟩ := require_input checks
  obtain ⟨hf, checks⟩ := require_input checks
  obtain ⟨hg, checks⟩ := require_input checks
  obtain ⟨hh, _⟩ := require_input checks
  constructor
  · intro one two oneAt twoAt
    obtain ⟨ma, mb⟩ := matched_point (p := one) (x := a) (y := b) ha hb oneAt
      (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
    obtain ⟨mc, md⟩ := matched_point (p := two) (x := c) (y := d) hc hd twoAt
      (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
    subst a b c d
    exact ⟨owners, spenders, (e :: f :: g :: h :: memo).map Value.native,
      root, account, selected, by simp [count]⟩
  · intro one two oneAt twoAt
    obtain ⟨me, mf⟩ := matched_point (p := one) (x := e) (y := f) he hf oneAt
      (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
    obtain ⟨mg, mh⟩ := matched_point (p := two) (x := g) (y := h) hg hh twoAt
      (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
    subst e f g h
    exact ⟨owners, spenders, [.native a, .native b, .native c, .native d], memo.map Value.native,
      root, account, selected, rfl, by simp [count]⟩

private theorem checked_inputs {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState} {owner spender : List Nat}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    (∃ coords, StoredRecord state owner spender coords) ∧ CheckedInputs state owner spender env := by
  obtain ⟨values, _, after, circuit, _, checks⟩ :=
    read_checks_from_run 25 (by with_unfolding_all rfl) ctx env outputs state next run
  rw [checks_shape] at checks
  obtain ⟨middle, ledger, before, tail⟩ := split_checks checks
  have priorFrame := fun name ok =>
    reads_preserve name (mintEffectContext ctx) rfl rfl prior _ middle _ ledger ok before
  obtain ⟨rfl, _⟩ := priorFrame "fromAddress" (by with_unfolding_all rfl)
  have input (name : String) {v : Value} (atInput : env.lookup name = some v)
      (ok : prior.all (readOnly name) = _root_.Bool.true) : middle.lookup name = some v :=
    (priorFrame name ok).2.trans
      ((input_unshadowed ctx _ _ _ name circuit (by simp [atInput])).trans atInput)
  have unusedNames := read_fresh circuit pointNames (by with_unfolding_all rfl)
  have fresh : ∀ name ∈ pointNames, middle.lookup name = none := by
    intro name listed
    have ok : prior.all (readOnly name) = _root_.Bool.true := by
      simp only [pointNames, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
    exact (priorFrame name ok).2.trans (unusedNames name listed)
  obtain ⟨recordAt, spenderCheck, ownerCheck⟩ := escrow_checks_match
    (input _ ownerInput (by with_unfolding_all rfl))
    (input _ spenderInput (by with_unfolding_all rfl)) fresh tail
  refine ⟨recordAt, ?_⟩
  constructor
  · intro one two oneAt twoAt
    exact spenderCheck one two (input _ oneAt (by with_unfolding_all rfl))
      (input _ twoAt (by with_unfolding_all rfl))
  · intro one two oneAt twoAt
    exact ownerCheck one two (input _ oneAt (by with_unfolding_all rfl))
      (input _ twoAt (by with_unfolding_all rfl))

theorem burnFrom_stored_record {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState} {owner spender : List Nat}
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ coords, StoredRecord state owner spender coords :=
  (checked_inputs ownerInput spenderInput run).1

/-- A successful delegated burn authenticates both supplied spender points
against the entering escrow at the disclosed owner and spender IDs. -/
theorem burnFrom_checked_escrow (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (old1 old2 : Nat × Nat)
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (oneAt : env.lookup "spenderC1" = some (.jubjubPoint old1.1 old1.2))
    (twoAt : env.lookup "spenderC2" = some (.jubjubPoint old2.1 old2.2))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    SpenderEscrow state owner spender old1 old2 :=
  (checked_inputs ownerInput spenderInput run).2.1 old1 old2 oneAt twoAt

/-- A successful delegated burn authenticates both supplied owner points
against the entering escrow at the disclosed owner and spender IDs. -/
theorem burnFrom_checked_owner_escrow (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (old1 old2 : Nat × Nat)
    (ownerInput : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderInput : env.lookup "spenderId" = some (.bytes 32 spender))
    (oneAt : env.lookup "ownerC1" = some (.jubjubPoint old1.1 old1.2))
    (twoAt : env.lookup "ownerC2" = some (.jubjubPoint old2.1 old2.2))
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    OwnerEscrow state owner spender old1 old2 :=
  (checked_inputs ownerInput spenderInput run).2.2 old1 old2 oneAt twoAt

end OpenZeppelinPort.ConfidentialTokenBurnFrom
