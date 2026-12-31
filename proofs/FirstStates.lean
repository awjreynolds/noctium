import examples.EligibilityEscrow
import examples.EligibilityEscrowComposition
import examples.PrivateClaim
import examples.Token.Contract
import examples.Vault.Contract
import examples.openzeppelin.ConfidentialTokenComposition
import Noctium.Verification.EntryAcceptTactic
import Noctium.Verification.FirstState

namespace FirstStates
open Noctium Noctium.Verification Noctium.Verification.Entry
open Noctium.Verification.Outcomes (bind_ok)

def copyOf (state parameter : String) (type : Ty) : ConstructorInitializer :=
  {state, type := .scalar type, value := .scalar (.ref (ty := type) parameter)}

theorem copies_nothing {ctx : EvalContext} {env : EvalEnv} {state after : LedgerState} :
    ([] : List ConstructorInitializer).foldlM (Constructor.initialize ctx env) state = .ok after ↔
      after = state :=
  ⟨fun ran => (Except.ok.inj ran).symm, fun same => same ▸ rfl⟩

theorem copies {ctx : EvalContext} {env : EvalEnv} {place parameter : String} {type : Ty}
    {value : type.Denote} {rest : List ConstructorInitializer} {state after : LedgerState}
    (given : env.lookup parameter = some (Value.pack type value))
    (single : ∀ other, Value.pack type value = Value.pack type other → value = other) :
    (copyOf place parameter type :: rest).foldlM (Constructor.initialize ctx env) state =
        .ok after ↔
      canonical ctx type value = _root_.Bool.true ∧
        rest.foldlM (Constructor.initialize ctx env)
          (setCell state place (Value.pack type value)) = .ok after := by
  constructor
  · intro ran
    obtain ⟨_, first, others⟩ := bind_ok.mp ran
    obtain ⟨held, read_, first⟩ := bind_ok.mp first
    cases first
    have ⟨found, fits⟩ := ref_ok read_
    have same := single held (Option.some.inj (given.symm.trans found))
    exact ⟨same ▸ fits, same ▸ others⟩
  · rintro ⟨fits, others⟩
    exact bind_ok.mpr ⟨_, bind_ok.mpr ⟨value, known_lookup given fits, rfl⟩, others⟩

theorem sets {ctx : EvalContext} {env : EvalEnv} {place : String} {type : Ty} {source : Expr type}
    {value : type.Denote} {rest : List ConstructorInitializer} {state after : LedgerState}
    (evaluated : source.eval ctx env = .ok value) :
    ({state := place, type := .scalar type, value := .scalar source} :: rest).foldlM
        (Constructor.initialize ctx env) state = .ok after ↔
      rest.foldlM (Constructor.initialize ctx env)
        (setCell state place (Value.pack type value)) = .ok after := by
  constructor
  · intro ran
    obtain ⟨_, first, others⟩ := bind_ok.mp ran
    obtain ⟨held, read_, first⟩ := bind_ok.mp first
    cases first
    cases Except.ok.inj (evaluated.symm.trans read_)
    exact others
  · exact fun others => bind_ok.mpr ⟨_, bind_ok.mpr ⟨value, evaluated, rfl⟩, others⟩

theorem runs {ctor : Constructor} {ctx : EvalContext} {env : EvalEnv} {fields : List StateDecl}
    {start after : LedgerState} (alone : ctor.witness = none)
    (defaults : Constructor.defaults fields = .ok start)
    (quiet : ∀ state, ctor.runActions ctx env fields state = .ok state) :
    ctor.run ctx env fields = .ok after ↔
      ctor.initializers.foldlM (Constructor.initialize ctx env) start = .ok after := by
  rw [Constructor.run_iff]
  constructor
  · rintro ⟨_, _, _, same, writes, actions⟩
    cases Except.ok.inj (defaults.symm.trans same)
    cases Except.ok.inj ((quiet _).symm.trans actions)
    exact writes
  · exact fun writes => ⟨alone, _, _, defaults, writes, quiet _⟩

theorem native {ctx : EvalContext} {value : Nat} (field : ctx.modulus = Field.modulus) :
    canonical ctx .native value = _root_.Bool.true ↔ value < Field.modulus := by
  rw [fits_native, field]

theorem uint64 {ctx : EvalContext} {value : Nat} (field : ctx.modulus = Field.modulus) :
    canonical ctx (.uint 18446744073709551615) value = _root_.Bool.true ↔
      value ≤ 18446744073709551615 := by
  rw [fits_uint, field]
  refine ⟨fun fits => fits.2.1, fun small => ⟨by decide, small, Nat.lt_of_le_of_lt small ?_⟩⟩
  decide +kernel

theorem bytes32 {ctx : EvalContext} {value : List Nat} :
    canonical ctx (.bytes 32) value = _root_.Bool.true ↔
      value.length = 32 ∧ ∀ byte ∈ value, byte < 256 := by
  rw [fits_bytes]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => Nat.lt_succ_iff.symm

theorem eligibilityEscrow : FirstState EligibilityEscrow fun ((tag, locked) : Nat × Nat) => {
    allowed := tag < Field.modulus ∧ locked ≤ 18446744073709551615
    ledger := {
      cells := [("locked", .uint 18446744073709551615 locked), ("eligibilityTag", .native tag),
        ("payee", .native 0), ("credited", .uint 18446744073709551615 0)] } } := by
  have ran {ctx : EvalContext} (field : ctx.modulus = Field.modulus) (tag locked : Nat) (after) :
      deploy EligibilityEscrow ctx (tag, locked) = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .native) (value := tag) rfl fun _ same => by cases same; rfl).trans <| and_congr (native field) <|
        (copies (type := .uint 18446744073709551615) (value := locked) rfl fun _ same => by cases same; rfl).trans <|
          and_congr (uint64 field) copies_nothing
  exact .of_success ⟨((0 : Nat), (0 : Nat)), by decide +kernel⟩
    (fun ctx field (tag, locked) allowed =>
      (ran field tag locked _).mpr ⟨allowed.1, allowed.2, rfl⟩)
    (fun ctx field (tag, locked) after done =>
      have ⟨tagFits, lockedFits, _⟩ := (ran field tag locked after).mp done
      ⟨tagFits, lockedFits⟩)

theorem eligibilityRegistry :
    FirstState EligibilityRegistry fun ((beneficiary, tag) : Nat × Nat) => {
      allowed := beneficiary < Field.modulus ∧ tag < Field.modulus
      ledger := {
        cells := [("eligibilityTag", .native tag), ("eligibleBeneficiary", .native beneficiary),
          ("used", .bool _root_.Bool.false)] } } := by
  have ran {ctx : EvalContext} (field : ctx.modulus = Field.modulus) (beneficiary tag : Nat)
      (after) : deploy EligibilityRegistry ctx (beneficiary, tag) = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .native) (value := beneficiary) rfl fun _ same => by cases same; rfl).trans <| and_congr (native field) <|
        (copies (type := .native) (value := tag) rfl fun _ same => by cases same; rfl).trans <|
          and_congr (native field) copies_nothing
  exact .of_success ⟨((0 : Nat), (0 : Nat)), by decide +kernel⟩
    (fun ctx field (beneficiary, tag) allowed =>
      (ran field beneficiary tag _).mpr ⟨allowed.1, allowed.2, rfl⟩)
    (fun ctx field (beneficiary, tag) after done =>
      have ⟨first, second, _⟩ := (ran field beneficiary tag after).mp done
      ⟨first, second⟩)

theorem escrowVault : FirstState EscrowVault fun ((registry, locked) : List Nat × Nat) => {
    allowed := (registry.length = 32 ∧ ∀ byte ∈ registry, byte < 256) ∧
      locked ≤ 18446744073709551615
    ledger := {
      cells := [("locked", .uint 18446744073709551615 locked), ("registry", .bytes 32 registry),
        ("payee", .native 0), ("credited", .uint 18446744073709551615 0)] } } := by
  have ran {ctx : EvalContext} (field : ctx.modulus = Field.modulus) (registry : List Nat)
      (locked : Nat) (after) : deploy EscrowVault ctx (registry, locked) = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .bytes 32) (value := registry) rfl fun _ same => by cases same; rfl).trans <| and_congr bytes32 <|
        (copies (type := .uint 18446744073709551615) (value := locked) rfl fun _ same => by cases same; rfl).trans <|
          and_congr (uint64 field) copies_nothing
  exact .of_success ⟨((List.replicate 32 0 : List Nat), (0 : Nat)), by simp⟩
    (fun ctx field (registry, locked) allowed =>
      (ran field registry locked _).mpr ⟨allowed.1, allowed.2, rfl⟩)
    (fun ctx field (registry, locked) after done =>
      have ⟨first, second, _⟩ := (ran field registry locked after).mp done
      ⟨first, second⟩)

theorem tokenMinter : FirstState OpenZeppelinPort.TokenMinter fun (route : List Nat) => {
    allowed := route.length = 32 ∧ ∀ byte ∈ route, byte < 256
    ledger := {
      cells := [("route", .bytes 32 route)]
      trees := [("issuanceCount", .scalar (.uint 18446744073709551615 0))] } } := by
  have ran {ctx : EvalContext} (route : List Nat) (after) :
      deploy OpenZeppelinPort.TokenMinter ctx route = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .bytes 32) (value := route) rfl fun _ same => by cases same; rfl).trans <| and_congr bytes32 copies_nothing
  exact .of_success ⟨(List.replicate 32 0 : List Nat), by simp⟩
    (fun ctx _ (route : List Nat) allowed => (ran route _).mpr ⟨allowed, rfl⟩)
    (fun ctx _ (route : List Nat) after done => ((ran route after).mp done).1)

theorem privateClaim : FirstState PrivateClaim fun ((root, campaign) : Nat × Nat) => {
    allowed := root < Field.modulus ∧ campaign < Field.modulus
    ledger := {
      cells := [("campaignId", .native campaign), ("acceptedRoot", .native root)]
      maps := [("spent", [])] } } := by
  have ran {ctx : EvalContext} (field : ctx.modulus = Field.modulus) (root campaign : Nat)
      (after) : deploy PrivateClaim ctx (root, campaign) = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .native) (value := root) rfl fun _ same => by cases same; rfl).trans <| and_congr (native field) <|
        (copies (type := .native) (value := campaign) rfl fun _ same => by cases same; rfl).trans <|
          and_congr (native field) copies_nothing
  exact .of_success ⟨((0 : Nat), (0 : Nat)), by decide +kernel⟩
    (fun ctx field (root, campaign) allowed =>
      (ran field root campaign _).mpr ⟨allowed.1, allowed.2, rfl⟩)
    (fun ctx field (root, campaign) after done =>
      have ⟨first, second, _⟩ := (ran field root campaign after).mp done
      ⟨first, second⟩)

theorem one_insert {ctor : Constructor} {parameters : List ConstructorParameter}
    {name : String} {keyType type : Ty} {key : Expr keyType} {value : Expr type}
    {fields : List StateDecl} {ctx : EvalContext} {env : EvalEnv} {start : LedgerState}
    (written : ctor = {parameters, mapInserts := [⟨name, .mk keyType key, type, value⟩]}) :
    ctor.runActions ctx env fields start =
      (runEffectWithEnv ctx (.writeMap name keyType type key value) env start).map Prod.snd := by
  subst written
  have plain : runEffectsWithGuardsAndEnv ctx [.writeMap name keyType type key value] [none] env
      start = runEffectWithEnv ctx (.writeMap name keyType type key value) env start := by
    rw [← runEffectsWithEnv_singleton]
    rfl
  simp only [Constructor.runActions, List.forIn_cons, List.forIn_nil, pure_bind,
    List.nil_append]
  rw [plain]
  cases runEffectWithEnv ctx (.writeMap name keyType type key value) env start <;> rfl

theorem uint32 {ctx : EvalContext} {value : Nat} (field : ctx.modulus = Field.modulus) :
    canonical ctx (.uint 4294967295) value = _root_.Bool.true ↔ value ≤ 4294967295 := by
  rw [fits_uint, field]
  refine ⟨fun fits => fits.2.1, fun small => ⟨by decide, small, Nat.lt_of_le_of_lt small ?_⟩⟩
  decide +kernel

theorem uint16 {ctx : EvalContext} {value : Nat} (field : ctx.modulus = Field.modulus) :
    canonical ctx (.uint 65535) value = _root_.Bool.true ↔ value ≤ 65535 := by
  rw [fits_uint, field]
  refine ⟨fun fits => fits.2.1, fun small => ⟨by decide, small, Nat.lt_of_le_of_lt small ?_⟩⟩
  decide +kernel

theorem token : FirstState Token fun ((owner, supply) : Nat × Nat) => {
    allowed := owner < Field.modulus ∧ supply ≤ 4294967295
    ledger := {maps := [("balances", [(.native owner, .uint 4294967295 supply)])]} } := by
  have writes {ctx env start} := one_insert (ctx := ctx) (env := env) (fields := Token.state)
    (start := start) (ctor := Token.constructor.getD {}) rfl
  refine .of_success ⟨((0 : Nat), (0 : Nat)), by decide +kernel⟩ ?_ ?_
  · rintro ctx field ⟨(owner : Nat), (supply : Nat)⟩ ⟨ownerFits, supplyFits⟩
    refine (Constructor.run_iff _ _ _ _ _).mpr ⟨rfl, _, _, rfl, rfl, ?_⟩
    have first {span} : (Expr.disclose span (.ref (ty := .native) "owner")).eval ctx
        (bindArguments (parametersOf Token) (owner, supply)) = .ok owner :=
      known_disclose (known_lookup rfl (fits_native.mpr (field ▸ ownerFits)))
    have second {span} : (Expr.disclose span (.ref (ty := .uint 4294967295) "supply")).eval ctx
        (bindArguments (parametersOf Token) (owner, supply)) = .ok supply :=
      known_disclose (known_lookup rfl ((uint32 field).mpr supplyFits))
    refine writes.trans ?_
    simp only [runEffectWithEnv, first, second]
    rfl
  · rintro ctx field ⟨(owner : Nat), (supply : Nat)⟩ ledger done
    obtain ⟨_, _, _, _, _, actions⟩ := (Constructor.run_iff _ _ _ _ _).mp done
    have actions := writes.symm.trans actions
    generalize wrote : runEffectWithEnv ctx _ _ _ = result at actions
    cases result with
    | error reason => cases actions
    | ok result =>
      obtain ⟨_, heldOwner, heldSupply, _, first, second, _, _⟩ := effect_writeMap wrote
      rw [Expr.eval] at first second
      have ⟨foundOwner, ownerFits⟩ := ref_ok first
      have ⟨foundSupply, supplyFits⟩ := ref_ok second
      cases Option.some.inj foundOwner
      cases Option.some.inj foundSupply
      exact ⟨field ▸ fits_native.mp ownerFits, (uint32 field).mp supplyFits⟩

theorem vault : FirstState Vault fun (cap : Nat) => {
    allowed := cap ≤ 65535
    ledger := {
      cells := [("total", .uint 4294967295 0), ("limit", .uint 65535 cap)]
      maps := [("balances", [])] } } := by
  have zero {ctx : EvalContext} {env : EvalEnv} (field : ctx.modulus = Field.modulus) :
      (Expr.uint 4294967295 0).eval ctx env = .ok 0 := by
    have fits : canonical ctx (.uint 4294967295) 0 = _root_.Bool.true := (uint32 field).mpr (by decide)
    simp only [Expr.eval, fits]
    rfl
  have ran {ctx : EvalContext} (field : ctx.modulus = Field.modulus) (cap : Nat) (after) :
      deploy Vault ctx cap = .ok after ↔ _ :=
    (runs rfl rfl fun _ => rfl).trans <|
      (copies (type := .uint 65535) (value := cap) rfl fun _ same => by cases same; rfl).trans <|
        and_congr (uint16 field) <| (sets (type := .uint 4294967295) (zero field)).trans copies_nothing
  exact .of_success ⟨(0 : Nat), by decide⟩
    (fun ctx field (cap : Nat) allowed => (ran field cap _).mpr ⟨allowed, rfl⟩)
    (fun ctx field (cap : Nat) after done => ((ran field cap after).mp done).1)

end FirstStates
