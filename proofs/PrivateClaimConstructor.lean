import proofs.PrivateClaimHistory
import proofs.PrivateClaimNativeState

set_option maxRecDepth 10000
namespace Noctium.PrivateClaimConstructor

open Lean PrivateClaimProofs PrivateClaimVerification
open PrivateClaimHistory (History)
open Verification.NativeState (Machine)

def arguments (root campaign : Nat) : EvalEnv :=
  [("root", .native root), ("campaign", .native campaign)]

def fillField (ctx : EvalContext) (env : EvalEnv) (items : List ConstructorInitializer)
    (before : LedgerState) (field : StateDecl) : Except String LedgerState := do
  match field.kind with
  | .cell _ =>
    let some item := items.find? (·.state == field.name) | throw "cell without an initializer"
    let .scalar (ty := ty) expression := item.value | throw "unsupported initializer"
    let value ← expression.eval ctx env
    return {before with cells := before.cells ++ [(field.name, Value.pack ty value)]}
  | .map .. => return {before with maps := before.maps ++ [(field.name, [])]}
  | _ => throw "unsupported ledger field"

def run (ctx : EvalContext) (env : EvalEnv) : Except String LedgerState := do
  let some ⟨parameters, initializers, [], [], [], [], [], none⟩ := PrivateClaim.constructor
    | throw "unsupported constructor"
  unless env.map Prod.fst == parameters.map (·.name) do throw "wrong constructor arguments"
  PrivateClaim.state.foldlM (fillField ctx env initializers) {}

private def native (ctx : EvalContext) (env : EvalEnv) (name : String) : Except String Nat :=
  (Expr.ref name : Expr .native).eval ctx env

private theorem native_iff {ctx : EvalContext} {env : EvalEnv} {name : String} {value : Nat} :
    native ctx env name = .ok value ↔
      env.lookup name = some (.native value) ∧ value < ctx.modulus := by
  unfold native
  cases found : env.lookup name with
  | none => simp [Expr.eval, found]
  | some raw =>
    cases raw with
    | native held =>
      simp only [Expr.eval, found, Value.as]
      change (if !(decide (held < ctx.modulus)) then Except.error _ else Except.ok held) = _ ↔ _
      by_cases bound : held < ctx.modulus
      · simp [bound]
        rintro rfl
        exact bound
      · simp [bound]
        rintro rfl
        omega
    | _ => simp [Expr.eval, found, Value.as]

private theorem bind_ok {α β : Type} {first : Except String α} {next : α → Except String β}
    {value : β} : (first >>= next) = .ok value ↔
      ∃ found, first = .ok found ∧ next found = .ok value := by
  cases first <;> simp [Bind.bind, Except.bind]

private def names (env : EvalEnv) : Except String Unit :=
  if env.map Prod.fst == ["root", "campaign"] then pure () else .error "wrong constructor arguments"

private theorem declared : PrivateClaim.constructor = some {
    parameters := [⟨"root", .scalar .native⟩, ⟨"campaign", .scalar .native⟩]
    initializers := [
      ⟨"acceptedRoot", .scalar .native, .scalar (.ref (ty := .native) "root")⟩,
      ⟨"campaignId", .scalar .native, .scalar (.ref (ty := .native) "campaign")⟩]} := by
  with_unfolding_all rfl

private theorem fields : ∃ first second third, PrivateClaim.state = [
    {name := "acceptedRoot", kind := .cell .native, span := first},
    {name := "campaignId", kind := .cell .native, span := second},
    {name := "spent", kind := .map .native .bool, span := third}] :=
  ⟨_, _, _, by with_unfolding_all rfl⟩

private theorem unfolded (ctx : EvalContext) (env : EvalEnv) :
    run ctx env = names env >>= fun _ => native ctx env "root" >>= fun root =>
      native ctx env "campaign" >>= fun campaign => .ok (state root campaign []) := by
  obtain ⟨_, _, _, slots⟩ := fields
  have distinct : ("acceptedRoot" == "campaignId") = Bool.false := by decide
  unfold run names native
  rw [declared, slots]
  simp only [fillField, List.foldlM_cons, List.foldlM_nil, List.find?, distinct, beq_self_eq_true,
    List.map_cons, List.map_nil]
  split
  · cases (Expr.ref "root" : Expr .native).eval ctx env <;>
      cases (Expr.ref "campaign" : Expr .native).eval ctx env <;> rfl
  · rfl

private theorem two_names {env : EvalEnv} (named : env.map Prod.fst = ["root", "campaign"]) :
    ∃ left right, env = [("root", left), ("campaign", right)] := by
  match env, named with
  | [], named => simp at named
  | [_], named => simp at named
  | _ :: _ :: _ :: _, named => simp at named
  | [(first, left), (second, right)], named =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at named
    obtain ⟨rfl, rfl⟩ := named
    exact ⟨left, right, rfl⟩

theorem run_iff (ctx : EvalContext) (env : EvalEnv) (after : LedgerState) :
    run ctx env = .ok after ↔ ∃ root campaign, root < ctx.modulus ∧ campaign < ctx.modulus ∧
      env = arguments root campaign ∧ after = state root campaign [] := by
  rw [unfolded]
  constructor
  · intro success
    obtain ⟨_, named, success⟩ := bind_ok.mp success
    obtain ⟨root, left, success⟩ := bind_ok.mp success
    obtain ⟨campaign, right, success⟩ := bind_ok.mp success
    obtain ⟨left, rootBound⟩ := native_iff.mp left
    obtain ⟨right, campaignBound⟩ := native_iff.mp right
    refine ⟨root, campaign, rootBound, campaignBound, ?_, (Except.ok.inj success).symm⟩
    unfold names at named
    split at named
    · rename_i same
      obtain ⟨first, second, rfl⟩ := two_names (beq_iff_eq.mp same)
      simp [List.lookup] at left right
      simp [arguments, left, right]
    · contradiction
  · rintro ⟨root, campaign, rootBound, campaignBound, rfl, rfl⟩
    exact bind_ok.mpr ⟨(), rfl, bind_ok.mpr ⟨root, native_iff.mpr ⟨rfl, rootBound⟩,
      bind_ok.mpr ⟨campaign, native_iff.mpr ⟨rfl, campaignBound⟩, rfl⟩⟩⟩

theorem constructed (ctx : EvalContext) (root campaign : Nat)
    (rootBound : root < ctx.modulus) (campaignBound : campaign < ctx.modulus) :
    run ctx (arguments root campaign) = .ok (state root campaign []) :=
  (run_iff ctx _ _).mpr ⟨root, campaign, rootBound, campaignBound, rfl, rfl⟩

theorem establishes_invariant (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) (after : LedgerState) (success : run ctx env = .ok after) :
    specification.initial after ∧ specification.invariant after := by
  obtain ⟨root, campaign, rootBound, campaignBound, _, rfl⟩ := (run_iff ctx env after).mp success
  rw [modulus] at rootBound campaignBound
  exact ⟨⟨root, campaign, rootBound, campaignBound, rfl⟩,
    root, campaign, [], rfl, initial_state_invariant fixtureContext root campaign
      rootBound campaignBound⟩

private theorem reached (ctx : EvalContext) (root campaign : Nat)
    (rootBound : root < ctx.modulus) (campaignBound : campaign < ctx.modulus)
    {before final : LedgerState} (history : History ctx before final)
    (values : List (Nat × _root_.Bool)) (start : before = state root campaign values) :
    ∃ last, final = state root campaign last := by
  induction history generalizing values with
  | empty => exact ⟨values, start⟩
  | @step input before next final outputs canonical success _ ih =>
    rw [start] at success
    obtain ⟨rfl, rfl, unused⟩ := accepted_authorized ctx input canonical root campaign values
      rootBound campaignBound outputs next success
    exact ih _ (successful_claim_exact_state ctx input values canonical unused outputs next
      success).2

theorem claims_use_the_arguments (ctx : EvalContext) (root campaign : Nat)
    (start before after : LedgerState)
    (deployed : run ctx (arguments root campaign) = .ok start)
    (history : History ctx start before) (input : InputValues)
    (canonical : CanonicalInputs ctx input) (outputs : EvalEnv)
    (success : claimEntry.run ctx (inputEnvironment input) before = .ok (outputs, after)) :
    input.root = root ∧ input.campaign = campaign := by
  obtain ⟨_, _, rootBound, campaignBound, same, rfl⟩ := (run_iff ctx _ _).mp deployed
  simp only [arguments, List.cons.injEq, Prod.mk.injEq, Value.native.injEq, true_and,
    and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨values, rfl⟩ := reached ctx root campaign rootBound campaignBound history [] rfl
  obtain ⟨sameRoot, sameCampaign, _⟩ := accepted_authorized ctx input canonical root campaign
    values rootBound campaignBound outputs after success
  exact ⟨sameRoot.symm, sameCampaign.symm⟩

structure Reading where
  parameters : List String
  root : String
  campaign : String
  deriving DecidableEq

private def text (raw : Json) (name : String) : Except String String :=
  (raw.getObjVal? name).bind Json.getStr?

private def cellSource (raw : Json) (name : String) : Except String String := do
  unless (← text raw "state") == name && (← text raw "type") == "Native" do
    throw "unexpected constructor cell"
  let value ← raw.getObjVal? "value"
  unless (← text value "kind") == "scalarExpression" do throw "unexpected initializer"
  let expression ← value.getObjVal? "expression"
  unless (← text expression "tag") == "reference" do throw "unexpected initializer expression"
  text expression "name"

def decode (plan : Json) : Except String Reading := do
  discard <| Verification.NativeStateJson.decode plan
  let raw ← plan.getObjVal? "constructor"
  unless (← raw.getObj?).size == 2 do throw "unexpected constructor action"
  let parameters ← (← (← raw.getObjVal? "parameters").getArr?).toList.mapM fun parameter => do
    unless (← text parameter "type") == "Native" do throw "unexpected parameter type"
    text parameter "name"
  let #[first, second] := ← (← raw.getObjVal? "initializers").getArr?
    | throw "unexpected initializers"
  return ⟨parameters, ← cellSource first "acceptedRoot", ← cellSource second "campaignId"⟩

def Reading.execute (reading : Reading) (env : EvalEnv) : Except String Machine := do
  unless env.map Prod.fst == reading.parameters do throw "wrong constructor arguments"
  let some (.native root) := env.lookup reading.root | throw "missing root"
  let some (.native campaign) := env.lookup reading.campaign | throw "missing campaign"
  if rootBound : root < Field.modulus then
    if campaignBound : campaign < Field.modulus then
      return Verification.NativeState.initial ⟨root, rootBound⟩ ⟨campaign, campaignBound⟩ []
    else throw "noncanonical campaign"
  else throw "noncanonical root"

def expected : Reading := ⟨["root", "campaign"], "root", "campaign"⟩

theorem emitted_agrees (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (plan : Json)
    (emitted : decode plan = .ok expected) (root campaign : Nat) (rootBound : root < Field.modulus)
    (campaignBound : campaign < Field.modulus) :
    run ctx (arguments root campaign) = .ok (state root campaign []) ∧
    (decode plan).bind (·.execute (arguments root campaign)) =
      .ok (Verification.NativeState.initial ⟨root, rootBound⟩ ⟨campaign, campaignBound⟩
        (PrivateClaimNativeState.encodedEntries [])) := by
  refine ⟨constructed ctx root campaign (modulus ▸ rootBound) (modulus ▸ campaignBound), ?_⟩
  rw [emitted]
  simp [Except.bind, Reading.execute, expected, arguments, List.lookup, rootBound, campaignBound,
    Pure.pure, Except.pure]
  rfl

end Noctium.PrivateClaimConstructor
