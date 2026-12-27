import Noctium.Verification

namespace Noctium.Verification.Payout

private theorem acceptedBind {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem runParts {op : Entrypoint} {ctx : EvalContext} {inputs outputs : EvalEnv}
    {before after : LedgerState} (h : op.run ctx inputs before = .ok (outputs, after)) :
    ∃ published finalEnv returned, op.circuit.run ctx inputs = .ok published ∧
      runEffectsWithGuardsAndEnv ctx op.effects op.effectGuards (published ++ inputs)
        before.resetCallEffects = .ok (finalEnv, after) ∧ outputs = published ++ returned := by
  unfold Entrypoint.run at h
  split at h <;> try contradiction
  obtain ⟨published, hp, h⟩ := acceptedBind h
  obtain ⟨⟨env, next⟩, he, h⟩ := acceptedBind h
  obtain ⟨ret, _, h⟩ := acceptedBind h
  cases h
  exact ⟨published, env, ret, hp, he, rfl⟩

private theorem publishedAmount {c : Circuit} {ctx : EvalContext} {inputs outputs : EvalEnv}
    {value : Expr (.uint 65535)} {span : SourceSpan}
    (shape : c.outputs = [⟨"amount", .uint 65535, value, span⟩])
    (h : c.run ctx inputs = .ok outputs) :
    ∃ paid, outputs = [("amount", .uint 65535 paid)] := by
  unfold Circuit.run at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := acceptedBind h
  obtain ⟨_, _, h⟩ := acceptedBind h
  obtain ⟨_, _, h⟩ := acceptedBind h
  rw [shape] at h
  cases hv : value.eval ctx inputs with
  | error => simp [List.mapM_cons, hv, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  | ok paid => exact ⟨paid, by simpa [List.mapM_cons, hv, Bind.bind, Except.bind, Pure.pure, Except.pure, Value.pack] using h.symm⟩

abbrev reserve (s : LedgerState) : Option Nat :=
  (s.cells.lookup "reserve").bind (Value.as (.uint 65535))

def balances (s : LedgerState) (account : Nat) : Option Nat :=
  ((s.maps.lookup "balances").getD []).lookup (.uint 255 account)
    |>.bind (Value.as (.uint 65535))

abbrev Property := Nat → Nat → Nat → Nat →
    (Nat → Option Nat) → (Nat → Option Nat) → Prop

def Post (property : Property) (inputs : EvalEnv) (before : LedgerState)
    (outputs : EvalEnv) (after : LedgerState) : Prop :=
    ∃ account old paid next,
      (inputs.lookup "account").bind (Value.as (.uint 255)) = some account ∧
      reserve before = some old ∧
      (outputs.lookup "amount").bind (Value.as (.uint 65535)) = some paid ∧
      reserve after = some next ∧
      property account old paid next (balances before) (balances after)
def Rule (op : Entrypoint) (property : Property) : Prop :=
  ∀ ctx inputs before outputs after, op.run ctx inputs before = .ok (outputs, after) →
    Post property inputs before outputs after


abbrev amount : Expr (.uint 65535) := .ref "amount"
abbrev left : Expr (.uint 65535) := .ref "left"
abbrev key : Expr (.uint 255) := .ref "account"
abbrev covered : Expr .bool := .eq (.ult left amount) (.bool false)
abbrev positive : Expr .bool := .ult (.uint 0 0) amount
abbrev fresh : Expr .bool := .eq (.ref "claimed") (.bool false)

def effects : List Effect :=
  [.readCell "reserve" "left" (.uint 65535), .require positive, .require covered,
   .readMember "balances" "claimed" (.uint 255) (.uint 65535) key, .require fresh,
   .writeMap "balances" (.uint 255) (.uint 65535) key amount,
   .writeCell "reserve" (.uint 65535) (.usub left amount)]

def guards : List (Option (Expr .bool)) :=
  [none, none, none, none, none, none, some covered]

private theorem readReserve {ctx : EvalContext} {env : EvalEnv} {s : LedgerState}
    {result : EvalEnv × LedgerState}
    (h : runEffectWithEnv ctx (.readCell "reserve" "left" (.uint 65535)) env s = .ok result) :
    ∃ old, reserve s = some old ∧ result = (("left", .uint 65535 old) :: env, s) := by
  simp only [runEffectWithEnv, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hr _ old ho _
  exact ⟨old, by simp [reserve, hr, ho], by cases h; rfl⟩

private theorem required {ctx : EvalContext} {env : EvalEnv} {s : LedgerState}
    {result : EvalEnv × LedgerState} {test : Expr .bool}
    (h : runEffectWithEnv ctx (.require test) env s = .ok result) :
    test.eval ctx env = .ok true ∧ result = (env, s) := by
  cases ht : test.eval ctx env with
  | error => simp [runEffectWithEnv, ht, Bind.bind, Except.bind] at h
  | ok b =>
    cases b <;> simp [runEffectWithEnv, ht, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    exact h.symm

private theorem extract {ctx : EvalContext} {inputs finalEnv : EvalEnv}
    {s after : LedgerState} {paid : Nat}
    (h : runEffectsWithGuardsAndEnv ctx effects guards (("amount", .uint 65535 paid) :: inputs)
      s = .ok (finalEnv, after)) :
    ∃ old account, reserve s = some old ∧
      (inputs.lookup "account").bind (Value.as (.uint 255)) = some account ∧
      0 < paid ∧ paid ≤ old ∧ reserve after = some (old - paid) ∧
      balances s account = none ∧ balances after account = some paid := by
  simp [runEffectsWithGuardsAndEnv, effects, guards, List.zipIdx,
    runGuardedEffectStep_unguarded_readCell, runGuardedEffectStep_unguarded_require,
    runGuardedEffectStep_unguarded_readMember, runGuardedEffectStep_unguarded_writeMap,
    runEffectsWithEnv_singleton] at h
  obtain ⟨_, hr, h⟩ := acceptedBind h
  obtain ⟨old, hreserve, rfl⟩ := readReserve hr
  obtain ⟨_, hp, h⟩ := acceptedBind h
  obtain ⟨pos, rfl⟩ := required hp
  obtain ⟨_, hc, h⟩ := acceptedBind h
  obtain ⟨cov, rfl⟩ := required hc
  obtain ⟨_, hm, h⟩ := acceptedBind h
  obtain ⟨_, hf, h⟩ := acceptedBind h
  obtain ⟨newKey, rfl⟩ := required hf
  obtain ⟨_, hw, h⟩ := acceptedBind h
  dsimp only at pos cov hm newKey hw h
  simp only [runEffectWithEnv] at hm
  obtain ⟨account, hk, hm⟩ := acceptedBind hm
  split at hm <;> try contradiction
  rename_i entries entriesAt
  obtain ⟨_, _, hm⟩ := acceptedBind hm
  cases hm
  dsimp only at hw newKey
  have inputKey : (inputs.lookup "account").bind (Value.as (.uint 255)) = some account := by
    simp [key, Expr.eval, List.lookup, Bind.bind, Except.bind] at hk
    split at hk <;> try contradiction
    split at hk <;> try contradiction
    split at hk <;> try contradiction
    rename_i found _ v typed _
    cases hk
    simp [found, typed]
  have absent : entries.lookup (.uint 255 account) = none := by
    cases he : entries.lookup (.uint 255 account) with
    | none => rfl
    | some v =>
      simp only [Value.pack, he] at newKey
      simp [fresh, Expr.eval, List.lookup, Value.as, Bind.bind, Except.bind] at newKey
      split at newKey <;> try contradiction
      rename_i _ heq
      split at heq <;> try contradiction
      cases heq
      change (Except.ok false : Except String Bool) = .ok true at newKey
      cases newKey
  have active := cov
  let env := ("left", Value.uint 65535 old) :: ("amount", Value.uint 65535 paid) :: inputs
  change covered.eval ctx env = _ at cov
  change positive.eval ctx env = _ at pos
  have refs : left.eval ctx env = .ok old ∧ amount.eval ctx env = .ok paid := by
    cases hl : left.eval ctx env with
    | error => simp only [covered, Expr.eval, hl, Bind.bind, Except.bind] at cov; contradiction
    | ok x =>
      cases ha : amount.eval ctx env with
      | error => simp only [covered, Expr.eval, hl, ha, Bind.bind, Except.bind] at cov; contradiction
      | ok y =>
        simp [left, amount, env, Expr.eval, List.lookup, Value.as,
          Bind.bind, Except.bind] at hl ha
        split at hl <;> try contradiction
        split at ha <;> try contradiction
        cases hl
        cases ha
        exact ⟨rfl, rfl⟩
  have zero : (Expr.uint 0 0).eval ctx env = .ok 0 := by
    cases hz : (Expr.uint 0 0).eval ctx env with
    | error => simp only [positive, Expr.eval, hz, Bind.bind, Except.bind] at pos; contradiction
    | ok n => simp only [Expr.eval] at hz; split at hz <;> first | contradiction | cases hz; rfl
  simp only [positive, covered, Expr.eval, zero, refs.1, refs.2, Bind.bind, Except.bind] at pos cov
  change Except.ok (decide (0 < paid)) = (Except.ok true : Except String Bool) at pos
  change Except.ok ((decide (old < paid)) == false) = (Except.ok true : Except String Bool) at cov
  simp at pos cov
  simp only [runEffectWithEnv] at hw
  obtain ⟨k, hk', hw⟩ := acceptedBind hw
  obtain ⟨v, hv, hw⟩ := acceptedBind hw
  rw [entriesAt] at hw
  obtain ⟨_, _, hw⟩ := acceptedBind hw
  cases hw
  dsimp only at h
  let bound := ("claimed", Value.bool (entries.lookup (.uint 255 account)).isSome) :: env
  have keyEq : key.eval ctx bound = key.eval ctx env := by
    simp [key, bound, Expr.eval, List.lookup]
  have amountEq : amount.eval ctx bound = .ok paid := by
    simpa [amount, bound, Expr.eval, List.lookup] using refs.2
  have leftEq : left.eval ctx bound = .ok old := by
    simpa [left, bound, Expr.eval, List.lookup] using refs.1
  have guardEq : covered.eval ctx bound = .ok true := by
    simpa [covered, Expr.eval, leftEq, amountEq, refs.1, refs.2] using
      (show covered.eval ctx env = .ok true from active)
  erw [runGuardedEffectStep_writeCell_of_true _ _ _ _ _ _ _ guardEq] at h
  have keyOk : key.eval ctx bound = .ok account := keyEq.trans hk
  change key.eval ctx bound = .ok k at hk'
  change amount.eval ctx bound = .ok v at hv
  rw [keyOk] at hk'
  rw [amountEq] at hv
  cases hk'
  cases hv
  simp only [runEffectWithEnv] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨next, hn, h⟩ := acceptedBind h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  change Expr.eval ctx bound (.usub left amount) = .ok next at hn
  simp only [Expr.eval, leftEq, amountEq, Bind.bind, Except.bind] at hn
  rw [ite_eq_right (Nat.not_lt_of_ge cov)] at hn
  change (if 65535 ≤ ScalarPolicy.maxUint && old - paid ≤ 65535 && old - paid < ctx.modulus
    then Except.ok (old - paid) else Except.error "scalar conversion exceeds unsigned bound") =
      .ok next at hn
  split at hn <;> try contradiction
  cases hn
  refine ⟨old, account, hreserve, inputKey, pos, cov, rfl, ?_, ?_⟩
  · simp [balances, entriesAt, absent]
  · have same : (Value.uint 255 account == Value.uint 255 account) = true := by
      change ((255 : Nat) == 255 && account == account) = true
      simp
    simp [balances, updateAssoc, List.lookup, Value.pack, same, Value.as]

def Sufficient (property : Property) : Prop :=
  ∀ account old paid (prior updated : Nat → Option Nat),
    0 < paid → paid ≤ old → prior account = none → updated account = some paid →
    property account old paid (old - paid) prior updated

theorem derive {op : Entrypoint} {property : Property}
    (output : op.circuit.outputs.map (fun o => (o.name, o.ty)) = [("amount", .uint 65535)])
    (steps : op.effects = effects) (activity : op.effectGuards = guards)
    (proof : Sufficient property) : Rule op property := by
  intro ctx inputs before outputs after accepted
  obtain ⟨published, finalEnv, returned, hp, he, rfl⟩ := runParts accepted
  have singleton : ∃ paid, published = [("amount", .uint 65535 paid)] := by
    cases hs : op.circuit.outputs with
    | nil => simp [hs] at output
    | cons o rest =>
      cases o
      simp [hs] at output
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := output
      exact publishedAmount hs hp
  obtain ⟨paid, rfl⟩ := singleton
  rw [steps, activity] at he
  obtain ⟨old, account, hr, hk, pos, cov, hn, prior, updated⟩ := extract he
  exact ⟨account, old, paid, old - paid, hk, hr, rfl, hn,
    proof account old paid _ _ pos cov prior updated⟩

def initial : LedgerState := { cells := [("reserve", .uint 65535 100)], maps := [("balances", [])] }
def sample : EvalEnv := [("account", .uint 255 7), ("base", .uint 255 9), ("bonus", .uint 255 3)]
def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unavailable"
}

def policy (contract : Contract) (index : Fin contract.entrypoints.length)
    (property : Property) : AuditPolicy where
  subject := {
    contract, entrypoint := index
    specification := {
      initial := (· = initial)
      invariant := fun _ => True
      precondition := fun _ _ _ => True
      enabled := fun ctx inputs before => ctx = context ∧ inputs = sample ∧ before = initial
      postcondition := fun _ => Post property
    }
  }
  privacy := { scope := .successfulOnly }
  functionalGuarantee := "Accepted payout postcondition. Progress for the sample claim only."
  privacyGuarantee := "No privacy proof."

theorem certify {contract : Contract} {index : Fin contract.entrypoints.length}
    {property : Property}
    (rule : Rule contract.entrypoints[index] property)
    (witness : (contract.entrypoints[index].run context sample initial).isOk = true) :
    FunctionalObligation (policy contract index property) where
  initialization := by intros; trivial
  preservation := by
    intro ctx inputs before outputs after _ _ accepted
    exact ⟨rule ctx inputs before outputs after accepted, trivial⟩
  progress := by
    intro ctx inputs before _ _ enabled
    obtain ⟨rfl, rfl, rfl⟩ := enabled
    cases h : contract.entrypoints[index].run context sample initial with
    | error => rw [h] at witness; contradiction
    | ok result => exact ⟨result.1, result.2, h⟩
  nonvacuity := ⟨context, sample, initial, rfl, trivial, rfl, rfl, rfl⟩

def published (outputs : EvalEnv) : Nat :=
  ((outputs.lookup "amount").bind (Value.as (.uint 65535))).getD 0

inductive History (op : Entrypoint) : LedgerState → Nat → Prop
  | start : History op initial 0
  | refused {before total ctx inputs message} : History op before total →
      op.run ctx inputs before = .error message → History op before total
  | accepted {before total ctx inputs outputs after} : History op before total →
      op.run ctx inputs before = .ok (outputs, after) →
      History op after (total + published outputs)

def Conserves (property : Property) : Prop :=
  ∀ account old paid next prior updated,
    property account old paid next prior updated → next + paid = old

theorem totalPaid {contract : Contract} {index : Fin contract.entrypoints.length}
    {property : Property} (proof : FunctionalObligation (policy contract index property))
    (conserves : Conserves property) {state : LedgerState} {total : Nat}
    (calls : History contract.entrypoints[index] state total) :
    ∃ remaining, reserve state = some remaining ∧ total + remaining = 100 := by
  induction calls with
  | start => exact ⟨100, rfl, rfl⟩
  | refused _ _ ih => exact ih
  | accepted _ run ih =>
    obtain ⟨remaining, stored, sum⟩ := ih
    obtain ⟨⟨account, old, paid, next, _, before, published, after, post⟩, _⟩ :=
      proof.preservation _ _ _ _ _ trivial trivial run
    rw [stored] at before
    unfold Noctium.Verification.Payout.published
    rw [published, Option.getD_some]
    have := conserves account old paid next _ _ post
    cases before
    exact ⟨next, after, by omega⟩

def StartsAtHundred (contract : Contract) : Prop :=
  contract.constructor = some {
    initializers := [⟨"reserve", .scalar (.uint 65535), .scalar (.uint 65535 100)⟩]
  } ∧ contract.state.map (fun cell => (cell.name, cell.kind)) =
    [("reserve", .cell (.uint 65535)), ("balances", .map (.uint 255) (.uint 65535))]


open Lean Elab Command

elab "payout_rule " source:ident operation:ident " := " predicate:term : command => do
  let name ← liftCoreM <| resolveGlobalConstNoOverload source
  let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
  let [(op, index)] := contract.entrypoints.zipIdx.filter (·.1.name == operation.getId.toString)
    | throwErrorAt operation "expected one operation with this name in {name}"
  for (other, position) in contract.entrypoints.zipIdx do
    unless position == index do
      for state in other.effects.filterMap Effect.writeTarget do
        if ["reserve", "balances"].contains state then
          throwErrorAt operation "entry '{other.name}' also writes '{state}', and payout_rule counts only the payouts of '{op.name}'. Remove that write, or prove your own theorem over every entry that writes reserve or balances"
  let target := source.getId ++ operation.getId
  let field := fun part => mkIdentFrom operation (target ++ Name.mkSimple part)
  let idx ← `((⟨$(quote index), by decide⟩ : Fin ($source).entrypoints.length))
  let policyId := field "policy"
  let propId := field "property"
  let obligation := field "obligation"
  let entryId := field "operation"
  unless op.effects.length == effects.length do
    throwErrorAt operation "{target}: expected a reserve read, two amount checks, a membership read, a duplicate check and both writes"
  elabCommand (← `(abbrev $entryId:ident := ($source).entrypoints[$idx]))
  elabCommand (← `(theorem $(field "selected"):ident :
      ($entryId).name = $(quote operation.getId.toString) := by rfl))
  elabCommand (← `(theorem $(field "initialState"):ident : StartsAtHundred $source := by
    first | exact ⟨rfl, rfl⟩ | fail "expected reserve initialized to 100 and an empty balances map"))
  elabCommand (← `(abbrev $propId:ident : Property := $predicate))
  elabCommand (← `(def $policyId:ident := policy $source $idx $propId))
  elabCommand (← `(abbrev $obligation:ident := FunctionalObligation $policyId))
  elabCommand (← `(theorem $(field "prove"):ident (sufficient : Sufficient $propId) :
      $obligation := by
    apply certify (contract := $source) (index := $idx) (property := $propId)
    · refine derive ?_ ?_ ?_ sufficient
      · first | rfl | fail "expected one UInt 16 output named amount"
      · first | rfl | fail "expected positive and covered amount, fresh balances[account], credit amount and subtract amount from reserve"
      · first | rfl | fail "expected only the reserve write guarded by amount <= left"
    · first | decide +kernel | fail "source must accept account 7, base 9, bonus 3 from reserve 100"))
  elabCommand (← `(abbrev $(field "history"):ident := History $entryId))
  elabCommand (← `(theorem $(field "total"):ident (proof : $obligation)
      (conserves : Conserves $propId) {state : LedgerState} {total : Nat}
      (calls : History $entryId state total) :
      ∃ remaining, reserve state = some remaining ∧ total + remaining = 100 :=
    totalPaid (contract := $source) (index := $idx) (property := $propId) proof conserves calls))

end Noctium.Verification.Payout
