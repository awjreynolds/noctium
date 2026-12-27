import Joint
import Noctium.Compiler
import Noctium.Verification.CallCertificate
import Noctium.Verification.ShippedCertificate

/-! Tie the two certificates of the ticket pair to the deployed files and to one ledger
receipt. `replay-ticket-pair.py` compiles the imported exercise files and runs `main`. The
theorems are checked by the kernel. `main` runs compiled Lean and proves nothing. -/

namespace TicketPairReceipt
open Lean Noctium Terms Verification AtomicPair Backend
open Joint (booth quota)

def loose : Entrypoint := LooseQuota.entrypoints[0]'(by decide)

/-- The other supplier's own certificate. Its guarantee is true and too weak: the call is
covered by the balance, and the balance stays the same. -/
structure CertifiedCheck where
  operation : Entrypoint
  state : Nat → LedgerState
  sound : ∀ ctx call left after, Admitted ctx → Canonical call → left ≤ most →
    calleeStep ctx operation call (state left) = some after →
    call.count ≤ left ∧ after = state left

private theorem width {ctx : EvalContext} (admitted : Admitted ctx) {value : Nat}
    (bound : value ≤ most) : ¬ 4294967295 < value ∧ ¬ ctx.modulus ≤ value := by
  have field : 4294967295 < ctx.modulus := by rw [admitted.modulus]; decide
  have bound : value ≤ 4294967295 := bound
  omega

private theorem circuit_ok {ctx : EvalContext} (admitted : Admitted ctx) {count : Nat}
    (bound : count ≤ most) : loose.circuit.run ctx [("count", .uint most count)] = .ok [] := by
  have validated : loose.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [admitted.modulus]
    with_unfolding_all rfl
  unfold Circuit.run
  rw [validated]
  simp! [loose, LooseQuota, looseInputs, uniqueNames, Value.as, canonical_eq,
    width admitted bound, show ¬ ScalarPolicy.maxUint < 4294967295 by decide, runConstraints,
    show ["count"].eraseDups.length = 1 by decide, Except.pure, Except.bind, Bind.bind, Pure.pure]

private theorem effects_result {ctx : EvalContext} (admitted : Admitted ctx) {count left : Nat}
    (countOk : count ≤ most) (leftOk : left ≤ most) :
    (runEffectsWithGuardsAndEnv ctx loose.effects loose.effectGuards
      [("count", .uint most count)] (quota.state left)).map Prod.snd =
      if left < count then .error "unsigned subtraction underflow" else .ok (quota.state left) := by
  have unguarded : ∀ env ledger,
      runEffectsWithGuardsAndEnv ctx loose.effects loose.effectGuards env ledger =
        runEffectsWithEnv ctx loose.effects env ledger := by intros; rfl
  rw [unguarded]
  have done : ∀ env state, runEffectsWithEnv ctx [] env state = .ok (env, state) := by
    intros; rfl
  have countWidth := width admitted countOk
  have leftWidth := width admitted leftOk
  have restWidth := width admitted (Nat.le_trans (Nat.sub_le left count) leftOk)
  by_cases short : left < count <;>
    simp! [loose, LooseQuota, quota, QuotaProof.certified, QuotaProof.state,
      SourceEffects.runEffectsWithEnv_cons_step ctx, done,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, countWidth, leftWidth,
      restWidth, Nat.not_le.mp restWidth.2, show ¬ ScalarPolicy.maxUint < 4294967295 by decide,
      show 4294967295 ≤ ScalarPolicy.maxUint by decide, updateAssoc,
      Except.pure, Except.bind, Bind.bind, Pure.pure, Except.map, short]
  · rfl
  · rw [ite_eq_left (by omega : left ≤ 4294967295 + count)]
    simp [Except.bind, Except.map]

theorem loose_sound (ctx : EvalContext) (call : Call) (left : Nat) (after : LedgerState)
    (admitted : Admitted ctx) (canonical : Canonical call) (leftOk : left ≤ most)
    (ran : calleeStep ctx loose call (quota.state left) = some after) :
    call.count ≤ left ∧ after = quota.state left := by
  have effects := effects_result admitted canonical.count leftOk
  have disclosed : Disclosure.entrypoint loose = .ok () := by with_unfolding_all rfl
  unfold calleeStep Entrypoint.run at ran
  rw [disclosed, circuit_ok admitted canonical.count] at ran
  change ((do
      let (_, next) ← runEffectsWithGuardsAndEnv ctx loose.effects loose.effectGuards
        [("count", .uint most call.count)] (quota.state left)
      pure ([], next)) : Except String (EvalEnv × LedgerState)).toOption.map Prod.snd =
    some after at ran
  cases frame : runEffectsWithGuardsAndEnv ctx loose.effects loose.effectGuards
      [("count", .uint most call.count)] (quota.state left) with
  | error message => simp [frame, Bind.bind, Except.bind, Except.toOption] at ran
  | ok result =>
    rw [frame] at effects
    by_cases short : left < call.count
    · simp [short, Except.map] at effects
    · simp [short, Except.map] at effects
      simp [frame, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.toOption] at ran
      exact ⟨Nat.not_lt.mp short, ran.symm.trans effects⟩

/-- The other supplier's operation is separately certified, for the weaker guarantee only.
`Joint.loose_uncertified` proves that the guarantee this pair needs has no certificate. -/
def looseCertified : CertifiedCheck := ⟨loose, quota.state, loose_sound⟩

/-- Two calls with different counts and one commitment. -/
def Collision (ctx : EvalContext) (left right : Call) : Prop :=
  left.count ≠ right.count ∧ ∃ commitment,
    ctx.transientHash [left.opening, left.count] = .ok commitment ∧
    ctx.transientHash [right.opening, right.count] = .ok commitment

private theorem same_commitment {ctx : EvalContext} {left right : Call} {claim : Claim}
    (ours : left.claim ctx = some claim) (theirs : right.claim ctx = some claim) :
    ∃ commitment, ctx.transientHash [left.opening, left.count] = .ok commitment ∧
      ctx.transientHash [right.opening, right.count] = .ok commitment := by
  unfold Call.claim at ours theirs
  cases first : ctx.transientHash [left.opening, left.count] <;>
    cases second : ctx.transientHash [right.opening, right.count] <;>
    simp [first, second, Except.toOption] at ours theirs
  exact ⟨_, rfl, congrArg _ (congrArg Claim.commitment (theirs.trans ours.symm))⟩

/-- `Joint.invariant` assumes that no two calls with different counts share a commitment. By
counting, a hash into the field satisfies that only if it ignores the opening. This statement
has no such premise: a committed sale keeps the sum, or its own two calls are a collision. -/
theorem invariant_or_collision (booth : CertifiedCaller) (quota : CertifiedCallee)
    {ctx : EvalContext} (admitted : Admitted ctx)
    {ours theirs : Call} (oursOk : Canonical ours) (theirsOk : Canonical theirs)
    {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold left : Nat} (soldOk : sold ≤ most)
    (leftOk : left ≤ most) {id : IntentId} {accepted : _root_.Bool} {spent : List IntentId}
    {after : Snapshot LedgerState LedgerState}
    (committed : commit (pair ctx booth quota ours theirs) id accepted
      ⟨booth.state address sold, quota.state left, spent⟩ = some after) :
    Collision ctx ours theirs ∨
    ∃ sold' left', after.caller = booth.state address sold' ∧ after.callee = quota.state left' ∧
      sold' + left' = sold + left := by
  obtain ⟨_, _, _, claim, first, second⟩ := (AtomicPair.committed _).mp committed
  obtain ⟨published, _, callerAfter⟩ := booth.sound ctx ours address sold claim _
    admitted oursOk length bytes soldOk first
  dsimp only [pair] at second
  split at second
  case isTrue agreed =>
    obtain ⟨enough, calleeAfter⟩ := quota.sound ctx theirs left _ admitted theirsOk leftOk second
    by_cases same : ours.count = theirs.count
    · exact .inr ⟨_, _, callerAfter, calleeAfter, by omega⟩
    · exact .inl ⟨same, same_commitment (left := {ours with address}) published agreed⟩
  case isFalse => contradiction

/-- The joint theorem covers committed pairs. A quota call without a sale lowers the tickets
left and no other contract, so it changes the sum. -/
theorem callee_alone_lowers_the_sum :
    calleeStep testContext quota.operation ⟨BoothProof.address, 5, 1⟩ (quota.state 30) =
      some (quota.state 29) := by
  with_unfolding_all rfl

/-! ## The emitted circuits

`CallCertificate` covers the booth, which claims a call. `ShippedCertificate` covers the quota.
The statements below join the two relations. Each prover may choose any assignment, and each
transcript may hold any operations of the two models. The relations themselves fix the operations
and keep the inputs in range. These premises are left to the native ledger:

* the ledger and both proofs hash as `ctx` does (`agreement`, `poseidon`);
* a verifier key accepts only assignments that satisfy the decoded relation, as `NativeRelation`
  gives the meaning of each instruction, for the flat vector that the ledger computes;
* the ledger encodes the published operations as `CallMachine` and `NativeState` do, no other
  operation has the same encoding, and it runs them as those two models do;
* an intent with a claim applies only if a call in it matches the claim, and the caller first;
* the callee's proof ties its communication commitment to its own count (`agreed`);
* the ledger applies both successors or neither. -/

section Emitted
open NativeRelation CallMachine
open CallCertificate (run)
open CallEffects (encodeState)
open CallExpression (Agreement)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)
open ScalarNormalization (CanonicalInputs)

variable {ctx : EvalContext} {hash : Hash}

def boothInputs (call : Call) : EvalEnv :=
  [("opening", .native call.opening), ("count", .uint most call.count)]

def quotaInputs (call : Call) : EvalEnv := [("count", .uint most call.count)]

/-- The booth's ledger slots: the quota's address, last byte first, and the tickets sold. -/
def boothSlots (address : List Nat) (sold : Nat) : List (Cell Scalar) :=
  [⟨[bytesAtom 32], [scalar (address.getD 31 0),
      scalar (CallExpression.littleEndian (address.take 31))]⟩, ⟨[bytesAtom 4], [scalar sold]⟩]

def quotaSlots (left : Nat) : List NativeState.Slot := [.cell (NativeState.sized 4 (scalar left))]

private theorem fits {value : Nat} (bound : value ≤ most) : value < Field.modulus :=
  Nat.lt_of_le_of_lt bound (by decide)

theorem booth_encoded {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold : Nat} (soldOk : sold ≤ most) :
    encodeState Booth.state (booth.state address sold) = some (boothSlots address sold) := by
  have sale : CallExpression.words (.uint most) sold = some [scalar sold] :=
    ite_eq_left ⟨by decide, soldOk, fits soldOk⟩
  have target : CallExpression.words (.bytes 32) address = some [scalar (address.getD 31 0),
      scalar (CallExpression.littleEndian (address.take 31))] :=
    ite_eq_left ⟨rfl, length, bytes⟩
  have stored : (Value.bytes 32 address).as (.bytes 32) = some address := by
    simp only [Value.as, length, bytes, beq_self_eq_true, Bool.and_self, ite_true]
  have total : (Value.uint most sold).as (.uint most) = some sold := by simp [Value.as]
  simp only [most, Nat.reducePow, Nat.add_one_sub_one] at sale total
  simp [encodeState, CallEffects.encodeDeclaration, Booth, BoothProof.certified, BoothProof.state,
    List.lookup, stored, total, target, sale, boothSlots, CallEffects.atoms,
    show (Ty.uint 4294967295).storedWidth = some 4 by decide]

/-- A cell above its bound has no slots, so encoded successors stay within their type. -/
private theorem booth_bound {address : List Nat} {sold : Nat} {slots : List (Cell Scalar)}
    (encoded : encodeState Booth.state (booth.state address sold) = some slots) :
    sold ≤ most := by
  apply Decidable.byContradiction
  intro large
  have none : CallExpression.words (.uint most) sold = none :=
    ite_eq_right fun valid => large valid.2.1
  have total : (Value.uint most sold).as (.uint most) = some sold := by simp [Value.as]
  simp only [most, Nat.reducePow, Nat.add_one_sub_one] at none total
  simp [encodeState, CallEffects.encodeDeclaration, Booth, BoothProof.certified,
    BoothProof.state, List.lookup, total, none] at encoded

private theorem quota_encoded {left : Nat} (bound : left ≤ most) :
    GenericStateEncoding.encodeState Quota.state (quota.state left) = some (quotaSlots left) := by
  simp [GenericStateEncoding.encodeState, GenericStateEncoding.encodeDeclaration,
    GenericStateEncoding.encodeValue, Quota, QuotaProof.certified, QuotaProof.state,
    Value.as, quotaSlots, fits bound, show left ≤ 4294967295 from bound,
    show 4294967295 ≤ ScalarPolicy.maxUint by decide, Bind.bind, Pure.pure,
    GenericStateEncoding.storedCell, NativeState.storedAlignment, NativeState.sized,
    show (Ty.uint 4294967295).storedWidth = some 4 by decide]

private theorem quota_bound {left : Nat} {slots : List NativeState.Slot}
    (encoded : GenericStateEncoding.encodeState Quota.state (quota.state left) = some slots) :
    left ≤ most := by
  apply Decidable.byContradiction
  intro large
  simp [GenericStateEncoding.encodeState, GenericStateEncoding.encodeDeclaration,
    GenericStateEncoding.encodeValue, Quota, QuotaProof.certified, QuotaProof.state,
    Value.as, show ¬ left ≤ 4294967295 from large, Bind.bind] at encoded

theorem quota_admitted {left : Nat} (leftOk : left ≤ most) :
    GenericStateEncoding.AdmittedState Quota.state (quota.state left) (quotaSlots left) := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, by decide, ?_⟩
  unfold GenericStateEncoding.encodeInitialState
  rw [ite_eq_left (by rfl), quota_encoded leftOk]

private theorem number_uint {maximum value : Nat}
    (kind : ScalarNormalization.ScalarType (.uint maximum)) :
    ScalarNormalization.number kind value = value := by cases kind; rfl

private theorem number_native {value : Nat} (kind : ScalarNormalization.ScalarType .native) :
    ScalarNormalization.number kind value = value := by cases kind; rfl

private theorem canonical_count {call : Call} (bound : call.count ≤ most) :
    ScalarNormalization.Canonical (.uint most) call.count :=
  ⟨fits bound, by decide, bound⟩

private theorem booth_canonical {call : Call} (canonical : Canonical call) :
    ∃ inputs, CanonicalInputs booth.operation.circuit (boothInputs call) inputs := by
  have shape : booth.operation.circuit.inputs.map (fun input => (input.name, input.ty)) =
      [("opening", .native), ("count", .uint most)] := rfl
  have cases_of : ∀ input ∈ booth.operation.circuit.inputs,
      (input.name = "opening" ∧ input.ty = .native) ∨
        (input.name = "count" ∧ input.ty = .uint most) := by
    intro input inside
    have := List.mem_map_of_mem (f := fun input : Input => (input.name, input.ty)) inside
    rw [shape] at this
    simpa using this
  refine ⟨fun wire => if wire = "%input_opening" then scalar call.opening
    else scalar call.count, rfl, ?_, ?_, ?_⟩
  · simp only [boothInputs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro name raw (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact ⟨_, .head _, rfl⟩
    · exact ⟨_, .tail _ (.head _), rfl⟩
  · rintro ⟨name, ty, _, _⟩ inside
    rcases cases_of _ inside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨call.opening, rfl, canonical.opening, trivial⟩
    · exact ⟨call.count, rfl, canonical_count canonical.count⟩
  · rintro ⟨name, ty, _, _⟩ inside value found typed
    rcases cases_of _ inside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases found
      rw [number_native]
      rfl
    · cases found
      rw [number_uint]
      rfl

private theorem quota_canonical {call : Call} (bound : call.count ≤ most) :
    ∃ inputs, CanonicalInputs quota.operation.circuit (quotaInputs call) inputs := by
  have shape : quota.operation.circuit.inputs.map (fun input => (input.name, input.ty)) =
      [("count", .uint most)] := rfl
  have cases_of : ∀ input ∈ quota.operation.circuit.inputs,
      input.name = "count" ∧ input.ty = .uint most := by
    intro input inside
    have := List.mem_map_of_mem (f := fun input : Input => (input.name, input.ty)) inside
    rw [shape] at this
    simpa using this
  refine ⟨fun _ => scalar call.count, rfl, ?_, ?_, ?_⟩
  · simp only [quotaInputs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro name raw ⟨rfl, _⟩
    exact ⟨_, .head _, rfl⟩
  · rintro ⟨name, ty, _, _⟩ inside
    obtain ⟨rfl, rfl⟩ := cases_of _ inside
    exact ⟨call.count, rfl, canonical_count bound⟩
  · rintro ⟨name, ty, _, _⟩ inside value found typed
    obtain ⟨rfl, rfl⟩ := cases_of _ inside
    cases found
    rw [number_uint]

private theorem runCalls_append {before : List Effect}
    (plain : before.all (!isClaim ·) = Bool.true) (rest : List Effect) (values : EvalEnv)
    (state : LedgerState) :
    CallEffects.runCalls ctx (before ++ rest) values state =
      match runEffectsWithEnv ctx before values state with
      | .ok (values, state) => CallEffects.runCalls ctx rest values state
      | .error message => .error message := by
  induction before generalizing values state with
  | nil => rfl
  | cons effect others ih =>
    simp only [List.all_cons, Bool.and_eq_true] at plain
    have moved : CallEffects.runCalls ctx (effect :: (others ++ rest)) values state =
        match runEffectsWithEnv ctx [effect] values state with
        | .ok (values, state) => CallEffects.runCalls ctx (others ++ rest) values state
        | .error message => .error message := by
      cases effect <;> first | rfl | (simp [isClaim] at plain)
    rw [List.cons_append, moved, SourceEffects.runEffectsWithEnv_cons ctx effect others]
    cases runEffectsWithEnv ctx [effect] values state with
    | error => rfl
    | ok frame => exact ih plain.2 frame.1 frame.2

/-- `callerStep` of the exercise is the certificate's source run with exactly one claim. -/
theorem callerStep_iff (call : Call) (state after : LedgerState) (claim : Claim) :
    callerStep ctx booth.operation call state = some (claim, after) ↔
      run ctx booth.operation (boothInputs call) state =
        .ok ([⟨claim.target, claim.selector, claim.commitment⟩], after) := by
  obtain ⟨target, selector, commitment, rest, shape, before, middle, last⟩ :
      ∃ target selector commitment rest, booth.operation.effects =
          booth.operation.effects.takeWhile (!isClaim ·) ++
            .claimContractCall target selector commitment :: rest ∧
        (booth.operation.effects.takeWhile (!isClaim ·)).all (!isClaim ·) = Bool.true ∧
        booth.operation.effects.dropWhile (!isClaim ·) =
          .claimContractCall target selector commitment :: rest ∧
        rest.all (!isClaim ·) = Bool.true := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have calls := runCalls_append (ctx := ctx) before
    (.claimContractCall target selector commitment :: rest)
  rw [← shape] at calls
  have tail := runCalls_append (ctx := ctx) last []
  rw [List.append_nil] at tail
  have unguarded : booth.operation.effectGuards.all (·.isNone) = Bool.true := rfl
  obtain ⟨claimTarget, claimSelector, claimCommitment⟩ := claim
  unfold callerStep CallCertificate.run boothInputs
  dsimp only
  rw [middle]
  generalize [("opening", Value.native call.opening), ("count", .uint most call.count)] = inputs
  cases Disclosure.entrypoint booth.operation with
  | error => simp [Except.isOk, Except.toBool, guard, failure]
  | ok =>
  cases circuit : booth.operation.circuit.run ctx inputs with
  | error => simp [unguarded, Except.toOption]
  | ok outputs =>
  simp only [unguarded, ite_true, calls, Except.isOk, Except.toBool, Except.toOption, guard,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases runEffectsWithEnv ctx (booth.operation.effects.takeWhile (!isClaim ·))
      (outputs ++ inputs) state with
  | error => simp
  | ok frame =>
  obtain ⟨values, held⟩ := frame
  simp only [CallEffects.runCalls, tail, Option.bind_some]
  cases target.eval ctx values <;> cases selector.eval ctx values <;>
    cases commitment.eval ctx values <;> cases runEffectsWithEnv ctx rest values held <;>
    simp [Except.map, and_assoc]

/-- A claim of the exercise in the certificate's terms. -/
def published (claim : Claim) : CallEffects.Claim :=
  ⟨claim.target, claim.selector, claim.commitment⟩

/-- The booth's relation publishes `claim` exactly when the certified step does. -/
theorem booth_emitted {program : Program}
    (checked : CallCertificate.check Booth.state booth.operation program = Bool.true)
    (agreement : Agreement ctx hash) {call : Call}
    (canonical : Canonical call) {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold : Nat} (soldOk : sold ≤ most)
    (claim : Claim) (nextSlots : List (Cell Scalar)) :
    CallCertificate.Accepted booth.operation program hash (boothInputs call)
        (boothSlots address sold) [published claim] nextSlots ↔
      ∃ after, callerStep ctx booth.operation call (booth.state address sold) =
          some (claim, after) ∧ encodeState Booth.state after = some nextSlots := by
  obtain ⟨inputs, inputsOk⟩ := booth_canonical canonical
  rw [CallCertificate.accepted_iff checked agreement inputsOk
    (booth_encoded length bytes soldOk)]
  exact exists_congr fun after => and_congr_left fun _ => (callerStep_iff _ _ _ _).symm

/-- The call which the booth's private inputs describe. -/
def boothCall (address : List Nat) (wires : Assignment) : Call :=
  ⟨address, (wires "%input_opening").val, (wires "%input_count").val⟩

/-- The call which the quota's private count describes. Its opening is outside the relation. -/
def quotaCall (address : List Nat) (opening : Scalar) (wires : Assignment) : Call :=
  ⟨address, opening.val, (wires "%input_count").val⟩

/-- The input list which `CanonicalInputs` describes holds a canonical count. -/
private theorem count_bound {circuit : Circuit} {values : EvalEnv} {wires : Assignment}
    (canonical : CanonicalInputs circuit values wires) {input : Input}
    (declared : input ∈ circuit.inputs) (name : input.name = "count") (ty : input.ty = .uint most) :
    (wires "%input_count").val ≤ most ∧
      values.lookup "count" = some (.uint most (wires "%input_count").val) := by
  obtain ⟨found, declaredTy, _, _⟩ := input
  dsimp only at name ty
  subst name ty
  obtain ⟨value, present, typed⟩ := canonical.complete _ declared
  have wire := canonical.binding _ declared value present typed
  rw [number_uint] at wire
  have same : (wires "%input_count").val = value := by
    rw [show wires "%input_count" = scalar value from wire]
    exact Nat.mod_eq_of_lt typed.1
  rw [same]
  exact ⟨typed.2.2, present⟩

/-- Whatever assignment the booth's prover chose, the relation accepts it only as a certified
step of the call that the assignment carries. -/
theorem booth_any {program : Program}
    (checked : CallCertificate.check Booth.state booth.operation program = Bool.true)
    (agreement : Agreement ctx hash) {call : Call}
    {address : List Nat} (length : address.length = 32)
    (bytes : address.all (· ≤ 255) = Bool.true) {sold : Nat} (soldOk : sold ≤ most)
    (claim : Claim) (nextSlots : List (Cell Scalar)) :
    (∃ wires, call = boothCall address wires ∧ CallCertificate.AcceptedBy program hash wires
        (boothSlots address sold) [published claim] nextSlots) ↔
      call.address = address ∧ Canonical call ∧
        ∃ after, callerStep ctx booth.operation call (booth.state address sold) =
          some (claim, after) ∧ encodeState Booth.state after = some nextSlots := by
  constructor
  · rintro ⟨wires, rfl, accepted⟩
    have ⟨_, _, _, _, satisfies, _⟩ := accepted
    have canonical := CallCertificate.assigned_canonical checked satisfies
    have callOk : Canonical (boothCall address wires) := ⟨length, bytes, Fin.isLt _,
      (count_bound canonical (.tail _ (.head _)) rfl rfl).1⟩
    exact ⟨rfl, callOk, (booth_emitted checked agreement callOk length bytes soldOk claim
      nextSlots).mp ⟨wires, canonical, accepted⟩⟩
  · rintro ⟨rfl, callOk, stepped⟩
    obtain ⟨wires, canonical, accepted⟩ := (booth_emitted checked agreement callOk length
      bytes soldOk claim nextSlots).mpr stepped
    refine ⟨wires, ?_, accepted⟩
    have opening := canonical.binding _ (.head _) call.opening rfl ⟨callOk.opening, trivial⟩
    have count := canonical.binding _ (.tail _ (.head _)) call.count rfl
      (canonical_count callOk.count)
    rw [number_native] at opening
    rw [number_uint] at count
    simp only [boothCall]
    rw [show wires "%input_opening" = scalar call.opening from opening,
      show wires "%input_count" = scalar call.count from count,
      show (scalar call.opening).val = call.opening from Nat.mod_eq_of_lt callOk.opening,
      show (scalar call.count).val = call.count from Nat.mod_eq_of_lt (fits callOk.count)]

/-- Whatever assignment the quota's prover chose, the relation accepts it only as a certified
step for the count that the assignment carries. The circuit bounds that count. -/
theorem quota_any {bytes : ArtifactBytes.Bytes}
    (checked : ShippedCertificate.check Quota.state quota.operation bytes = Bool.true) :
    ∃ relation, decodeScalarCallBytes bytes = .ok relation ∧
      ∀ {ctx : EvalContext} {hash : Hash}, HashAgreement ctx hash →
        ∀ {theirs : Call} {left : Nat}, left ≤ most → ∀ nextSlots,
        ((∃ wires returned, theirs.count = (wires "%input_count").val ∧
            ShippedCertificate.AcceptedBy relation hash wires (quotaSlots left) nextSlots
              returned) ↔
          theirs.count ≤ most ∧
          ∃ after, calleeStep ctx quota.operation theirs (quota.state left) = some after ∧
            GenericStateEncoding.encodeState Quota.state after = some nextSlots) := by
  obtain ⟨relation, decoded, accepted⟩ := ShippedCertificate.checked_bytes_accepted_iff checked
  refine ⟨relation, decoded, ?_⟩
  intro ctx hash poseidon theirs left leftOk nextSlots
  have quota_iff := fun inputs canonical returned => accepted ctx hash poseidon
    (quotaInputs theirs) inputs (quota.state left) (quotaSlots left) nextSlots returned canonical
    (quota_admitted leftOk)
  constructor
  · rintro ⟨wires, returned, count, ran⟩
    have canonical := ShippedCertificate.checked_bytes_canonical checked decoded ran
    have bound := (count_bound canonical (.head _) rfl rfl).1
    have carried : ShippedApplicability.assignedInputs quota.operation.circuit wires =
        quotaInputs theirs := by
      unfold quotaInputs
      rw [count]
      rfl
    rw [carried] at canonical
    obtain ⟨result, next, ran, encoded, _⟩ :=
      (quota_iff wires canonical returned).mp ⟨wires, canonical, ran⟩
    exact ⟨count ▸ bound, next, by
      unfold calleeStep
      rw [show [("count", Value.uint most theirs.count)] = quotaInputs theirs from rfl, ran]
      rfl, encoded⟩
  · rintro ⟨bound, after, stepped, encoded⟩
    unfold calleeStep at stepped
    rw [show [("count", Value.uint most theirs.count)] = quotaInputs theirs from rfl] at stepped
    cases ran : quota.operation.run ctx (quotaInputs theirs) (quota.state left) with
    | error => simp [ran, Except.toOption] at stepped
    | ok result =>
      obtain ⟨result, next⟩ := result
      simp only [ran, Except.toOption, Option.map_some, Option.some.injEq] at stepped
      subst stepped
      obtain ⟨inputs, inputsOk⟩ := quota_canonical bound
      obtain ⟨wires, canonical, accepted⟩ :=
        (quota_iff inputs inputsOk _).mpr ⟨result, next, ran, encoded, rfl⟩
      have carried := (count_bound canonical (.head _) rfl rfl).2
      simp only [quotaInputs, List.lookup, beq_self_eq_true, Option.some.injEq,
        Value.uint.injEq, true_and] at carried
      exact ⟨wires, _, carried, accepted⟩

/-- Two relations accept one sale. Each prover chooses its own assignment, so nothing here bounds
a value or names a compiled plan. The booth claims a call, the claim is the quota's own claim for
its copy of the call, and both reach the given slots. The clause between the two relations is the
ledger's rule for claimed calls. -/
def SaleAccepted (boothProgram : Program) (quotaRelation : NativeRelationJson.ScalarCall)
    (ctx : EvalContext) (hash : Hash) (ours theirs : Call) (address : List Nat) (sold left : Nat)
    (boothNext : List (Cell Scalar)) (quotaNext : List NativeState.Slot) : Prop :=
  ∃ (boothWires quotaWires : Assignment) (opening : Scalar) (claim : Claim),
    ours = boothCall address boothWires ∧
    CallCertificate.AcceptedBy boothProgram hash boothWires (boothSlots address sold)
      [published claim] boothNext ∧
    theirs = quotaCall theirs.address opening quotaWires ∧ theirs.claim ctx = some claim ∧
    ∃ returned, ShippedCertificate.AcceptedBy quotaRelation hash quotaWires (quotaSlots left)
      quotaNext returned

/-- The two emitted relations accept a sale exactly when its two calls are in range and the
certified pair commits it. A sale they accept keeps the sum of tickets sold and tickets left, or
its two calls are a collision. -/
theorem emitted_sale {boothProgram : Program} {quotaBytes : ArtifactBytes.Bytes}
    (boothChecked : CallCertificate.check Booth.state booth.operation boothProgram = Bool.true)
    (quotaChecked : ShippedCertificate.check Quota.state quota.operation quotaBytes =
      Bool.true) :
    ∃ quotaRelation, decodeScalarCallBytes quotaBytes = .ok quotaRelation ∧
      ∀ {ctx : EvalContext} {hash : Hash}, Admitted ctx → Agreement ctx hash →
        HashAgreement ctx hash → ∀ {address : List Nat}, address.length = 32 →
        address.all (· ≤ 255) = Bool.true → ∀ {sold left : Nat}, sold ≤ most → left ≤ most →
        ∀ (ours theirs : Call) (id : IntentId) boothNext quotaNext,
        (SaleAccepted boothProgram quotaRelation ctx hash ours theirs address sold left
            boothNext quotaNext ↔
          ours.address = address ∧ Canonical ours ∧ Canonical theirs ∧
          ∃ after, commit (pair ctx booth quota ours theirs) id Bool.true
              ⟨booth.state address sold, quota.state left, []⟩ = some after ∧
            encodeState Booth.state after.caller = some boothNext ∧
            GenericStateEncoding.encodeState Quota.state after.callee = some quotaNext) ∧
        (SaleAccepted boothProgram quotaRelation ctx hash ours theirs address sold left
            boothNext quotaNext →
          Collision ctx ours theirs ∨ ∃ sold' left', sold' + left' = sold + left ∧
            sold' ≤ most ∧ boothNext = boothSlots address sold' ∧
            quotaNext = quotaSlots left') := by
  obtain ⟨quotaRelation, decoded, quota_iff⟩ := quota_any quotaChecked
  refine ⟨quotaRelation, decoded, ?_⟩
  intro ctx hash admitted agreement poseidon address length bytes sold left soldOk leftOk ours
    theirs id boothNext quotaNext
  have booth_iff := fun claim => booth_any (call := ours) boothChecked agreement length
    bytes soldOk claim boothNext
  have quota_iff := quota_iff (theirs := theirs) poseidon leftOk quotaNext
  have commits : SaleAccepted boothProgram quotaRelation ctx hash ours theirs address sold
      left boothNext quotaNext ↔
      ours.address = address ∧ Canonical ours ∧ Canonical theirs ∧
      ∃ after, commit (pair ctx booth quota ours theirs) id Bool.true
          ⟨booth.state address sold, quota.state left, []⟩ = some after ∧
        encodeState Booth.state after.caller = some boothNext ∧
        GenericStateEncoding.encodeState Quota.state after.callee = some quotaNext := by
    constructor
    · rintro ⟨boothWires, quotaWires, opening, claim, oursIs, caller, theirsIs, agreed, returned,
        callee⟩
      obtain ⟨same, oursOk, caller, first, callerEncoded⟩ :=
        (booth_iff claim).mp ⟨boothWires, oursIs, caller⟩
      obtain ⟨count, callee, second, calleeEncoded⟩ :=
        quota_iff.mp ⟨quotaWires, returned, congrArg Call.count theirsIs, callee⟩
      have target : theirs.address = address := by
        have source := (booth.sound ctx ours address sold claim _ admitted oursOk length bytes
          soldOk first).1
        unfold Call.claim at source agreed
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp source
        obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp agreed
        exact congrArg Claim.target same
      refine ⟨same, oursOk, ⟨target ▸ length, target ▸ bytes, ?_, count⟩,
        ⟨caller, callee, [id]⟩, (AtomicPair.committed _).mpr ⟨rfl, by simp, rfl, claim, first,
          by simpa [pair, agreed] using second⟩, callerEncoded, calleeEncoded⟩
      rw [theirsIs]
      exact Fin.isLt _
    · rintro ⟨same, oursOk, theirsOk, after, committed, callerEncoded, calleeEncoded⟩
      obtain ⟨_, _, _, claim, first, second⟩ := (AtomicPair.committed _).mp committed
      dsimp only [pair] at second
      split at second <;> try contradiction
      next agreed =>
        obtain ⟨boothWires, oursIs, caller⟩ :=
          (booth_iff claim).mpr ⟨same, oursOk, _, first, callerEncoded⟩
        obtain ⟨quotaWires, returned, count, callee⟩ :=
          quota_iff.mpr ⟨theirsOk.count, _, second, calleeEncoded⟩
        refine ⟨boothWires, quotaWires, scalar theirs.opening, claim, oursIs, caller, ?_, agreed,
          returned, callee⟩
        rw [quotaCall, ← count,
          show (scalar theirs.opening).val = theirs.opening from Nat.mod_eq_of_lt theirsOk.opening]
  refine ⟨commits, fun accepted => ?_⟩
  obtain ⟨_, oursOk, theirsOk, after, committed, callerEncoded, calleeEncoded⟩ :=
    commits.mp accepted
  rcases invariant_or_collision booth quota admitted oursOk theirsOk length bytes soldOk leftOk
    committed with collision | ⟨sold', left', caller, callee, sum⟩
  · exact .inl collision
  · rw [caller] at callerEncoded
    rw [callee] at calleeEncoded
    have soldOk' := booth_bound callerEncoded
    refine .inr ⟨sold', left', sum, soldOk', ?_, ?_⟩
    · exact Option.some.inj (callerEncoded.symm.trans (booth_encoded length bytes soldOk'))
    · exact Option.some.inj
        (calleeEncoded.symm.trans (quota_encoded (quota_bound calleeEncoded)))

/-! ### The booth's relation in the kernel

`emittedBooth` is the relation that the compiler lowers for the certified booth. `main` requires
the deployed file to decode to it. The kernel evaluates the check below on the whole term. -/

deriving instance ToExpr for Visibility
deriving instance ToExpr for Operand
deriving instance ToExpr for Instruction
deriving instance ToExpr for Program

private def loweredBooth : Except String Program := do
  let (_, relation) ← (Zkir.lowerPrunedEntrypoint Booth.state
    (Passes.pruneEntrypoint booth.operation) .rangeAndAssertions).mapError fun found =>
      Diagnostic.message found
  return (← NativeRelationJson.decodeScalarCall relation).body

elab "lowered_booth" : term =>
  match loweredBooth with
  | .ok program => return toExpr program
  | .error message => throwError message

def emittedBooth : Program := lowered_booth

theorem booth_checked :
    CallCertificate.check Booth.state booth.operation emittedBooth = Bool.true := by
  decide +kernel

/-- A stand-in hash which adds. It meets both hash premises, so they are not contradictory. -/
def sumHash : Hash := fun values => scalar (values.map (·.val)).sum

def sumContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain left right => .ok (scalar [domain, left, right].sum).val
  transientHash := fun values => .ok (scalar values.sum).val }

theorem sum_admitted : Admitted sumContext := ⟨rfl⟩
theorem sum_agreement : Agreement sumContext sumHash := ⟨rfl, fun _ => rfl⟩
theorem sum_poseidon : HashAgreement sumContext sumHash := ⟨rfl, fun _ _ _ => rfl⟩

def boothSale (count : Nat) : Call := ⟨BoothProof.address, 5, count⟩

private theorem sale_canonical {count : Nat} (bound : count ≤ most) :
    Canonical (boothSale count) := ⟨rfl, rfl, show 5 < Field.modulus by decide, bound⟩

/-- Accepted: three tickets sold, twelve more, and the claim that the source publishes. -/
theorem emitted_booth_accepts :
    CallCertificate.Accepted booth.operation emittedBooth sumHash (boothInputs (boothSale 12))
      (boothSlots BoothProof.address 3) [⟨BoothProof.address, takeSelector, 17⟩]
      (boothSlots BoothProof.address 15) :=
  (booth_emitted booth_checked sum_agreement (sale_canonical (by decide)) (by decide)
    (by decide) (by decide) ⟨BoothProof.address, takeSelector, 17⟩ _).mpr
      ⟨booth.state BoothProof.address 15, by with_unfolding_all rfl,
        booth_encoded (by decide) (by decide) (by decide)⟩

/-- Rejected: the same sale with any other claim, or with any other successor. -/
theorem emitted_booth_fixes_the_claim {claims : List CallEffects.Claim}
    {nextSlots : List (Cell Scalar)}
    (accepted : CallCertificate.Accepted booth.operation emittedBooth sumHash
      (boothInputs (boothSale 12)) (boothSlots BoothProof.address 3) claims nextSlots) :
    claims = [⟨BoothProof.address, takeSelector, 17⟩] ∧
      nextSlots = boothSlots BoothProof.address 15 := by
  obtain ⟨_, inputsOk⟩ := booth_canonical (sale_canonical (count := 12) (by decide))
  exact CallCertificate.accepted_unique booth_checked sum_agreement inputsOk
    (booth_encoded (by decide) (by decide) (by decide)) accepted emitted_booth_accepts

/-- Rejected: one ticket more than the counter can hold. No claim or successor is accepted. -/
theorem emitted_booth_refuses_overflow (claims : List CallEffects.Claim)
    (nextSlots : List (Cell Scalar)) :
    ¬ CallCertificate.Accepted booth.operation emittedBooth sumHash (boothInputs (boothSale 1))
      (boothSlots BoothProof.address most) claims nextSlots := by
  obtain ⟨_, inputsOk⟩ := booth_canonical (sale_canonical (count := 1) (by decide))
  rw [CallCertificate.accepted_iff booth_checked sum_agreement inputsOk
    (booth_encoded (by decide) (by decide) (Nat.le_refl _))]
  rintro ⟨next, ran, _⟩
  have refused : CallCertificate.run sumContext booth.operation (boothInputs (boothSale 1))
      (booth.state BoothProof.address most) =
      .error "scalar conversion exceeds unsigned bound" := by with_unfolding_all rfl
  cases refused.symm.trans ran

/-- Rows that the check does not need. The slots of a typed state already bound the values that
rows 4, 6 and 8 bound. Row 89 asserts a weaker bound than the row after it. Row 93 returns
nothing. -/
private def redundantRows : List Nat :=
  (List.range emittedBooth.instructions.length).filter fun row =>
    CallCertificate.check Booth.state booth.operation
      {emittedBooth with instructions := emittedBooth.instructions.eraseIdx row}

end Emitted

run_cmd
  for root in [``Joint.invariant, ``Joint.misrouted, ``Joint.loose_uncertified, ``BoothProof.sound,
      ``QuotaProof.sound, ``loose_sound, ``invariant_or_collision,
      ``callee_alone_lowers_the_sum, ``CallCertificate.checked_bytes_accepted_iff,
      ``CallCertificate.assigned_run, ``CallCertificate.check_silent, ``booth_any, ``quota_any,
      ``emitted_sale, ``booth_checked, ``emitted_booth_accepts,
      ``emitted_booth_fixes_the_claim, ``emitted_booth_refuses_overflow] do
    for name in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "{root} rests on {name}"

private def fileBytes (content : String) : ArtifactBytes.Bytes :=
  (content ++ "\n").toUTF8.data.toList

/-- Lower a certified operation again and require the exact bytes of both deployed files. -/
private def emits (name : Name) (contract : Contract) (operation : Entrypoint)
    (circuit plan : ArtifactBytes.Bytes) : _root_.Bool :=
  match Zkir.lowerPrunedEntrypoint contract.state (Passes.pruneEntrypoint operation)
      .rangeAndAssertions with
  | .error _ => Bool.false
  | .ok (lowered, relation) =>
    circuit == fileBytes relation.pretty &&
    plan == fileBytes (Compiler.nativePlanJson TargetProfile.current name contract.state
      contract.constructor (Passes.pruneEntrypoint operation) lowered Bool.false []).compress

private def demand (ok : _root_.Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"ticket pair: {label}")

/-- The deployed file decodes to the relation that the kernel checked. -/
private def deployedBooth (circuit : ArtifactBytes.Bytes) : _root_.Bool :=
  match ScalarCellZkirByteBinding.decodeScalarCallBytes circuit with
  | .ok call => call == ⟨[], emittedBooth⟩
  | .error _ => Bool.false

private def checkArtifacts (directory : System.FilePath) : IO Unit := do
  let load := fun (name : String) =>
    return (← IO.FS.readBinFile (directory / name)).data.toList
  for (name, contract, operation, entrypoint) in [
      (`Booth, Booth, booth.operation, "sell"), (`Quota, Quota, quota.operation, "take"),
      (`LooseQuota, LooseQuota, looseCertified.operation, "take")] do
    let circuit ← load s!"{name}/{name}.{entrypoint}.zkir"
    let plan ← load s!"{name}/{name}.{entrypoint}.impact.json"
    demand (emits name contract operation circuit plan)
      s!"{name} files differ from its certified operation"
    let preserved := if name == `Booth then
        CallCertificate.checkBytes contract.state operation circuit && deployedBooth circuit
      else ShippedCertificate.check contract.state operation circuit
    demand preserved s!"{name} circuit fails the preservation check"
  demand (redundantRows == [4, 6, 8, 89, 93]) "the check misses a dropped booth row"

/-- The values which one accepted intent publishes, read from the retained record. -/
private structure Sale where
  address : List Nat
  selector : List Nat
  commitment : String
  count : Nat
  sold : Nat
  left : Nat
  soldAfter : Nat
  leftAfter : Nat
  deriving FromJson

/-- Run both certified operations on the recorded values. The opening is private and the
record omits it, so the stand-in hash returns the recorded commitment for a stand-in opening. -/
private def checkSale (sale : Sale) : IO Unit := do
  let some commitment := sale.commitment.toNat? | throw (IO.userError "invalid commitment")
  let ctx : EvalContext := { testContext with
    transientHash := fun words =>
      if words == [1, sale.count] then .ok commitment else .error "unexpected call" }
  let call : Call := ⟨sale.address, 1, sale.count⟩
  let before : Snapshot LedgerState LedgerState :=
    ⟨booth.state sale.address sale.sold, quota.state sale.left, []⟩
  let after : Snapshot LedgerState LedgerState :=
    ⟨booth.state sale.address sale.soldAfter, quota.state sale.leftAfter, [[1]]⟩
  let some (claim, _) := callerStep ctx booth.operation call before.caller
    | throw (IO.userError "the certified booth refuses the recorded sale")
  demand (claim == ⟨sale.address, sale.selector, commitment⟩) "claim differs from the receipt"
  let some result := commit (pair ctx booth quota call call) [1] Bool.true before
    | throw (IO.userError "the certified pair refuses the recorded sale")
  demand (result.caller == after.caller && result.callee == after.callee) "successor states"
  demand (sale.soldAfter + sale.leftAfter == sale.sold + sale.left) "sum changed"
  demand (calleeStep ctx quota.operation {call with count := sale.leftAfter + 1}
    (quota.state sale.leftAfter)).isNone "the certified quota accepts an overdraw"

end TicketPairReceipt

open TicketPairReceipt in
/-- Usage: `TicketPairReceipt.lean EMITTED_DIRECTORY [SALE.json]`. -/
def main (args : List String) : IO Unit := do
  let directory :: rest := args | throw (IO.userError "expected the emitted directory")
  checkArtifacts directory
  IO.println "three certified operations lower to the emitted files"
  for path in rest do
    let sale ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= Lean.fromJson?)
    checkSale sale
    IO.println "the certified pair reproduces the recorded sale"
