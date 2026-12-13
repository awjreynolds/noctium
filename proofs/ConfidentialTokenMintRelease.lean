import proofs.ConfidentialTokenMintPreservation

namespace OpenZeppelinPort.ConfidentialTokenMintRelease

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintSupply (mintEntry MintHistory mintAccountLookup)
open ConfidentialTokenMintImpactGroups (Groups padded projectRows project concreteGroups)
open ConfidentialTokenMintImpactPlan (Scheduled operations expected)
open ConfidentialTokenMintImpactExecution (Concrete evaluateScheduled)
open ConfidentialTokenMintMachineLaws (membership)
open ConfidentialTokenMintPlanEvaluation (memos epochs scheduledOps)
open ConfidentialTokenMintNativeReads (recipient environment)
open ConfidentialTokenMintNativeMeaning (Witness Satisfies)
open ConfidentialTokenMintCompleteness (Matched)
open ConfidentialTokenMintSoundness (check checked_layout)
open ConfidentialTokenMintTranscript (results)

/- The chain observer sees only mint's two public membership checks and
their guarded initialization, groups 28 through 45 of the padded Impact
statement. Both checks disclose the recipient. Each absent child authorizes
its own reset at that recipient. An existing child authorizes zero padding
only. This is a successful-call policy. It excludes all other groups, other
state, failure and timing signals, fees, proof bytes and host traffic.
The statement makes no secrecy claim for ciphertexts or the supply delta. -/

structure Release where
  address : List Nat
  hasMemos : _root_.Bool
  hasEpoch : _root_.Bool

def release (state : LedgerState) (address : List Nat) : Release :=
  ⟨address, (mintAccountLookup state "memos" address).isSome,
    (mintAccountLookup state "creditEpochs" address).isSome⟩

def observe (groups : Groups) : Groups := (groups.drop 28).take 18

private def padding (widths : List Nat) : Groups :=
  widths.map fun n => List.replicate n zero

private def resetMemo (addr : List Nat) (enabled : _root_.Bool) : Groups :=
  if enabled then concreteGroups (.listReset 3 [addr]) else padding [4, 6, 8, 1]

private def resetEpoch (addr : List Nat) (enabled : _root_.Bool) : Groups :=
  if enabled then
    ([.indexPath 4 Bool.true [], .pushBytes Bool.false addr,
      .pushU64 Bool.true 0, .scalar (.insert 2)] : List Concrete).flatMap concreteGroups
  else padding [4, 6, 5, 1]

def allowed (r : Release) : Groups :=
  (membership 3 r.address r.hasMemos).flatMap concreteGroups ++
  resetMemo r.address (!r.hasMemos) ++
  (membership 4 r.address r.hasEpoch).flatMap concreteGroups ++
  resetEpoch r.address (!r.hasEpoch)

private def scheduleGroups (a : Assignment) : Groups :=
  (List.zipWith padded operations (scheduledOps a)).flatten

set_option maxRecDepth 4096 in
private theorem schedule_exact (a : Assignment) :
    observe (scheduleGroups a) = allowed ⟨recipient a, memos a, epochs a⟩ := by
  unfold scheduleGroups scheduledOps
  cases memos a <;> cases epochs a <;> rfl


variable {zkir impact : ArtifactBytes.Bytes} {p : ConfidentialTokenMintRelation.MintProgram}
    {ctx : EvalContext} {hash : Hash} {w : Witness} {args : List Scalar}
    {streams : InputStreams} {groups : Groups} {state : LedgerState}
    {ms : Option (List (List Value))} {old : Option Nat}

private theorem emitted {steps : List Scheduled} {ops : List (List Concrete)}
    {active : List Concrete} {env : EvalEnv}
    (evaluated : steps.mapM (evaluateScheduled ctx env) = some ops)
    (seen : projectRows ctx env steps = some (active, groups)) :
    groups = (List.zipWith padded steps ops).flatten := by
  induction steps generalizing active groups ops with
  | nil =>
    cases seen
    cases evaluated
    rfl
  | cons s rest ih =>
    rw [List.mapM_cons] at evaluated
    rw [projectRows] at seen
    cases head : evaluateScheduled ctx env s <;> rw [head] at evaluated seen
    · contradiction
    cases tail : rest.mapM (evaluateScheduled ctx env) <;> rw [tail] at evaluated
    · contradiction
    cases tailSeen : projectRows ctx env rest <;> rw [tailSeen] at seen
    · contradiction
    next result =>
      obtain ⟨more, gs⟩ := result
      cases evaluated
      cases seen
      exact congrArg (fun xs => _ ++ xs) (ih tail tailSeen)

private theorem groups_eq
    (verified : check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    groups = scheduleGroups w.native := by
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := verified
  obtain ⟨parsed, _, plan, _⟩ := ConfidentialTokenMintNativeReads.check_sound reads
  rw [parsed] at program
  obtain ⟨passed, evaluated⟩ := ConfidentialTokenMintPlanEvaluation.evaluated
    reads guards program plan sat
  have projected := ConfidentialTokenMintGroupAgreement.checked_project
    reads guards program plan sat
  simp only [project, _root_.guard, sat.modulus, beq_self_eq_true, passed, ite_true,
    Bind.bind, Option.bind, Pure.pure] at projected
  cases rows : projectRows ctx (environment w.native (results w)) expected.operations <;>
    rw [rows] at projected
  · contradiction
  next pair =>
    obtain ⟨active, gs⟩ := pair
    dsimp only at projected
    split at projected <;> try contradiction
    cases projected
    exact emitted evaluated rows

theorem history_release {addr : List Nat} (history : MintHistory state addr ms old) :
    release state addr = ⟨addr, ms.isSome, old.isSome⟩ := by
  obtain ⟨_, _, memosFound, epochsFound, previous, epoch⟩ := history
  simp only [release, mintAccountLookup, memosFound, epochsFound, Bind.bind, Option.bind,
    previous, epoch, Option.isSome_map]

/-- Evaluate the actual guard expressions at the two reset sites, using the
membership results of the two independently addressed source maps. -/
def sourceActivity (ctx : EvalContext) (r : Release) :
    Except String (_root_.Bool × _root_.Bool) := do
  let some memo := mintEntry.effectGuardAt 13 | throw "missing memo reset guard"
  let some epoch := mintEntry.effectGuardAt 15 | throw "missing epoch reset guard"
  return (← memo.eval ctx [("memoListPresent", .bool r.hasMemos)],
    ← epoch.eval ctx [("epochPresent", .bool r.hasEpoch)])

def activity (view : Groups) : _root_.Bool × _root_.Bool :=
  ((view[5]?.bind List.head?) == some (scalar 112),
   (view[14]?.bind List.head?) == some (scalar 112))

theorem source_guards (ctx : EvalContext) (r : Release) :
    sourceActivity ctx r = .ok (!r.hasMemos, !r.hasEpoch) := by
  obtain ⟨_, m, e⟩ := r
  cases m <;> cases e <;> with_unfolding_all rfl

theorem recover_activity (r : Release) :
    activity (allowed r) = (!r.hasMemos, !r.hasEpoch) := by
  obtain ⟨_, m, e⟩ := r
  cases m <;> cases e <;> rfl

theorem authorized
    (verified : check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (matched : Matched state w ms old) :
    observe groups = allowed (release state (recipient w.native)) := by
  have memo : memos w.native = ms.isSome := ConfidentialTokenMintRootEncoding.trace_memos matched
  have epoch : epochs w.native = old.isSome := ConfidentialTokenMintRootEncoding.trace_epochs matched
  rw [groups_eq verified program sat, schedule_exact, memo, epoch,
    history_release matched.account.history]

theorem agrees
    (verified : check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (matched : Matched state w ms old) :
    sourceActivity ctx (release state (recipient w.native)) = .ok (activity (observe groups)) := by
  rw [authorized verified program sat matched, recover_activity, source_guards]

open ConfidentialTokenMintNativeMeaning (littleEndian ValidDigest)
open ConfidentialTokenMintInputCompleteness (Inputs packed)
open NativeRelationJson (littleEndianValue)

/-- The two FAB chunks are visible in the first membership query, even when
both reset payloads are blank. The two initialization opcodes reveal both
presence bits without relying on any private lane. -/
def recover (view : Groups) : Option Release := do
  let key ← view[2]?
  let high ← key[4]?
  let low ← key[5]?
  let (memo, epoch) := activity view
  return ⟨littleEndian low.val 31 ++ [high.val], !memo, !epoch⟩

theorem recover_release (r : Release) (valid : ValidDigest r.address) :
    recover (allowed r) = some r := by
  obtain ⟨addr, m, e⟩ := r
  obtain ⟨lo, hi, joined⟩ := packed (bs := addr) valid
  have len : (littleEndian (littleEndianValue (addr.take 31)) 31).length = 31 := rfl
  have drop : addr.drop 31 = [addr[31]?.getD 0] :=
    (congrArg (List.drop 31) joined.symm).trans (List.drop_left' len)
  have high : littleEndianValue (addr.drop 31) = addr[31]?.getD 0 := by
    rw [drop]
    simp [littleEndianValue]
  have highEq : (scalar (littleEndianValue (addr.drop 31))).val = addr[31]?.getD 0 := by
    rw [high]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide))
  have lowEq : (scalar (littleEndianValue (addr.take 31))).val = littleEndianValue (addr.take 31) :=
    Nat.mod_eq_of_lt (Nat.lt_trans lo (by decide))
  unfold recover
  rw [recover_activity]
  change some (Release.mk (littleEndian (scalar (littleEndianValue (addr.take 31))).val 31 ++
    [(scalar (littleEndianValue (addr.drop 31))).val]) (!!m) (!!e)) = _
  rw [highEq, lowEq, joined, Bool.not_not, Bool.not_not]

/-- Only the native relation, checked artifact pair and authentic entering
ledger reads are premises. The state and the public statement identify the
run, so no equality of host contexts, private tapes, or prior contents is
needed between two runs. -/
def Admitted (state : LedgerState) (addr : List Nat) (groups : Groups) : Prop :=
  ∃ (zkir impact : ArtifactBytes.Bytes) (p : ConfidentialTokenMintRelation.MintProgram)
      (ctx : EvalContext) (hash : Hash) (w : Witness) (args : List Scalar)
      (streams : InputStreams) (ms : Option (List (List Value))) (old : Option Nat),
    check zkir impact = Bool.true ∧
    (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p ∧
    Satisfies ctx hash p w args streams groups ∧ Matched state w ms old ∧
    addr = recipient w.native

theorem exact_view {addr : List Nat} (admitted : Admitted state addr groups) :
    observe groups = allowed (release state addr) ∧
    recover (observe groups) = some (release state addr) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, verified, program, sat, matched, rfl⟩ := admitted
  rw [authorized verified program sat matched]
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := verified
  rw [(ConfidentialTokenMintNativeReads.check_sound reads).1] at program
  have layout := (ConfidentialTokenMintNativeGuards.check_sound guards program).2.1
  exact ⟨rfl, recover_release _ (ConfidentialTokenMintNativeReads.recipient_valid layout sat)⟩

theorem two_run {right : LedgerState} {a b : List Nat} {other : Groups}
    (leftRun : Admitted state a groups) (rightRun : Admitted right b other) :
    observe groups = observe other ↔ release state a = release right b := by
  obtain ⟨seen, restored⟩ := exact_view leftRun
  obtain ⟨seen', restored'⟩ := exact_view rightRun
  constructor
  · intro eq
    rw [eq, restored'] at restored
    exact (Option.some.inj restored).symm
  · intro eq
    rw [seen, seen', eq]

/-- Read both children on the entering snapshot. The memo branch only
touches the memo tree, so the epoch query uses the same entering contents.
The two lookups and the guard expressions come from the production entry. -/
def probe (ctx : EvalContext) (state : LedgerState) (addr : List Nat) :
    Except String (_root_.Bool × _root_.Bool) := do
  let env := [("recipient", Value.bytes 32 addr)]
  let (first, _) ← runEffectWithEnv ctx (mintEntry.effects[12]'(by decide)) env state
  let (second, _) ← runEffectWithEnv ctx (mintEntry.effects[14]'(by decide)) env state
  let some memo := mintEntry.effectGuardAt 13 | throw "missing memo reset guard"
  let some epoch := mintEntry.effectGuardAt 15 | throw "missing epoch reset guard"
  return (← memo.eval ctx first, ← epoch.eval ctx second)

private def path (line col : Nat) : List PathKey :=
  [.mk (.bytes 32) (.disclose ⟨"examples/openzeppelin/ConfidentialToken.lean", line, col⟩
    (.ref "recipient"))]

private theorem member_step {addr : List Nat} {entries : List (Value × LedgerValue)}
    (ctx : EvalContext) (valid : ValidDigest addr) (name destination : String) (l c : Nat)
    (found : state.trees.lookup name = some (.map entries)) :
    let env := [("recipient", Value.bytes 32 addr)]
    runEffectWithEnv ctx (.memberPath name destination (path l c)) env state =
      .ok ((destination, .bool (entries.lookup (.bytes 32 addr)).isSome) :: env, state) := by
  let env := [("recipient", Value.bytes 32 addr)]
  have evaluated : (mint_semantics_helper% evaluatePath) ctx env (path l c) =
      .ok [.bytes 32 addr] := by
    change ([_].mapM (fun key : PathKey => match key with
      | .mk ty expression => do
        let v ← expression.eval ctx env
        if !(mint_semantics_helper% canonical) ctx ty v then throw "noncanonical nested map key"
        pure (Value.pack ty v))) = (Except.ok _ : Except String _)
    have ref : (Expr.ref "recipient" : Expr (.bytes 32)).eval ctx env = .ok addr :=
      ConfidentialTokenMintBalanceConstruction.eval_bytes_ref rfl valid
    simp only [List.mapM_cons, disclose_evaluation, ref, Bind.bind, Except.bind, canonical_eq,
      ConfidentialTokenMintBalanceConstruction.valid_digest valid]
    rfl
  unfold env at evaluated
  dsimp only
  simp only [runEffectWithEnv, evaluated, found]
  rfl

theorem probe_exact {addr : List Nat} (ctx : EvalContext) (valid : ValidDigest addr)
    (history : MintHistory state addr ms old) :
    probe ctx state addr = sourceActivity ctx (release state addr) := by
  rw [source_guards, history_release history]
  obtain ⟨_, _, m, e, list, epoch⟩ := history
  have first := member_step ctx valid "memos" "memoListPresent" 592 18 m
  have second := member_step ctx valid "creditEpochs" "epochPresent" 597 25 e
  dsimp only at first second
  rw [list, Option.isSome_map] at first
  rw [epoch, Option.isSome_map] at second
  have op1 : mintEntry.effects[12]'(by decide) =
      .memberPath "memos" "memoListPresent" (path 592 18) := rfl
  have op2 : mintEntry.effects[14]'(by decide) =
      .memberPath "creditEpochs" "epochPresent" (path 597 25) := rfl
  unfold probe
  dsimp only
  rw [op1, op2, first, second]
  cases ms <;> cases old <;> with_unfolding_all rfl

theorem probe_agrees
    (verified : check zkir impact = Bool.true)
    (program : (ArtifactBytes.parse zkir).bind ConfidentialTokenMintRelation.decode = .ok p)
    (sat : Satisfies ctx hash p w args streams groups)
    (matched : Matched state w ms old) :
    probe ctx state (recipient w.native) = .ok (activity (observe groups)) := by
  have same := agrees verified program sat matched
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, _⟩, _⟩, guards⟩ := verified
  rw [(ConfidentialTokenMintNativeReads.check_sound reads).1] at program
  have layout := (ConfidentialTokenMintNativeGuards.check_sound guards program).2.1
  rw [probe_exact _ (ConfidentialTokenMintNativeReads.recipient_valid layout sat)
    matched.account.history, same]

open ConfidentialTokenMintSupply (uint128Max)
open ConfidentialTokenMintSourceInputs (checked_inputs)
open ConfidentialTokenMintNativeMemo (readOutputs)

/-- Every admitted statement has a successful run of the production source
entrypoint. Its reconstructed source input supplies the same recipient. -/
theorem source_of_admitted {addr : List Nat} (run : Admitted state addr groups) :
    ∃ (ctx : EvalContext) (env outputs : EvalEnv) (next : LedgerState),
      env.lookup "recipient" = some (.bytes 32 addr) ∧
      mintEntry.run ctx env state = .ok (outputs, next) ∧
      readOutputs groups = some outputs ∧
      probe ctx state addr = .ok (activity (observe groups)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, verified, program, sat, matched, rfl⟩ := run
  obtain ⟨env, outputs, next, inputs, out, ok, _⟩ :=
    ConfidentialTokenMintSoundness.native_to_source verified program sat
      matched.account matched.supplyCell
  refine ⟨_, env, outputs, next, ?_, ok, out, probe_agrees verified program sat matched⟩
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
  obtain ⟨⟨⟨reads, _⟩, _⟩, _⟩ := verified
  rw [(ConfidentialTokenMintNativeReads.check_sound reads).1] at program
  rw [(checked_inputs reads program sat).1] at inputs
  cases inputs
  rfl

/-- Starting from a successful source execution, construct an admitted
statement with the public observation of the same source recipient. -/
theorem source_release
    (verified : check zkir impact = Bool.true)
    (laws : ConfidentialTokenMintOracles.Laws ctx) (hash : Hash) (i : Inputs)
    {outputs : EvalEnv} {next : LedgerState} {supply : Scalar}
    (history : MintHistory state i.recipient ms old)
    (room : (ms.getD []).length < 2 ^ 64 - 1)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply.val))
    (supplyBound : supply.val ≤ uint128Max)
    (success : mintEntry.run ctx i.source state = .ok (outputs, next)) :
    ∃ w groups,
      Satisfies ctx hash ConfidentialTokenMintLayout.expected w i.arguments (i.streams w) groups ∧
      readOutputs groups = some outputs ∧ Admitted state i.recipient groups ∧
      observe groups = allowed (release state i.recipient) ∧
      probe ctx state i.recipient = .ok (activity (observe groups)) := by
  have program := (checked_layout verified).1
  obtain ⟨w, groups, sat, matched, inputs, out, _⟩ :=
    ConfidentialTokenMintCompleteness.source_to_native verified program laws hash
      history room supplyCell supplyBound success
  have same : i.recipient = recipient w.native := by
    simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at verified
    obtain ⟨⟨⟨reads, _⟩, _⟩, _⟩ := verified
    rw [(ConfidentialTokenMintNativeReads.check_sound reads).1] at program
    rw [(checked_inputs reads program sat).1] at inputs
    have eq := congrArg (fun env : EvalEnv => env.lookup "recipient") (Option.some.inj inputs)
    change some (Value.bytes 32 (recipient w.native)) = some (.bytes 32 i.recipient) at eq
    exact (Value.bytes.inj (Option.some.inj eq)).2.symm
  refine ⟨w, groups, sat, out, ⟨_, _, _, _, _, _, _, _, _, _,
    verified, program, sat, matched, same⟩, ?_⟩
  rw [same]
  exact ⟨authorized verified program sat matched, probe_agrees verified program sat matched⟩

/-- A second statement for the same account and entering state with either
reset switched cannot satisfy the checked relation and the ledger reads. -/
theorem changed_guard_rejected {addr : List Nat} {other : Groups}
    (run : Admitted state addr groups)
    (changed : activity (observe groups) ≠ activity (observe other)) :
    ¬ Admitted state addr other := by
  intro second
  exact changed (congrArg activity ((two_run run second).mpr rfl))

theorem wrong_recipient_rejected {addr other : List Nat}
    (run : Admitted state addr groups) (different : addr ≠ other) :
    ¬ Admitted state other groups := by
  intro second
  exact different (congrArg Release.address ((two_run run second).mp rfl))

open ConfidentialTokenMintImpactPlan (memoMissing epochMissing Plan)

/-- Replacing the memo guard by the epoch guard is rejected even on a
ledger where both membership flags happen to agree. -/
theorem crossed_guard_rejected {plan : Plan}
    (decoded : (ArtifactBytes.parse impact).bind ConfidentialTokenMintImpactPlan.decode = .ok plan)
    (crossed : (plan.operations[33]?.bind Scheduled.guard) = some epochMissing) :
    check zkir impact ≠ Bool.true := by
  intro passed
  rw [(checked_layout passed).2] at decoded
  cases decoded
  have actual : expected.operations[33]?.bind Scheduled.guard = some memoMissing := rfl
  rw [actual] at crossed
  exact (by decide : memoMissing ≠ epochMissing) (Option.some.inj crossed)

end OpenZeppelinPort.ConfidentialTokenMintRelease
