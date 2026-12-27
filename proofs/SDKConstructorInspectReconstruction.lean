import proofs.SDKConstructorInspectOperation

/-! Recover the inspect invocation from arbitrary field tapes, two cells of
the stored widths and a candidate Impact evaluation. The two-cell layout and decoded fields
are inputs. No constructor, deployment, host codec or state authentication proof
is assumed or established. -/
namespace Noctium.SDKConstructorInspectReconstruction

open Lean Verification NativeRelation SDKConstructorInspectImpact SDKConstructorInspectVerification
open ImpactWireDecoder ImpactScheduledAgreement
open NativeState (Machine sized)
open SDKConstructorInspectRelation (groups)

private theorem mapped {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (success : xs.mapM f = some ys) (x : α) (inList : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at inList
  | cons a rest ih =>
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff] at success
    obtain ⟨v, head, vs, tail, _⟩ := success
    rcases List.mem_cons.mp inList with rfl | later
    · exact ⟨v, head⟩
    · exact ih vs tail later

/-- Derive the bound on the separate Impact operand from the fifth operation,
which reads the UInt16 observedAmount from its stored cell. -/
theorem operand_bound (plan : Json) (matched : Matches plan) (allow : _root_.Bool)
    (amount : Scalar) (spent : _root_.Bool) (ops : List NativeState.Op)
    (ran : ImpactPlanAgreement.evaluatePlan 3 context (environment allow amount spent) plan = some ops) :
    amount.val < 65536 := by
  by_cases bound : amount.val ≤ 65535
  · exact Nat.lt_succ_of_le bound
  let env := environment allow amount spent
  rw [(ImpactScheduleComparison.evaluations_eq_of_matches matched.2 3 context env
    (fun _ => none)).1] at ran
  have decoded : decodePlanOperations referencePlan = .ok schedule := by with_unfolding_all rfl
  unfold ImpactPlanAgreement.evaluatePlan at ran
  rw [decoded] at ran
  change (schedule.mapM (evaluateScheduledOperation 3 context env)).map List.flatten = some ops at ran
  obtain ⟨lists, ran, _⟩ := Option.map_eq_some_iff.mp ran
  let child := json% {"name":"observedAmount","tag":"reference"}
  let expr := json% {"tag":"cast","type":"Native","value":$(child)}
  have row : (⟨none, .popeq "bytes:2" expr⟩ : ScheduledOperation) ∈ schedule :=
    List.getElem_mem (l := schedule) (n := 4) (by decide)
  obtain ⟨_, ok⟩ := mapped _ schedule lists ran _ row
  have ref : ImpactExpressionNode.decode child = .ok (.reference "observedAmount") := by
    with_unfolding_all rfl
  have cast : ImpactExpressionNode.decode expr = .ok (.cast "Native" child) := by
    with_unfolding_all rfl
  have invalid : ImpactExpressionEvaluation.evaluate 2 context env child = none := by
    have lookup : env.lookup "observedAmount" = some (.uint 65535 amount.val) := rfl
    rw [ImpactExpressionEvaluation.evaluate_decoded 1 context env ref]
    simp [ImpactExpressionEvaluation.evaluateNode, ImpactExpressionEvaluation.evaluateReference,
      lookup, ImpactScalarPrimitives.canonical, bound]
  have failed : ImpactExpressionEvaluation.evaluate 3 context env expr = none := by
    rw [ImpactExpressionEvaluation.evaluate_decoded 2 context env cast]
    simp [ImpactExpressionEvaluation.evaluateNode, invalid]
  simp [evaluateScheduledOperation, evaluateActivityGuard, ImpactOperationAgreement.evaluateOperation,
    ImpactOperationAgreement.evaluateAligned, failed] at ok

def cells (amount spent : Scalar) : Machine :=
  ⟨[.vector [.cell (stored amount), .cell (sized 1 spent)]], []⟩

/-- The spent cell starts as one byte, without a Boolean premise. A successful
read forces zero. The original typed execution lemma then fixes the update. -/
theorem run_iff (supplied prior spent : Scalar) (after : Machine) :
    NativeState.run (operations Bool.true supplied Bool.false) (cells prior spent) = some after ↔
    supplied = prior ∧ spent = zero ∧ after = successor prior := by
  by_cases clear : spent = zero
  · subst spent
    simpa [cells, SDKConstructorInspectImpact.initial, NativeState.boolean, bit]
      using execute_iff supplied prior Bool.false after
  open NativeState in
    unfold operations cells
    rw [run_push, run_popeq, ite_eq_left rfl, run_dup,
      run_index_vector _ 0 _ (.cell (stored prior)) _ _ _ (by rfl)]
    change run (.popeq (stored supplied) :: _) ⟨.cell (stored prior) :: _, _⟩ = some after ↔ _
    rw [run_popeq]
    split
    · rw [ite_eq_right Bool.false_ne_true, run_dup,
        run_index_vector _ 1 _ (.cell (sized 1 spent)) _ _ _ (by rfl)]
      change run (.popeq _ :: _) ⟨.cell (sized 1 spent) :: _, _⟩ = some after ↔ _
      rw [run_popeq]
      simp [sized, NativeState.boolean, bit, clear]
    · simp [clear]

/-- Inputs and outcomes vary independently. The two Impact flags are
decoded Booleans. No width or length premise applies to the input streams,
return list, supplied amount or prior cell values. -/
structure Proposal where
  prior : Scalar
  spent : Scalar
  allow : _root_.Bool
  supplied : Scalar
  readSpent : _root_.Bool
  raw : InputStreams
  view : List (List Scalar)
  returns : List Scalar
  after : Machine

def RawAccepted (plan call : Json) (hash : Hash) (s : Proposal) : Prop :=
  let env := environment s.allow s.supplied s.readSpent
  ∃ ops p w,
    ImpactPlanAgreement.evaluatePlan 3 context env plan = some ops ∧
    NativeRelationJson.decode call = .ok p ∧
    CircuitSatisfies hash p s.raw w s.view ∧ NativeState.groups ops = s.view ∧
    ImpactTranscriptSchedule.evaluateSchedule 3 context env (fun _ => none) plan = some (p.skips w) ∧
    p.returns w = s.returns ∧
    NativeState.run ops (cells s.prior s.spent) = some s.after

abbrev Canonical (s : Proposal) : Prop :=
  s.prior.val < 65536 ∧ s.spent = zero ∧ s.allow = Bool.true ∧ s.supplied = s.prior ∧
  s.readSpent = Bool.false ∧ s.raw.publicValues = [one, s.prior, zero] ∧
  s.raw.privateValues = [] ∧ s.view = groups s.prior ∧ s.returns = [s.prior] ∧
  s.after = successor s.prior

variable {plan call : Json} {hash : Hash} {s : Proposal}

/-- The decoded instruction list fixes the entire tape, including its length. -/
theorem circuit_iff (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (raw : InputStreams) (view : List (List Scalar)) (returns : List Scalar) :
    (∃ p w, NativeRelationJson.decode call = .ok p ∧ CircuitSatisfies hash p raw w view ∧
      p.returns w = returns ∧ p.skips w = List.replicate 11 none) ↔
    ∃ x : Scalar, x.val < 65536 ∧ raw.publicValues = [one, x, zero] ∧
      raw.privateValues = [] ∧ view = groups x ∧ returns = [x] := by
  have dec := SDKConstructorInspectRelation.decode_checked checked
  obtain ⟨pub, priv⟩ := raw
  constructor
  · rintro ⟨p, w, parsed, sat, ret, _⟩
    rw [dec] at parsed
    cases parsed
    have shape : pub = [w "%input_allowCall", w "%input_observedAmount", w "%input_wasSpent"] :=
      sat.publicInputs.symm
    subst pub
    obtain ⟨yes, small, clear, empty, same, value, _⟩ := SDKConstructorInspectRelation.sound sat
    exact ⟨_, small, by simp [yes, clear], empty, same, ret.symm.trans value⟩
  · rintro ⟨x, bound, pubEq, privEq, rfl, rfl⟩
    change pub = _ at pubEq
    change priv = _ at privEq
    subst pub priv
    obtain ⟨w, sat⟩ := SDKConstructorInspectRelation.complete hash x bound
    obtain ⟨_, _, _, _, _, ret, skips⟩ := SDKConstructorInspectRelation.sound sat
    exact ⟨_, w, dec, sat, ret, skips⟩

theorem accepted_raw_iff (matched : Matches plan)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true) :
    RawAccepted plan call hash s ↔ Canonical s := by
  rcases s with ⟨prior, spent, allow, supplied, readSpent, raw, view, returns, after⟩
  simp only [RawAccepted, Canonical]
  constructor
  · rintro ⟨ops, p, w, evaluated, decoded, sat, same, skips, ret, ran⟩
    have bound := operand_bound plan matched allow supplied readSpent ops evaluated
    rw [evaluate plan matched allow supplied readSpent bound] at evaluated
    cases evaluated
    rw [activity plan matched] at skips
    obtain ⟨x, small, pub, priv, seen, outputEq⟩ :=
      (circuit_iff checked hash raw view returns).mp
        ⟨p, w, decoded, sat, ret, (Option.some.inj skips).symm⟩
    obtain ⟨rfl, rfl, rfl⟩ := (transcript_iff _ _ _ _).mp (same.trans seen)
    obtain ⟨rfl, rfl, rfl⟩ := (run_iff _ _ _ _).mp ran
    exact ⟨small, rfl, rfl, rfl, rfl, pub, priv, seen, outputEq, rfl⟩
  · rintro ⟨bound, rfl, rfl, same, rfl, pub, priv, rfl, rfl, rfl⟩
    subst supplied
    obtain ⟨p, w, dec, sat, ret, skips⟩ := (circuit_iff checked hash raw (groups prior) [prior]).mpr
      ⟨prior, bound, pub, priv, rfl, rfl⟩
    refine ⟨_, p, w, evaluate plan matched _ _ _ bound, dec, sat,
      (transcript_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_, ret,
      (run_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩
    rw [activity plan matched, skips]

/-- The return and the state transition are checked together with the
complete public groups. Check the two artifact predicates separately. -/
def decodeAmount (s : Proposal) : Option (Fin 65536) :=
  if h : Canonical s then some ⟨s.prior.val, h.1⟩ else none

theorem decode_iff (amount : Fin 65536) :
    decodeAmount s = some amount ↔ Canonical s ∧ s.prior = embed amount := by
  unfold decodeAmount
  split
  · rename_i h
    simp only [Option.some.injEq, and_iff_right h]
    exact ⟨fun eq => Fin.ext (congrArg (fun n : Fin 65536 => n.val) eq),
      fun eq => Fin.ext (congrArg (fun x : Scalar => x.val) eq)⟩
  · rename_i h
    simp [h]

theorem checkInputs_iff (matched : Matches plan)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true) :
    (decodeAmount s).isSome = Bool.true ↔ RawAccepted plan call hash s := by
  rw [accepted_raw_iff matched checked]
  unfold decodeAmount
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    simp [h]

/-- Recover the unique source amount and the only permitted inspection.
The original typed bridge also checks the plan's return expression against
the decoded circuit output. The entering cells need no deployment history. -/
theorem reconstruct (matched : Matches plan)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (sat : RawAccepted plan call hash s) :
    ∃ n : Fin 65536, decodeAmount s = some n ∧
      (∀ m : Fin 65536, s.prior = embed m → n = m) ∧
      s.raw.publicValues = [one, embed n, zero] ∧ s.raw.privateValues = [] ∧
      cells s.prior s.spent = SDKConstructorInspectImpact.initial (embed n) Bool.false ∧
      s.after = successor (embed n) ∧ ReturnMatches (result n) s.returns ∧
      Accepted plan call hash Bool.true n Bool.false (observed n) s.after ∧
      ∀ ctx : EvalContext, ctx.modulus = Field.modulus →
        subject.entry.run ctx (inputs Bool.true) (ledger n Bool.false) =
          .ok (result n, ledger n Bool.true) := by
  have ok := (accepted_raw_iff matched checked).mp sat
  have ⟨bound, clear, _, _, _, pub, priv, _, ret, final⟩ := ok
  let n : Fin 65536 := ⟨s.prior.val, bound⟩
  have eq : s.prior = embed n := rfl
  have typed := (accepted_iff plan call matched checked hash Bool.true n Bool.false
    (observed n) s.after).mpr ⟨rfl, rfl, rfl, final⟩
  refine ⟨n, (decode_iff n).mpr ⟨ok, eq⟩, fun m same => Fin.ext (congrArg (fun x : Scalar => x.val) same),
    pub, priv, ?_, final, ?_, typed, fun ctx modulus =>
      (soundness plan call matched checked hash ctx modulus _ _ _ _ _ typed).1⟩
  · rw [clear]
    rfl
  · rw [ret]
    exact ((native_iff plan call matched checked hash _ _ _ _ _).mp typed).2.2.2.1

end Noctium.SDKConstructorInspectReconstruction
