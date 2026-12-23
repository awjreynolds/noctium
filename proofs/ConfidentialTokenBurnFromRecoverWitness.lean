import proofs.ConfidentialTokenBurnFromRecoverCurve

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (low high)
open NativeDerivation (oh ol sh sl address)
open ConfidentialTokenBurnFrom.Relation (Holds)
open CounterSetup (Presence choose)
open CompleteWitness (Result prepare build streams)
open Randomizers (Params)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {streams : InputStreams}
  {bytes : ArtifactBytes.Bytes}

/-- Presence named by the two witnessed membership flags. The circuit alone permits a
spender flag under a missing owner. Only the ledger run rejects that combination. -/
def presence (w : Witness) : Presence :=
  if w.native EpochOwner.flag = one then
    if w.native EpochInit.flag = one then .existing else .missingSpender
  else .missingOwner

private theorem as_bit {a : Scalar} (h : a = zero ∨ a = one) : a = bit (decide (a = one)) := by
  rcases h with rfl | rfl <;> decide

private theorem copied (b : _root_.Bool) : (if bit b = one then one else zero) = bit b := by
  cases b <;> decide

private theorem inverted (b : _root_.Bool) : bit (decide (bit b = zero)) = bit (!b) := by
  cases b <;> decide

private theorem selected (b : _root_.Bool) (x : Scalar) :
    (if bit (!b) = one then x else zero) = choose b x := by
  cases b <;> simp [choose, bit, zero_ne_one]

/-- The setup wires depend only on the two flags and the bound addresses. -/
theorem setup_rows (layout : CounterSetup.Layout)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    {p : Presence} {owner : List Nat} {d : CallerWitness.Digests}
    (hi : w.native oh = scalar (high owner)) (lo : w.native ol = scalar (low owner))
    (caller : CallerWitness.Bound d w)
    (ownerFlag : w.native EpochOwner.flag = bit p.owner)
    (spenderFlag : w.native EpochInit.flag = bit p.spender) :
    CounterSetup.Bound p owner d w := by
  have rows := NativeRecord.selected sat layout.2
  rw [CounterSetup.rows, List.forall_mem_append, List.forall_mem_append] at rows
  obtain ⟨⟨_, outer⟩, inner⟩ := rows
  simp only [EpochOwner.fragment, List.map_cons, FullCircuit.lift, List.forall_mem_cons] at outer
  simp only [EpochInit.fragment, List.map_cons, FullCircuit.lift, List.forall_mem_cons] at inner
  obtain ⟨_, _, _, _, _, _, ⟨_, a0⟩, _, a1, ⟨_, a2⟩, _, ⟨_, a3⟩, ⟨_, a4⟩, _⟩ := outer
  obtain ⟨_, _, _, _, _, _, ⟨_, b0⟩, _, b1, ⟨_, b2⟩, ⟨_, b3⟩, ⟨_, b4⟩, _, ⟨_, b5⟩, ⟨_, b6⟩, _⟩ :=
    inner
  have shi := caller.wires sh _ (List.mem_cons_self ..)
  have slo := caller.wires sl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  change w.native "%v299" = if w.native EpochOwner.flag = one then one else zero at a0
  change w.native "%v300" = bit (decide (w.native EpochOwner.flag = zero)) at a1
  change w.native EpochOwner.active = w.native "%v300" at a2
  change w.native "%v302" = if w.native EpochOwner.active = one then w.native ol else zero at a3
  change w.native "%v303" = if w.native EpochOwner.active = one then w.native oh else zero at a4
  change w.native "%v304" = if w.native EpochInit.flag = one then one else zero at b0
  change w.native "%v305" = bit (decide (w.native EpochInit.flag = zero)) at b1
  change w.native EpochInit.active = w.native "%v305" at b2
  change w.native "%v307" = if w.native EpochInit.active = one then w.native ol else zero at b3
  change w.native "%v308" = if w.native EpochInit.active = one then w.native oh else zero at b4
  change w.native "%v309" = if w.native EpochInit.active = one then w.native sl else zero at b5
  change w.native "%v310" = if w.native EpochInit.active = one then w.native sh else zero at b6
  rw [ownerFlag, copied] at a0
  rw [ownerFlag, inverted] at a1
  rw [a1] at a2
  rw [a2, selected, lo] at a3
  rw [a2, selected, hi] at a4
  rw [spenderFlag, copied] at b0
  rw [spenderFlag, inverted] at b1
  rw [b1] at b2
  rw [b2, selected, lo] at b3
  rw [b2, selected, hi] at b4
  rw [b2, selected, slo] at b5
  rw [b2, selected, shi] at b6
  simp only [CounterSetup.Bound, CounterSetup.fields, List.forall_mem_cons, List.not_mem_nil,
    false_implies]
  exact ⟨hi, lo, ownerFlag, a0, a1, a2, a3, a4, spenderFlag, b0, b1, b2, b3, b4, b5, b6,
    fun _ => trivial⟩

theorem flags_boolean (layout : CounterSetup.Layout)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) :
    (w.native EpochOwner.flag = zero ∨ w.native EpochOwner.flag = one) ∧
    (w.native EpochInit.flag = zero ∨ w.native EpochInit.flag = one) := by
  have rows := NativeRecord.selected sat layout.2
  rw [CounterSetup.rows, List.forall_mem_append, List.forall_mem_append] at rows
  exact ⟨rows.1.2 (.shared (.scalar (.boolean (.reference EpochOwner.flag))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    rows.2 (.shared (.scalar (.boolean (.reference EpochInit.flag))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

/-- The flags name a presence unless the spender flag lacks an owner. -/
theorem presence_flags (layout : CounterSetup.Layout)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (nested : w.native EpochInit.flag = one → w.native EpochOwner.flag = one) :
    w.native EpochOwner.flag = bit (presence w).owner ∧
    w.native EpochInit.flag = bit (presence w).spender := by
  obtain ⟨a, b⟩ := flags_boolean layout sat
  unfold presence
  rcases a with a | a <;> rcases b with b | b
  · simp only [a, b]; decide
  · exact absurd (a.symm.trans (nested b)) zero_ne_one
  · simp only [a, b]; decide
  · simp only [a, b]; decide

def result (w : Witness) : Result := ⟨hashes w, curve w, memo w⟩

private theorem kept {α : Type} {f : String → α} {xs : List (String × α)}
    (h : ∀ pair ∈ xs, f pair.1 = pair.2) :
    (fun n => (xs.lookup n).getD (f n)) = f := by
  funext n
  cases found : xs.lookup n with
  | none => rfl
  | some v =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact (h (n,v) (by rw [eq]; simp)).symm

private theorem same {base : Witness} {native : Assignment} {exponent : String → _}
    {digest : String → List Nat} (a : ∀ n, native n = base.native n)
    (b : ∀ n, exponent n = base.exponent n) (c : ∀ n, digest n = base.digest n) :
    ({base with native, exponent, digest} : Witness) = base := by
  obtain rfl : native = base.native := funext a
  obtain rfl : exponent = base.exponent := funext b
  obtain rfl : digest = base.digest := funext c
  rfl

variable {a : Params}

/-- Installing every recovered value leaves an accepted witness unchanged. -/
theorem before_private (b : Randomizers.Assigned a w)
    (sp : Randomizers.Bound w 221 (hashes w).spender)
    (ow : Randomizers.Bound w 225 (hashes w).owner)
    (me : Randomizers.Bound w 229 (hashes w).memo)
    (c : CurveWitness.Bound a (curve w) (memo w) w) :
    CurveCircuit.beforePrivate a (hashes w) (curve w) (memo w) w = w := by
  have step0 : CurveWitness.install a (curve w) (memo w) w = w := by
    unfold CurveWitness.install
    rw [kept c.fields, kept c.coords]
    refine same (fun _ => rfl) (fun n => ?_) (fun n => ?_)
    · split
      · exact c.old.symm
      · exact c.amount.symm
      · exact c.next.symm
      · rfl
    · split <;> rfl
  have step1 : Randomizers.install (hashes w) w = w := by
    refine same (fun n => ?_) (fun n => ?_) (fun n => ?_) <;> split
    all_goals first
      | rfl
      | exact sp.lo.symm | exact sp.hi.symm | exact sp.scalarAt.symm
      | exact ow.lo.symm | exact ow.hi.symm | exact ow.scalarAt.symm
      | exact me.lo.symm | exact me.hi.symm | exact me.scalarAt.symm
  have step2 : RecordInputs.install a.record w = w := by
    unfold RecordInputs.install
    rw [kept b.record.native, kept b.record.pointsAt]
  have step3 : CounterSetup.install a.presence a.owner a.digests w = w := by
    unfold CounterSetup.install
    rw [kept b.setup]
  have step4 : EpochWitness.install a.req a.seen w = w := by
    refine same (fun n => ?_) (fun _ => rfl) (fun n => ?_)
    · repeat' split
      all_goals first
        | rfl
        | subst n; first
          | exact b.epoch.requestAt.symm | exact b.epoch.actualAt.symm | exact b.epoch.flag.symm
          | exact b.epoch.low.symm | exact b.epoch.high.symm
    · split
      · subst n; exact b.epoch.digest.symm
      · rfl
  have step5 : CallerWitness.install a.digests w = w := by
    refine same (fun n => ?_) (fun n => ?_) (fun n => ?_)
    · exact congrFun (kept fun pair mem => b.caller.wires _ _ mem) n
    · split
      · subst n; exact b.caller.exponent.symm
      · rfl
    · repeat' split
      · subst n; exact b.caller.caller.symm
      · subst n; exact b.caller.opening.symm
      · rfl
  have step6 : DebitWitness.arithmetic a.input a.supply w = w := by
    refine same (fun n => ?_) (fun _ => rfl) (fun _ => rfl)
    repeat' split
    · subst n; rw [← b.debit.supplyAt]; exact canon _
    · subst n; exact b.debit.negated.symm
    · subst n; exact b.debit.supplyResult.symm
    · subst n; exact b.debit.balanceResult.symm
    · rfl
  unfold CurveCircuit.beforePrivate
  simp only [step0, step1, step2, step3, step4, step5, step6]

/-- What circuit satisfaction alone fixes. Presence is absent because the
membership flags are free witness inputs until the plan reads the ledger. -/
structure Recovered (ctx : EvalContext) (w : Witness) (streams : InputStreams)
    (i : PrivateInputs.Inputs) (s : DebitWitness.Amount) (req : EpochWitness.Epoch) : Prop where
  privateAt : PrivateInputs.Bound i w
  identity : i.identity.toList.map UInt8.toNat = NativeBytes.identity.bytes w
  opening : i.opening.toList.map UInt8.toNat = NativeBytes.secret.bytes w
  randomness : i.randomness.toList.map UInt8.toNat = NativeBytes.seed.bytes w
  funds : i.amount.val ≤ i.balance.val
  supply : i.amount.val ≤ s.val
  epoch : EpochWitness.Bound req req w
  caller : CallerWitness.Ready ctx i (digests w)
  spender : (digests w).caller = address w sh sl
  owner : ValidDigest (address w oh ol)
  ownerHigh : w.native oh = scalar (high (address w oh ol))
  ownerLow : w.native ol = scalar (low (address w oh ol))
  points : RecordInputs.Ready ctx (digests w) (record w)
  prior : Prior ctx w i s
  hashed : ∀ p, Randomizers.resolve ctx (args w i s req p) = .ok (hashes w)
  digests : Randomizers.Valid (hashes w)
  curveReady : ∀ p, CurveWitness.Ready ctx (args w i s req p) (hashes w) (curve w) (memo w)
  curveAt : ∀ p, CurveWitness.Bound (args w i s req p) (curve w) (memo w) w
  publicAt : streams.publicValues = Streams.publicNames.map w.native
  privateTape : streams.privateValues = PrivateTape.tape i

/-- Any accepted witness of the emitted circuit carries typed source inputs. -/
theorem recover (checked : CurveCircuit.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams) :
    ∃ i s req, Recovered ctx w streams i s req := by
  obtain ⟨_, random, curveLayout⟩ := CurveCircuit.check_sound checked
  obtain ⟨_, recordCheck, randomLayout⟩ := Randomizers.check_sound random
  obtain ⟨_, setup, recordLayout⟩ := RecordCircuit.check_sound recordCheck
  obtain ⟨_, epochCheck, _⟩ := CounterSetup.check_sound setup
  obtain ⟨_, callerCheck, _⟩ := EpochWitness.check_sound epochCheck
  obtain ⟨_, debitCheck, _, _⟩ := CallerWitness.check_sound callerCheck
  have tape := (DebitWitness.check_sound debitCheck).2.1
  obtain ⟨_, program, _⟩ := PrivateTape.check_sound tape
  have full := program.2.2.1.1.1
  have nativeBytes := program.2.2.1.2.2
  have derivation := program.2.2.2
  obtain ⟨i, privateAt, identity, opening, seed⟩ := private_inputs tape sat
  obtain ⟨s, debit, funds, supply⟩ := debit_rows debitCheck sat privateAt
  obtain ⟨callerAt, caller⟩ := caller_rows callerCheck sat identity opening
  obtain ⟨req, epoch⟩ := epoch_rows epochCheck sat
  obtain ⟨owner, ownerHigh, ownerLow⟩ := owner_valid sat derivation
  obtain ⟨recordAt, points⟩ := record_rows recordLayout sat _ callerAt
  have spender : (digests w).caller = address w sh sl := by
    have h := caller.identityHash
    rw [identity, NativeDerivation.caller nativeBytes derivation sat] at h
    exact (Except.ok.inj h).symm
  have random (p : Presence) := random_rows (s := s) (p := p) randomLayout nativeBytes
    derivation sat seed spender epoch
  obtain ⟨_, digests, sp, ow, me⟩ := random .existing
  have prior : Prior ctx w i s := ⟨debit, callerAt, recordAt, sp, ow, me⟩
  have curve (p : Presence) := curve_rows (req := req) (p := p) curveLayout sat prior
  refine ⟨i, s, req, privateAt, identity, opening, seed, funds, supply, epoch, caller, spender,
    owner, ownerHigh, ownerLow, points, prior, fun p => (random p).1, digests,
    fun p => (curve p).1, fun p => (curve p).2, ?_, ?_⟩
  · rw [← full.2.1]; exact sat.publicInputs
  · rw [← PrivateTape.private_order (PrivateTape.assigned privateAt), ← full.2.2.1]
    exact sat.privateInputs

variable {i : PrivateInputs.Inputs} {s : DebitWitness.Amount} {req : EpochWitness.Epoch}

/-- The deterministic constructor recomputes an accepted witness and its tapes
from the recovered arguments. No other satisfying assignment exists for them. -/
theorem unique (checked : CurveCircuit.check bytes = Bool.true)
    (sat : FullCircuit.Satisfies ctx hash NativeProgram.expected w streams)
    (r : Recovered ctx w streams i s req)
    (nested : w.native EpochInit.flag = one → w.native EpochOwner.flag = one) :
    let a := args w i s req (presence w)
    prepare ctx a = some (result w) ∧ build a (result w) w = w ∧
      CompleteWitness.streams a (result w) w = streams := by
  obtain ⟨_, random, _⟩ := CurveCircuit.check_sound checked
  obtain ⟨_, recordCheck, _⟩ := Randomizers.check_sound random
  obtain ⟨_, setup, _⟩ := RecordCircuit.check_sound recordCheck
  obtain ⟨_, _, layout⟩ := CounterSetup.check_sound setup
  obtain ⟨outer, inner⟩ := presence_flags layout sat nested
  let a := args w i s req (presence w)
  have b : Randomizers.Assigned a w := ⟨PrivateTape.assigned r.privateAt, r.prior.debit,
    r.prior.caller, r.epoch,
    setup_rows layout sat r.ownerHigh r.ownerLow r.prior.caller outer inner, r.prior.record⟩
  have before := before_private b r.prior.spender r.prior.owner r.prior.memo (r.curveAt _)
  refine ⟨?_, ?_, ?_⟩
  · have ready := r.curveReady (presence w)
    simp only [prepare, r.hashed, ready.computed, ready.hashed, Except.toOption, bind,
      Option.bind_some]
    rw [ite_eq_left]
    · rfl
    · simp only [Bool.and_eq_true, CompleteWitness.digest_iff]
      exact ⟨⟨⟨⟨⟨r.digests.spender, r.digests.owner⟩, r.digests.memo⟩, ready.validated⟩,
        ready.first⟩, ready.mask⟩
  · change PrivateInputs.install i
      (CurveCircuit.beforePrivate a (hashes w) (curve w) (memo w) w) = w
    rw [before]
    unfold PrivateInputs.install
    rw [kept fun pair mem => r.privateAt _ _ mem]
  · change (⟨Streams.publicNames.map
      (CurveCircuit.beforePrivate a (hashes w) (curve w) (memo w) w).native,
        PrivateTape.tape i⟩ : InputStreams) = streams
    rw [before, ← r.publicAt, ← r.privateTape]

end OpenZeppelinPort.ConfidentialTokenBurnFrom.Recover
