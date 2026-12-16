import proofs.ConfidentialTokenBurnFromCurveWitness

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.CurveCircuit

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint preimage)
open ConfidentialTokenMintCreditCompleteness (low high)
open ConfidentialTokenMintSeedCompleteness (unpack digest_preimage)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open Randomizers (Params Hashes)
open CurveWitness (Curve Memo Bound Ready remaining)

variable {ctx : EvalContext} {a : Params} {h : Hashes} {c : Curve} {m : Memo} {w : Witness}

def operations : List Step :=
  [.shared (.pointMul "%v3" "%v141" "%v147"),
   .pointNeg "%v147" "%v148",
   .shared (.pointAdd "%v6" "%v148" "%v149"),
   .shared (.mulGenerator "%v150" "%v151"),
   .shared (.mulGenerator "%v156" "%v157"),
   .shared (.mulGenerator "%v224" "%v233"),
   .pointNeg "%v233" "%v234",
   .shared (.pointAdd "%v3" "%v234" "%v235"),
   .shared (.pointMul "%v142" "%v224" "%v236"),
   .shared (.pointAdd "%v157" "%v236" "%v237"),
   .pointNeg "%v237" "%v238",
   .shared (.pointAdd "%v6" "%v238" "%v239"),
   .shared (.mulGenerator "%v228" "%v240"),
   .pointNeg "%v240" "%v241",
   .shared (.pointAdd "%v9" "%v241" "%v242"),
   .shared (.pointMul "%v0" "%v228" "%v243"),
   .shared (.pointAdd "%v157" "%v243" "%v244"),
   .pointNeg "%v244" "%v245",
   .shared (.pointAdd "%v12" "%v245" "%v246"),
   .shared (.mulGenerator "%v232" "%v247"),
   .shared (.pointMul "%v0" "%v232" "%v248"),
   .shared (.pointMul "%v235" "%v141" "%v257"),
   .pointNeg "%v257" "%v258",
   .shared (.pointAdd "%v239" "%v258" "%v259"),
   .shared (.mulGenerator "%v260" "%v261")]

structure Inputs (a : Params) (h : Hashes) (w : Witness) : Prop where
  prior : Randomizers.Assigned a w
  spender : Randomizers.Bound w 221 h.spender
  owner : Randomizers.Bound w 225 h.owner
  memo : Randomizers.Bound w 229 h.memo

set_option maxHeartbeats 1000000 in
theorem operations_hold (ready : Randomizers.Ready ctx a) (inputs : Inputs a h w)
    (ok : Ready ctx a h c m) (b : Bound a c m w) (hash : Hash) :
    ∀ row ∈ operations, Relation.Holds ctx hash w row := by
  have run := CurveWitness.calls ok.computed
  have valid := (CurveWitness.validated ok.validated).1
  have pts := b.coords
  have old := inputs.prior.record.pointsAt
  simp only [CurveWitness.points, RecordInputs.points, List.forall_mem_cons] at pts valid old
  obtain ⟨v147,v148,v149,v151,v157,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v257,v258,v259,v261,_⟩ := valid
  have sp : w.exponent "%v224" = _ := inputs.spender.scalarAt
  have ow : w.exponent "%v228" = _ := inputs.owner.scalarAt
  have me : w.exponent "%v232" = _ := inputs.memo.scalarAt
  simp only [operations, List.forall_mem_cons, List.not_mem_nil, false_implies,
    Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, pts, old, b.old, b.next, b.amount,
    inputs.prior.caller.exponent, sp, ow, me]
  exact ⟨⟨ready.record.s1.2, run.oldShared, v147⟩,
    ⟨v147, run.oldInverse, v148⟩,
    ⟨ready.record.s2.2, v148, run.oldPlain, v149⟩,
    ⟨run.oldAmount, v151⟩,
    ⟨run.amount, v157⟩,
    ⟨run.spenderMask, v233⟩,
    ⟨v233, run.spenderInverse, v234⟩,
    ⟨ready.record.s1.2, v234, run.spenderFirst, v235⟩,
    ⟨ready.record.valid, run.spenderShared, v236⟩,
    ⟨v157, v236, run.spenderMasked, v237⟩,
    ⟨v237, run.spenderNegative, v238⟩,
    ⟨ready.record.s2.2, v238, run.spenderSecond, v239⟩,
    ⟨run.ownerMask, v240⟩,
    ⟨v240, run.ownerInverse, v241⟩,
    ⟨ready.record.o1.2, v241, run.ownerFirst, v242⟩,
    ⟨ready.record.ownerKey.2, run.ownerShared, v243⟩,
    ⟨v157, v243, run.ownerMasked, v244⟩,
    ⟨v244, run.ownerNegative, v245⟩,
    ⟨ready.record.o2.2, v245, run.ownerSecond, v246⟩,
    ⟨run.ephemeral, v247⟩,
    ⟨ready.record.ownerKey.2, run.shared, v248⟩,
    ⟨v235, run.nextShared, v257⟩,
    ⟨v257, run.nextInverse, v258⟩,
    ⟨v239, v258, run.nextPlain, v259⟩,
    ⟨run.nextAmount, v261⟩, fun _ => trivial⟩

def amounts : List Step :=
  [.shared (.scalarFromNative (.reference NativeEscrow.balance) "%v150"),
   .shared (.scalarFromNative (.reference NativeSupply.debit) "%v156"),
   .shared (.scalarFromNative (.reference NativeEscrow.remainder) "%v260")]

theorem rest (inputs : Inputs a h w) :
    (w.native NativeEscrow.remainder).val = remaining a := by
  rw [inputs.prior.debit.balanceResult, scalar_no_wrap _
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.input.balance.isLt) (by decide))]
  rfl

theorem amounts_hold (inputs : Inputs a h w) (b : Bound a c m w) (hash : Hash) :
    ∀ row ∈ amounts, Relation.Holds ctx hash w row := by
  simp only [amounts, List.forall_mem_cons, List.not_mem_nil, false_implies,
    Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, Operand.read, b.old, b.amount,
    b.next, inputs.prior.debit.balanceAt, inputs.prior.debit.amountAt, rest inputs]
  exact ⟨rfl,rfl,rfl, fun _ => trivial⟩

def comparisons : List Step :=
  [.pointTest "%v149" "%v151" "%v152",
   .shared (.scalar (.testEq (.reference "%v152") (.immediate one) "%v153")),
   .shared (.scalar (.assert (.reference "%v153"))),
   .pointTest "%v259" "%v261" "%v262",
   .shared (.scalar (.testEq (.reference "%v262") (.immediate one) "%v263")),
   .shared (.scalar (.assert (.reference "%v263")))]

theorem comparisons_hold (ok : Ready ctx a h c m) (b : Bound a c m w) (hash : Hash) :
    ∀ row ∈ comparisons, Relation.Holds ctx hash w row := by
  obtain ⟨valid,oldEq,nextEq⟩ := CurveWitness.validated ok.validated
  have pts := b.coords
  have fields := b.fields
  simp only [CurveWitness.points, CurveWitness.values, List.forall_mem_cons] at valid pts fields
  obtain ⟨v147,v148,v149,v151,v157,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v257,v258,v259,v261,_⟩ := valid
  simp [comparisons, Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read, pts, fields, oldEq, nextEq, v151, v261, bit, Ne.symm zero_ne_one]

def coordinates : List Step :=
  [.shared (.intoCoordinates "%v248" "%v249" "%v250"),
   .shared (.intoCoordinates "%v235" "%v266" "%v267"),
   .shared (.intoCoordinates "%v239" "%v268" "%v269"),
   .shared (.intoCoordinates "%v242" "%v270" "%v271"),
   .shared (.intoCoordinates "%v246" "%v272" "%v273"),
   .shared (.intoCoordinates "%v247" "%v274" "%v275")]

private theorem coord (p : Nat × Nat) (ok : ValidPoint ctx p) :
    ValidPoint ctx p ∧ ((scalar p.1).val, (scalar p.2).val) = p :=
  ⟨ok, by rw [scalar_no_wrap _ ok.1, scalar_no_wrap _ ok.2.1]⟩

theorem coordinates_hold (ok : Ready ctx a h c m) (b : Bound a c m w) (hash : Hash) :
    ∀ row ∈ coordinates, Relation.Holds ctx hash w row := by
  obtain ⟨valid,oldEq,nextEq⟩ := CurveWitness.validated ok.validated
  have pts := b.coords
  have fields := b.fields
  simp only [CurveWitness.points, CurveWitness.values, List.forall_mem_cons] at valid pts fields
  obtain ⟨v147,v148,v149,v151,v157,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v257,v258,v259,v261,_⟩ := valid
  simp only [coordinates, List.forall_mem_cons, List.not_mem_nil, false_implies,
    Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, pts, fields]
  exact ⟨coord _ v248, coord _ v235, coord _ v239, coord _ v242, coord _ v246,
    coord _ v247, fun _ => trivial⟩

def messages : List Step :=
  NativeMemo.rows.drop 3 ++
    [.shared (.scalar (.add (.reference NativeEscrow.remainder) (.reference NativeEscrow.mask) "%v276"))]

open ConfidentialTokenMintSupply.MintTrace (bind_ok)

theorem messages_hold (inputs : Inputs a h w) (ok : Ready ctx a h c m)
    (b : Bound a c m w) (hash : Hash) :
    ∀ row ∈ messages, Relation.Holds ctx hash w row := by
  have hashed := ok.hashed
  unfold CurveWitness.memo at hashed
  obtain ⟨_, h1, hashed⟩ := bind_ok hashed
  obtain ⟨_, h2, hashed⟩ := bind_ok hashed
  cases Except.ok.inj hashed
  obtain ⟨valid,oldEq,nextEq⟩ := CurveWitness.validated ok.validated
  have fields := b.fields
  simp only [CurveWitness.points, CurveWitness.values, List.forall_mem_cons] at valid fields
  obtain ⟨v147,v148,v149,v151,v157,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v257,v258,v259,v261,_⟩ := valid
  simp only [messages, NativeMemo.rows, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, Relation.Holds,
    ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, NativeEscrow.mask, List.map_cons,
    List.map_nil, Operand.read, b.first, b.mask, fields, rest inputs]
  refine ⟨⟨_, ?_, h1, ok.first⟩, ⟨ok.first, unpack ok.first⟩,
    ⟨_, ?_, h2, ok.mask⟩, ⟨ok.mask, unpack ok.mask⟩, ?_, fun _ => trivial⟩
  · simp [preimage, ConfidentialTokenMintNativeMemo.pointBytes,
      scalar_no_wrap _ v248.1, scalar_no_wrap _ v248.2.1]
  · exact ConfidentialTokenMintNativeSeed.prepend_atom (digest_preimage ok.first)
      (show preimage [.bytes32] [zero,NativeMemo.tag] = some NativeMemo.domain from rfl)
  · have small := (ConfidentialTokenMintInputCompleteness.packed ok.mask).1
    rw [low, scalar_no_wrap _ (Nat.lt_trans small (by decide))]

def indices :=
  [368,369,370,372,380] ++ List.range' 452 16 ++ [473,474,475,477] ++
    [371,379,476,373,374,375,478,479,480,468,482,483,484,485,486,469,470,471,472,487]

def covered := Randomizers.covered ++ indices

abbrev Layout :=
  (∀ n ∈ CurveWitness.names, n ∉ PrivateInputs.nativeNames) ∧
  FullCircuit.pick NativeProgram.expected indices =
    operations ++ amounts ++ comparisons ++ coordinates ++ messages ∧
  (∀ i ∈ List.range NativeProgram.expected.length, i ∈ covered)

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  Randomizers.check bytes && decide Layout

variable {bytes : ArtifactBytes.Bytes}

theorem check_sound (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    Randomizers.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matched⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(Randomizers.check_sound part).1, part, of_decide_eq_true matched⟩

private theorem included {rows : List Step} {idx : List Nat}
    (allRows : ∀ i ∈ List.range rows.length, i ∈ idx)
    {row : Step} (mem : row ∈ rows) : row ∈ FullCircuit.pick rows idx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  exact List.mem_filterMap.mpr ⟨i, allRows i (List.mem_range.mpr hi),
    List.getElem?_eq_getElem hi⟩

theorem constraints_iff (checked : check bytes = Bool.true) (ready : Randomizers.Ready ctx a)
    (resolved : Randomizers.resolve ctx a = .ok h) (valid : Randomizers.Valid h)
    (ok : Ready ctx a h c m) (base : Witness) (hash : Hash) :
    let builtW := CurveWitness.build a h c m base
    (∀ row ∈ NativeProgram.expected, Relation.Holds ctx hash builtW row) ↔ Randomizers.Fits a := by
  obtain ⟨_, previous, separate, matched, allRows⟩ := check_sound checked
  let inner := CurveWitness.install a c m base
  have old := Randomizers.construct_iff previous ready resolved valid inner hash
  obtain ⟨_, record, disjoint, _⟩ := Randomizers.check_sound previous
  obtain ⟨sp, ow, me⟩ := Randomizers.built a h inner disjoint
  have inputs : Inputs a h (CurveWitness.build a h c m base) :=
    ⟨Randomizers.assigned record a (Randomizers.install h inner), sp, ow, me⟩
  have b := CurveWitness.built a h c m base separate
  intro builtW
  constructor
  · intro holds
    apply old.mp
    intro row mem
    obtain ⟨_, _, found⟩ := List.mem_filterMap.mp mem
    exact holds row (List.mem_of_getElem? found)
  · intro fits
    have enough : ∀ row ∈ FullCircuit.pick NativeProgram.expected covered,
        Relation.Holds ctx hash builtW row := by
      rw [covered, FullCircuit.pick, List.filterMap_append, List.forall_mem_append]
      refine ⟨old.mpr fits, ?_⟩
      change ∀ row ∈ FullCircuit.pick NativeProgram.expected indices, _
      rw [matched, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
        List.forall_mem_append]
      exact ⟨⟨⟨⟨operations_hold ready inputs ok b hash, amounts_hold inputs b hash⟩,
        comparisons_hold ok b hash⟩, coordinates_hold ok b hash⟩, messages_hold inputs ok b hash⟩
    intro row mem
    exact enough row (included allRows mem)

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong curve slice"
  -- PrivateTape and DebitWitness both check rows 8 and 9.
  unless covered.eraseDups.length == 669 && covered.length == 671 do
    throw <| IO.userError "unexpected burnFrom coverage"

theorem tape_checked (checked : check bytes = Bool.true) : PrivateTape.check bytes = Bool.true := by
  have random := (check_sound checked).2.1
  have record := (Randomizers.check_sound random).2.1
  have setup := (RecordCircuit.check_sound record).2.1
  have epoch := (CounterSetup.check_sound setup).2.1
  have caller := (EpochWitness.check_sound epoch).2.1
  have debit := (CallerWitness.check_sound caller).2.1
  exact (DebitWitness.check_sound debit).2.1

def beforePrivate (a : Params) (h : Hashes) (c : Curve) (m : Memo) (base : Witness) :=
  let r := RecordInputs.install a.record (Randomizers.install h (CurveWitness.install a c m base))
  let p := CounterSetup.install a.presence a.owner a.digests r
  let e := EpochWitness.install a.req a.seen p
  DebitWitness.arithmetic a.input a.supply (CallerWitness.install a.digests e)

def streams (a : Params) (h : Hashes) (c : Curve) (m : Memo) (base : Witness) :=
  PrivateTape.streams a.input (beforePrivate a h c m base)

/-- Conditional completeness for the decoded circuit. The oracle calls must
succeed with valid outputs, including both spender balance openings. -/
theorem construct_iff (checked : check bytes = Bool.true) (modulus : ctx.modulus = Field.modulus)
    (ready : Randomizers.Ready ctx a) (resolved : Randomizers.resolve ctx a = .ok h)
    (valid : Randomizers.Valid h) (ok : Ready ctx a h c m) (base : Witness) (hash : Hash) :
    FullCircuit.Satisfies ctx hash NativeProgram.expected (CurveWitness.build a h c m base)
      (streams a h c m base) ↔ Randomizers.Fits a := by
  have iffRows := constraints_iff checked ready resolved valid ok base hash
  refine ⟨fun sat => iffRows.mp sat.constraints, fun fits => ?_⟩
  have tape := tape_checked checked
  have layout : FullCircuit.Layout NativeProgram.expected :=
    (PrivateTape.check_sound tape).2.1.2.2.1.1.1
  have bound := (PrivateTape.construct tape a.input (beforePrivate a h c m base) ctx hash).1
  refine ⟨modulus, iffRows.mpr fits, ?_, ?_⟩
  · rw [layout.2.1]; exact bound.publicInputs
  · rw [layout.2.2.1]; exact bound.privateInputs

theorem reject_opening (bad : c.oldPlain ≠ c.oldAmount ∨ c.nextPlain ≠ c.nextAmount) :
    CurveWitness.validate ctx c = Bool.false := by
  cases eq : CurveWitness.validate ctx c with
  | «false» => rfl
  | «true» =>
    obtain ⟨_, old, next⟩ := CurveWitness.validated eq
    exact False.elim (bad.elim (· old) (· next))

end OpenZeppelinPort.ConfidentialTokenBurnFrom.CurveCircuit
