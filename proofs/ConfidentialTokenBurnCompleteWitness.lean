import proofs.ConfidentialTokenBurnRecordWitness
import proofs.ConfidentialTokenBurnDigestWitness
import proofs.ConfidentialTokenBurnCallerWitness
import proofs.ConfidentialTokenBurnFromCallerBinding

namespace OpenZeppelinPort.ConfidentialTokenBurn.CompleteWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open ConfidentialTokenMintCreditCompleteness (high low maskScalar)
open ConfidentialTokenBurnFrom.NativeEscrow (KeyAgreement)
open ConfidentialTokenBurnFrom.FullCircuit (pick Satisfies)
open CurveWitness (Curve key)
open PrivateTape (Inputs)
open Reads (Values)
open DebitWitness (Amount)
open NativeProgram (expected)

variable {i : Inputs} {s : Amount} {v : Values} {addr : List Nat} {c : Curve}
  {ctx : EvalContext} {w : Witness}

theorem account (a : CallerWitness.Bound addr w) (valid : ValidDigest addr) :
    KeyAgreement w.native "accountId" addr ∧
    (w.native "%input__noctium_bytes32_accountId_high").val < 2^8 ∧
    (w.native "%input__noctium_bytes32_accountId_low31").val < 2^248 := by
  have hi := a.wires "%input__noctium_bytes32_accountId_high" (scalar (high addr))
    (by simp [CallerWitness.values])
  have lo := a.wires "%input__noctium_bytes32_accountId_low31" (scalar (low addr))
    (by simp [CallerWitness.values])
  obtain ⟨l,h,_⟩ := ConfidentialTokenMintInputCompleteness.packed valid
  refine ⟨?_, ?_, ?_⟩
  · rw [KeyAgreement, ConfidentialTokenBurnFrom.CallerBinding.high_eq valid]
    exact ⟨hi,lo⟩
  · rw [hi, high, scalar_no_wrap _ (Nat.lt_trans h (by decide))]
    exact h
  · rw [lo, low, scalar_no_wrap _ (Nat.lt_trans l (by decide))]
    exact l

def streams (i : Inputs) (s : Amount) (addr : List Nat) (v : Values) : InputStreams :=
  ⟨ReadCircuit.publicTape addr v (scalar s.val), PrivateTape.tape i⟩

theorem ordered {hash : Hash} (layout : Circuit.Layout expected)
    (p : Circuit.privateNames.map w.native = PrivateTape.tape i)
    (b : ReadWitness.Bound v w) (a : DebitWitness.Bound i s w)
    (keyEq : KeyAgreement w.native "accountId" addr) :
    Satisfies ctx hash expected w (streams i s addr v) ↔
      ctx.modulus = Field.modulus ∧
      ∀ row ∈ expected, ConfidentialTokenBurnFrom.Relation.Holds ctx hash w row := by
  constructor
  · exact fun sat => ⟨sat.modulus, sat.constraints⟩
  · rintro ⟨modulus, sat⟩
    refine ⟨modulus, sat, ?_, ?_⟩
    · have supply : w.native "%input_oldSupply" = scalar s.val :=
        Fin.ext (a.supplyAt.trans (scalar_no_wrap _ (Nat.lt_trans s.isLt (by decide))).symm)
      rw [layout.2.1, ReadWitness.public_order b keyEq, supply]
      rfl
    · rw [layout.2.2.1, p]
      rfl


open DigestWitness (Hashes)

def build (i : Inputs) (s : Amount) (addr : List Nat) (h : Hashes) (v : Values)
    (c : Curve) (base : Witness) :=
  CallerWitness.build i s addr (DigestWitness.install h
    (RecordWitness.install i v (maskScalar h.seed) c base))

def readNames := ["%input_balanceC1X", "%input_balanceC1Y", "%input_balanceC2X", "%input_balanceC2Y",
  "%input_isInitialized", "%input_registered", "%input_senderKey_x", "%input_senderKey_y",
  "%input_oldBalance_c1x", "%input_oldBalance_c1y", "%input_oldBalance_c2x", "%input_oldBalance_c2y",
  "%v237", "%v238", "%v243", "%v244",
  "%v245", "%v246", "%v247", "%v248",
  "%v249", "%v250", "%v251"]

def curveNames := ["%v1", "%v2", "%v4", "%v5",
  "%v233", "%v234", "%v235", "%v236",
  "%v239", "%v240", "%v241", "%v242"]

def guardNames := ["%v7", "%v8", "%v221", "%v222",
  "%v223", "%v224", "%v225", "%v226",
  "%v227"]


abbrev Separate :=
  (∀ n ∈ readNames, n ∉ PrivateTape.nativeNames) ∧
  (∀ n ∈ curveNames, n ∉ PrivateTape.nativeNames) ∧
  (∀ n ∈ guardNames, n ∉ PrivateTape.nativeNames)

set_option maxHeartbeats 3000000 in
theorem record (sep : Separate) (i : Inputs) (s : Amount) (addr : List Nat)
    (h : Hashes) (v : Values) (c : Curve) (base : Witness) :
    RecordWitness.Bound i v (maskScalar h.seed) c (build i s addr h v c base) := by
  let inner := GuardWitness.install (key v) (maskScalar h.seed) base
  refine ⟨?_, ⟨?_, (CurveWitness.installed i v c inner).points, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl⟩⟩
  · intro n x mem
    have inside : n ∈ readNames :=
      (show n ∈ (ReadWitness.values v).map Prod.fst from List.mem_map.mpr ⟨(n,x),mem,rfl⟩)
    unfold build CallerWitness.build DebitWitness.build
    rw [PrivateTape.frame (sep.1 n inside)]
    simp only [ReadWitness.values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;>
      obtain ⟨rfl,rfl⟩ := e <;> rfl
  · intro n x mem
    have inside : n ∈ curveNames :=
      (show n ∈ (CurveWitness.values v c).map Prod.fst from List.mem_map.mpr ⟨(n,x),mem,rfl⟩)
    unfold build CallerWitness.build DebitWitness.build
    rw [PrivateTape.frame (sep.2.1 n inside)]
    simp only [CurveWitness.values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e|e|e|e <;>
      obtain ⟨rfl,rfl⟩ := e <;> rfl
  · intro n x mem
    have inside : n ∈ guardNames :=
      (show n ∈ (GuardWitness.values (maskScalar h.seed)).map Prod.fst from List.mem_map.mpr ⟨(n,x),mem,rfl⟩)
    unfold build CallerWitness.build DebitWitness.build
    rw [PrivateTape.frame (sep.2.2 n inside)]
    simp only [GuardWitness.values, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e|e <;>
      obtain ⟨rfl,rfl⟩ := e <;> rfl

def hashes := List.range' 338 3 ++ List.range' 407 3
def covered := CallerWitness.covered ++ hashes ++ RecordWitness.indices

abbrev Layout := Separate ∧ RecordWitness.Layout ∧
  pick expected hashes = Derivation.secretRows ++ Derivation.seedRows ∧
  (∀ j ∈ List.range expected.length, j ∈ covered)

def check (bytes : ArtifactBytes.Bytes) :=
  CallerWitness.check bytes && decide Layout

theorem program {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    NativeProgram.check bytes = Bool.true := by
  have caller := (Bool.and_eq_true_iff.mp checked).1
  have debit := (Bool.and_eq_true_iff.mp caller).1
  have tape := (Bool.and_eq_true_iff.mp debit).1
  exact (Bool.and_eq_true_iff.mp tape).1

theorem digests (i : Inputs) (s : Amount) (addr : List Nat) (h : Hashes) (v : Values)
    (c : Curve) (base : Witness) : DigestWitness.Bound h (build i s addr h v c base) := by
  unfold build CallerWitness.build DebitWitness.build
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩ <;>
    rw [PrivateTape.frame (by decide +kernel)] <;> rfl

/-- The external assumptions concern the three hashes, point operations and
openings. Neither an existing satisfying assignment nor a source trace is an input. -/
theorem construct_iff {bytes : ArtifactBytes.Bytes} {h : Hashes}
    (checked : check bytes = Bool.true)
    (caller : CallerWitness.Ready ctx i addr) (answers : DigestWitness.Ready ctx i h)
    (guards : GuardWitness.Ready ctx (maskScalar h.secret) (maskScalar h.seed) (key v))
    (curve : CurveWitness.Ready ctx i v (maskScalar h.secret) (maskScalar h.seed) c)
    (s : Amount) (base : Witness) (hash : Hash) :
    Circuit.decodeBytes bytes = .ok expected ∧
      (Satisfies ctx hash expected (build i s addr h v c base) (streams i s addr v) ↔
        ctx.modulus = Field.modulus ∧ i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val) := by
  obtain ⟨prev, layout⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨sep, recordLayout, hashRows, allRows⟩ := of_decide_eq_true layout
  let inner := DigestWitness.install h (RecordWitness.install i v (maskScalar h.seed) c base)
  let w := build i s addr h v c base
  obtain ⟨decoded, privateOrder, callerBound, iffDebit⟩ :=
    CallerWitness.construct_iff prev caller s inner hash
  have circuit := (NativeProgram.matched (program checked) decoded).2.2.2.2.1
  obtain ⟨agreement, hi, lo⟩ := account callerBound caller.validAddress
  have a : DebitWitness.Bound i s w := DebitWitness.built i s (CallerWitness.install addr inner)
  have recs := record sep i s addr h v c base
  have d := digests i s addr h v c base
  have ready := RecordWitness.constraints recordLayout recs a d.secretExponent d.seedExponent
    curve guards hi lo hash
  have assigned : PrivateTape.Assigned i w := PrivateTape.assigned (PrivateTape.installed i
    (DebitWitness.arithmetic i s (CallerWitness.install addr inner)))
  have valid : Coverage.Valid ctx hash w hashes := by
    unfold Coverage.Valid
    rw [hashRows]
    exact DigestWitness.constraints assigned d answers
  refine ⟨decoded, ?_⟩
  refine (ordered (ctx := ctx) (hash := hash) circuit privateOrder recs.reads a agreement).trans ?_
  rw [← Coverage.complete (steps := expected) allRows]
  apply and_congr_right
  intro _
  change Coverage.Valid ctx hash w covered ↔ _
  rw [covered, Coverage.append, Coverage.append, and_iff_left ready, and_iff_left valid]
  exact iffDebit

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burn.zkir"
  unless check (← IO.FS.readBinFile file).data.toList &&
      covered.mergeSort == List.range 516 do
    throw <| IO.userError "incomplete direct burn witness layout"
  IO.println "Direct burn witness covers 516 distinct rows"

end OpenZeppelinPort.ConfidentialTokenBurn.CompleteWitness
