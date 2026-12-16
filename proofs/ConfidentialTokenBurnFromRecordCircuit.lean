import proofs.ConfidentialTokenBurnFromRecordInputs

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.RecordCircuit

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidDigest)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open NativeOpening (wire)
open RecordInputs (Record Pair point Ready Bound Good)
open CallerWitness (Digests)

/-- Input and return bindings are checked separately. Literal-one Impact
guards impose no further constraint on this assignment. -/
def automatic : Step → _root_.Bool
  | .shared (.scalar (.input ..)) | .shared (.scalar (.output ..)) => Bool.true
  | .shared (.scalar (.impact (.immediate g) _)) => g == one
  | _ => Bool.false

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {d : Digests} {r : Record}

theorem automatic_holds {row : Step} (ok : automatic row = Bool.true) :
    Relation.Holds ctx hash w row := by
  unfold automatic at ok
  split at ok
  · exact True.intro
  · exact True.intro
  · exact Or.inr (eq_of_beq ok)
  · contradiction

def coords (name : String) (i : Nat) : List Step :=
  [NativeProgram.decodePoint name i,
   .shared (.intoCoordinates (wire i) (wire (i+1)) (wire (i+2))),
   .shared (.scalar (.equal (.reference ("%input_" ++ name ++ "_x")) (.reference (wire (i+1))))),
   .shared (.scalar (.equal (.reference ("%input_" ++ name ++ "_y")) (.reference (wire (i+2)))))]

def keyRows : List Step :=
  [.shared (.mulGenerator "%v141" "%v142"), .shared (.intoCoordinates "%v142" "%v264" "%v265")]

def flagRows (name : String) (test : Nat) : List Step :=
  [.shared (.scalar (.boolean (.reference name))),
   .shared (.scalar (.testEq (.reference name) (.immediate one) (wire test))),
   .shared (.scalar (.assert (.reference (wire test))))]

def selectRow (name : String) (out : Nat) : Step :=
  .shared (.scalar (.select (.reference name) (.immediate one) (.immediate zero) (wire out)))

def flags :=
  flagRows Registration.initFlag 277 ++ flagRows Registration.ownerFlag 278 ++
  flagRows Registration.spenderFlag 279 ++ flagRows EscrowRead.ownerFlag 284 ++
  flagRows EscrowRead.spenderFlag 285 ++
  [selectRow Registration.ownerFlag 295, selectRow Registration.spenderFlag 296,
   selectRow EscrowRead.ownerFlag 297, selectRow EscrowRead.spenderFlag 298]

def comparisons :=
  NativeRecord.coordinate Registration.sx 264 280 ++ NativeRecord.coordinate Registration.sy 265 281 ++
  NativeRecord.coordinate Registration.ox 1 282 ++ NativeRecord.coordinate Registration.oy 2 283 ++
  NativeRecord.coordinate "%input_oldEscrow_spenderCtC1X" 4 286 ++
  NativeRecord.coordinate "%input_oldEscrow_spenderCtC1Y" 5 287 ++
  NativeRecord.coordinate "%input_oldEscrow_spenderCtC2X" 7 288 ++
  NativeRecord.coordinate "%input_oldEscrow_spenderCtC2Y" 8 289 ++
  NativeRecord.coordinate "%input_oldEscrow_ownerCtC1X" 10 290 ++
  NativeRecord.coordinate "%input_oldEscrow_ownerCtC1Y" 11 291 ++
  NativeRecord.coordinate "%input_oldEscrow_ownerCtC2X" 13 292 ++
  NativeRecord.coordinate "%input_oldEscrow_ownerCtC2Y" 14 293

def required :=
  coords "ownerPk" 0 ++ coords "spenderC1" 3 ++ coords "spenderC2" 6 ++
  coords "ownerC1" 9 ++ coords "ownerC2" 12 ++ keyRows ++ flags ++ comparisons

def indices := List.range' 10 30 ++ [361,481] ++
  [488,489,521,522,490,491,523,524,492,493,525,526,498,499,535,536,500,501,537,538,
    590,596,608,614] ++ List.range' 527 8 ++ List.range' 539 16 ++
  List.range' 494 4 ++ List.range' 502 11 ++
  (List.range' 557 62).filter (fun i => ![590,596,608,614].contains i) ++
  List.range' 656 4 ++ [668]

def covered := CounterSetup.covered ++ indices

abbrev Layout :=
  (∀ n ∈ RecordInputs.names, n ∉ PrivateInputs.nativeNames) ∧
  (FullCircuit.pick NativeProgram.expected indices).filter (fun row => !automatic row) = required

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  CounterSetup.check bytes && decide Layout

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong record slice"
  unless covered.eraseDups.length == 615 do throw <| IO.userError "unexpected record coverage"

private theorem coordinates (a : Pair) (good : Good ctx a) (name : String) (i : Nat)
    (x : w.native ("%input_" ++ name ++ "_x") = a.1)
    (y : w.native ("%input_" ++ name ++ "_y") = a.2)
    (px : w.native (wire (i+1)) = a.1) (py : w.native (wire (i+2)) = a.2)
    (p : w.point (wire i) = point a) :
    ∀ row ∈ coords name i, Relation.Holds ctx hash w row := by
  simp only [coords, NativeProgram.decodePoint, List.forall_mem_cons, List.not_mem_nil,
    false_implies, Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read, x,y,px,py,p]
  exact ⟨⟨rfl, good⟩, ⟨good.2, rfl⟩, trivial, trivial, fun _ => trivial⟩

theorem input_points (ready : Ready ctx d r) (b : Bound r w) (hash : Hash) :
    ∀ row ∈ coords "ownerPk" 0 ++ coords "spenderC1" 3 ++ coords "spenderC2" 6 ++
      coords "ownerC1" 9 ++ coords "ownerC2" 12, Relation.Holds ctx hash w row := by
  have h := b.native
  have p := b.pointsAt
  simp only [RecordInputs.fields, RecordInputs.points, List.forall_mem_cons] at h p
  obtain ⟨a,b,c,e,f,g,j,k,l,m,n,o,q,s,t,u,v,x,y,z,_⟩ := h
  obtain ⟨p0,p3,p6,p9,p12,_⟩ := p
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨coordinates _ ready.ownerKey "ownerPk" 0 a c b e p0,
    coordinates _ ready.s1 "spenderC1" 3 f j g k p3⟩,
    coordinates _ ready.s2 "spenderC2" 6 l n m o p6⟩,
    coordinates _ ready.o1 "ownerC1" 9 q t s u p9⟩,
    coordinates _ ready.o2 "ownerC2" 12 v y x z p12⟩

theorem stored_values (b : Bound r w) :
    EscrowRead.oldFields w.native = r.values ∧
    [w.native Registration.ox, w.native Registration.oy] = [r.ownerKey.1, r.ownerKey.2] ∧
    [w.native Registration.sx, w.native Registration.sy] = [r.spenderKey.1, r.spenderKey.2] := by
  have h := b.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at h
  change [w.native "%input_oldEscrow_spenderCtC1X",
    w.native "%input_oldEscrow_spenderCtC1Y",
    w.native "%input_oldEscrow_spenderCtC2X",
    w.native "%input_oldEscrow_spenderCtC2Y",
    w.native "%input_oldEscrow_ownerCtC1X",
    w.native "%input_oldEscrow_ownerCtC1Y",
    w.native "%input_oldEscrow_ownerCtC2X",
    w.native "%input_oldEscrow_ownerCtC2Y",
    w.native "%input_oldEscrow_ownerMemoEphemeralX",
    w.native "%input_oldEscrow_ownerMemoEphemeralY",
    w.native "%input_oldEscrow_ownerMemoAmount"] = r.values ∧ _
  simp only [Registration.ox, Registration.oy, Registration.sx, Registration.sy, h,
    RecordInputs.Record.values, and_self]

theorem registered (ready : Ready ctx d r) (b : Bound r w)
    (caller : CallerWitness.Bound d w) (hash : Hash) :
    ∀ row ∈ keyRows, Relation.Holds ctx hash w row := by
  have h := b.native
  have p := b.pointsAt
  simp only [RecordInputs.fields, RecordInputs.points, List.forall_mem_cons] at h p
  simp only [keyRows, List.forall_mem_cons, List.not_mem_nil, false_implies,
    Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds, h, p, caller.exponent]
  exact ⟨⟨ready.key, ready.valid⟩, ⟨ready.valid, rfl⟩, fun _ => trivial⟩

set_option maxHeartbeats 800000 in
theorem flag_checks (b : Bound r w) (ctx : EvalContext) (hash : Hash) :
    ∀ row ∈ flags, Relation.Holds ctx hash w row := by
  have h := b.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at h
  simp [flags, flagRows, selectRow, Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read, Registration.initFlag, Registration.ownerFlag,
    Registration.spenderFlag, EscrowRead.ownerFlag, EscrowRead.spenderFlag,
    show wire 277 = "%v277" from rfl,
    show wire 278 = "%v278" from rfl,
    show wire 279 = "%v279" from rfl,
    show wire 284 = "%v284" from rfl,
    show wire 285 = "%v285" from rfl,
    show wire 295 = "%v295" from rfl,
    show wire 296 = "%v296" from rfl,
    show wire 297 = "%v297" from rfl,
    show wire 298 = "%v298" from rfl, h, bit, Ne.symm zero_ne_one]

set_option maxHeartbeats 800000 in
theorem comparison_checks (b : Bound r w) (ctx : EvalContext) (hash : Hash) :
    ∀ row ∈ comparisons, Relation.Holds ctx hash w row := by
  have h := b.native
  simp only [RecordInputs.fields, List.forall_mem_cons] at h
  simp [comparisons, NativeRecord.coordinate, Relation.Holds, ConfidentialTokenMintNativeMeaning.Holds,
    Instruction.Holds, Operand.read, Registration.sx, Registration.sy, Registration.ox,
    Registration.oy, show wire 280 = "%v280" from rfl,
    show wire 281 = "%v281" from rfl,
    show wire 282 = "%v282" from rfl,
    show wire 283 = "%v283" from rfl,
    show wire 286 = "%v286" from rfl,
    show wire 287 = "%v287" from rfl,
    show wire 288 = "%v288" from rfl,
    show wire 289 = "%v289" from rfl,
    show wire 290 = "%v290" from rfl,
    show wire 291 = "%v291" from rfl,
    show wire 292 = "%v292" from rfl,
    show wire 293 = "%v293" from rfl,
    show wire 264 = "%v264" from rfl,
    show wire 265 = "%v265" from rfl,
    show wire 1 = "%v1" from rfl,
    show wire 2 = "%v2" from rfl,
    show wire 4 = "%v4" from rfl,
    show wire 5 = "%v5" from rfl,
    show wire 7 = "%v7" from rfl,
    show wire 8 = "%v8" from rfl,
    show wire 10 = "%v10" from rfl,
    show wire 11 = "%v11" from rfl,
    show wire 13 = "%v13" from rfl,
    show wire 14 = "%v14" from rfl, h, bit, Ne.symm zero_ne_one]

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    CounterSetup.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(CounterSetup.check_sound part).1, part, of_decide_eq_true matchesRows⟩

theorem constraints (layout : Layout) (ready : Ready ctx d r) (b : Bound r w)
    (caller : CallerWitness.Bound d w) (hash : Hash) :
    ∀ row ∈ FullCircuit.pick NativeProgram.expected indices, Relation.Holds ctx hash w row := by
  intro row mem
  cases h : automatic row with
  | «true» => exact automatic_holds h
  | «false» =>
    have inside : row ∈ required := by
      rw [← layout.2]
      exact List.mem_filter.mpr ⟨mem, by simp [h]⟩
    obtain hh | cmp := List.mem_append.mp inside
    · obtain hk | flagsAt := List.mem_append.mp hh
      · obtain coordsAt | keyAt := List.mem_append.mp hk
        · exact input_points ready b hash row coordsAt
        · exact registered ready b caller hash row keyAt
      · exact flag_checks b ctx hash row flagsAt
    · exact comparison_checks b ctx hash row cmp

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    {i : PrivateInputs.Inputs} (digests : CallerWitness.Ready ctx i d)
    (ready : Ready ctx d r) {owner : List Nat} (valid : ValidDigest owner)
    (s : DebitWitness.Amount) (req seen : EpochWitness.Epoch) (p : CounterSetup.Presence)
    (base : Witness) (hash : Hash) :
    let w := RecordInputs.build i s d req seen p owner r base
    Bound r w ∧
    ((∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
      i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val ∧ seen = req) := by
  obtain ⟨_, previous, layout⟩ := check_sound checked
  have old := CounterSetup.construct_iff previous digests s req seen p valid
    (RecordInputs.install r base) hash
  have b := RecordInputs.built i s d req seen p owner r base layout.1
  have epoch := (CounterSetup.check_sound previous).2.1
  have caller := (EpochWitness.check_sound epoch).2.1
  have c := (CallerWitness.construct_iff caller digests s
    (EpochWitness.install req seen (CounterSetup.install p owner d (RecordInputs.install r base))) hash).2.1
  refine ⟨b, ?_⟩
  rw [covered, FullCircuit.pick, List.filterMap_append, List.forall_mem_append]
  exact ⟨fun h => old.mp h.1, fun h => ⟨old.mpr h, constraints layout ready b c hash⟩⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom.RecordCircuit
