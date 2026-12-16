import proofs.ConfidentialTokenBurnFromCallerBinding

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochWitness

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness littleEndian)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step)
open PrivateInputs (Inputs)
open DebitWitness (Amount)
open CallerWitness (Digests)
open SpendEpoch (requested actual fragment)

abbrev Epoch := Fin (2 ^ 64)

def install (request observed : Epoch) (base : Witness) : Witness :=
  {base with
    native := fun n =>
      if n = requested then scalar request.val
      else if n = actual then scalar observed.val
      else if n = "%v294" then bit (decide (observed = request))
      else if n = "%v159" then scalar request.val
      else if n = "%v160" then zero
      else base.native n
    digest := fun n => if n = "%v158" then littleEndian request.val 32 else base.digest n}

def build (i : Inputs) (s : Amount) (d : Digests) (request observed : Epoch) (base : Witness) :=
  CallerWitness.build i s d (install request observed base)

structure Bound (request observed : Epoch) (w : Witness) : Prop where
  requestAt : w.native requested = scalar request.val
  actualAt : w.native actual = scalar observed.val
  flag : w.native "%v294" = bit (decide (observed = request))
  low : w.native "%v159" = scalar request.val
  high : w.native "%v160" = zero
  digest : w.digest "%v158" = littleEndian request.val 32

def names := [requested, actual, "%v294", "%v159", "%v160"]

theorem built (i : Inputs) (s : Amount) (d : Digests) (request observed : Epoch) (base : Witness)
    (disjoint : ∀ n ∈ names, n ∉ PrivateInputs.nativeNames) :
    Bound request observed (build i s d request observed base) := by
  unfold build CallerWitness.build DebitWitness.build
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals rw [PrivateInputs.frame (disjoint _ (by simp [names]))]; rfl

variable {request observed : Epoch} {w : Witness} {ctx : EvalContext} {hash : Hash}

private theorem small (n : Epoch) : n.val < Field.modulus := Nat.lt_trans n.isLt (by decide)

theorem epoch_iff (b : Bound request observed w) :
    (∀ r ∈ fragment.instructions, r.Holds hash w.native) ↔ observed = request := by
  constructor
  · intro h
    have eq := test_eq_assert_sound (w.native actual) (w.native requested) (w.native "%v294")
      (h (.testEq (.reference actual) (.reference requested) "%v294") (by simp [fragment]))
      (h (.assert (.reference "%v294")) (by simp [fragment]))
    have v := congrArg Fin.val eq
    rw [b.actualAt, b.requestAt, scalar_no_wrap _ (small observed),
      scalar_no_wrap _ (small request)] at v
    exact Fin.ext v
  · rintro rfl
    simp only [fragment, List.forall_mem_cons, List.not_mem_nil, false_implies,
      Instruction.Holds, Operand.read, b.requestAt, b.actualAt, b.flag,
      scalar_no_wrap _ (small observed)]
    exact ⟨trivial, observed.isLt, trivial, observed.isLt, trivial, Ne.symm zero_ne_one,
      Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, fun _ => trivial⟩

private theorem padded (n k : Nat) (fits : n < 256 ^ k) :
    littleEndian n (k+1) = littleEndian n k ++ [0] ∧
      ∀ b ∈ littleEndian n (k+1), b < 256 := by
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by simpa using fits
    simp [z, littleEndian]
  | succ k ih =>
    have small : n / 256 < 256 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using fits)
    obtain ⟨eq, valid⟩ := ih _ small
    constructor
    · rw [littleEndian, eq]; rfl
    · rw [littleEndian]
      exact List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide), valid⟩

def extra : List Step :=
  [.toBytes requested "%v158", .shared (.bytesIntoNatives "%v158" "%v159" "%v160")]

theorem encoding (b : Bound request observed w) :
    ∀ r ∈ extra, Relation.Holds ctx hash w r := by
  have fits : request.val < 2 ^ 248 := Nat.lt_trans request.isLt (by decide)
  obtain ⟨eq, valid⟩ := padded request.val 31 fits
  simp only [extra, List.forall_mem_cons, List.not_mem_nil, false_implies, Relation.Holds,
    ConfidentialTokenMintNativeMeaning.Holds, b.digest, b.requestAt, b.low, b.high,
    scalar_no_wrap _ (small request)]
  exact ⟨trivial, ⟨⟨rfl, valid⟩, fits, by decide, eq⟩, fun _ => trivial⟩

def indices := [40,41,517,518,555,556] ++ List.range' 650 6 ++ [381,382]
def covered := CallerWitness.covered ++ indices
def rows : List Step := fragment.instructions.map (fun r => Step.shared (.scalar r)) ++ extra

abbrev Layout :=
  (∀ n ∈ names, n ∉ PrivateInputs.nativeNames) ∧
    FullCircuit.pick NativeProgram.expected indices = rows

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  CallerWitness.check bytes && decide Layout

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    Relation.decodeBytes bytes = .ok NativeProgram.expected ∧
    CallerWitness.check bytes = Bool.true ∧ Layout := by
  obtain ⟨part, matchesRows⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨(CallerWitness.check_sound part).1, part, of_decide_eq_true matchesRows⟩

theorem rows_iff (b : Bound request observed w) :
    (∀ r ∈ rows, Relation.Holds ctx hash w r) ↔ observed = request := by
  rw [← epoch_iff (hash := hash) b]
  constructor
  · intro h r hr
    exact h (.shared (.scalar r)) (List.mem_append_left _ (List.mem_map_of_mem hr))
  · intro h r hr
    rcases List.mem_append.mp hr with scalarRows | rest
    · obtain ⟨inst, mem, rfl⟩ := List.mem_map.mp scalarRows
      exact h inst mem
    · exact encoding b r rest

theorem construct_iff {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    {i : Inputs} {d : Digests} (ready : CallerWitness.Ready ctx i d)
    (s : Amount) (request observed : Epoch) (base : Witness) (hash : Hash) :
    let w := build i s d request observed base
    (∀ row ∈ FullCircuit.pick NativeProgram.expected covered, Relation.Holds ctx hash w row) ↔
    i.amount.val ≤ i.balance.val ∧ i.amount.val ≤ s.val ∧ observed = request := by
  obtain ⟨_, previous, disjoint, matched⟩ := check_sound checked
  obtain ⟨_, _, fits⟩ := CallerWitness.construct_iff previous ready s (install request observed base) hash
  have b := built i s d request observed base disjoint
  have split : FullCircuit.pick NativeProgram.expected covered =
      FullCircuit.pick NativeProgram.expected CallerWitness.covered ++ rows := by
    rw [← matched, covered, FullCircuit.pick, List.filterMap_append]
    rfl
  dsimp only
  rw [split, List.forall_mem_append, rows_iff b, ← and_assoc]
  exact and_congr fits Iff.rfl

#eval show IO Unit from do
  let some dir ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throw <| IO.userError "missing fixture"
  let file := dir ++ "/OpenZeppelinPort.ConfidentialToken.burnFrom.zkir"
  unless check (← IO.FS.readBinFile file).data.toList do throw <| IO.userError "wrong burnFrom epoch slice"
  unless covered.eraseDups.length == 414 do throw <| IO.userError "unexpected epoch coverage"

#eval show IO Unit from do
  let base : Witness := ⟨fun _ => one, fun _ => (1,2), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  let z := Vector.replicate 32 (0 : UInt8)
  let input : Inputs := ⟨0,z,z,0,z⟩
  let digest := List.replicate 32 0
  let maximum : Epoch := ⟨2^64-1, by decide⟩
  for (req, seen, flag) in [(maximum, maximum, one), (0, 0, one), (1, 2, zero),
      (maximum, 0, zero), (0, maximum, zero)] do
    let w := build input 0 ⟨digest, digest⟩ req seen base
    unless w.native "%v294" == flag && w.native requested == scalar req.val &&
        w.native actual == scalar seen.val && w.native "%v159" == scalar req.val &&
        w.native "%v160" == zero && w.digest "%v158" == littleEndian req.val 32 do
      throw <| IO.userError "unexpected epoch assignment"

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EpochWitness
