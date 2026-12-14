import proofs.ConfidentialTokenMintRelation

namespace OpenZeppelinPort.ConfidentialTokenMintNativeMeaning

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeSupply

/-- Independent witness lanes. The typed SSA decoder assigns a unique kind to
each defined wire. No lane is computed by running the source entrypoint. -/
structure Witness where
  native : Assignment
  point : String → Nat × Nat
  exponent : String → Fin Jubjub.scalarOrder
  digest : String → List Nat

/-- Little-endian byte decomposition with exactly the requested width. -/
def littleEndian (n : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => n % 256 :: littleEndian (n / 256) width

/-- In the pinned FAB representation a Bytes32 atom consumes the high byte
first, then the low 31 bytes. Hash input bytes are in the opposite chunk order.
An out-of-range chunk or any unconsumed operand rejects the preimage. -/
def preimage : List Atom → List Scalar → Option (List Nat)
  | [], [] => some []
  | .field :: rest, value :: more =>
    (preimage rest more).map (littleEndian value.val 32 ++ ·)
  | .bytes32 :: rest, hi :: lo :: more =>
    if hi.val < 256 ∧ lo.val < 2 ^ 248 then
      (preimage rest more).map ((littleEndian lo.val 31 ++ [hi.val]) ++ ·)
    else none
  | _, _ => none

def ValidPoint (ctx : EvalContext) (p : Nat × Nat) : Prop :=
  p.1 < Field.modulus ∧ p.2 < Field.modulus ∧ ctx.jubjub.pointValid p = .ok ()

def ValidDigest (bytes : List Nat) : Prop :=
  bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256

/-- Field instructions reuse the independent scalar relation. The decoder
excludes transient hashes. For SHA-256 and curve rows, the explicit boundary
is the corresponding EvalContext oracle on the stated inputs. Oracle failures
and malformed outputs reject. No condition refers to source acceptance. -/
def Holds (ctx : EvalContext) (hash : Hash) (w : Witness) : Row → Prop
  | .scalar instruction => instruction.Holds hash w.native
  | .guardedImpact guard _ => w.native guard = zero ∨ w.native guard = one
  | .fromCoordinates x y dst =>
    let a := (x.read w.native).val
    let b := (y.read w.native).val
    w.point dst = (a, b) ∧ ctx.jubjub.fromCoordinates a b = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .intoCoordinates p x y =>
    ValidPoint ctx (w.point p) ∧ ((w.native x).val, (w.native y).val) = w.point p
  | .scalarFromNative value dst =>
    (w.exponent dst).val = (value.read w.native).val % Jubjub.scalarOrder
  | .mulGenerator k dst =>
    ctx.jubjub.mulGenerator (w.exponent k).val = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .pointMul p k dst =>
    ValidPoint ctx (w.point p) ∧
      ctx.jubjub.mul (w.point p) (w.exponent k).val = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .pointAdd a b dst =>
    ValidPoint ctx (w.point a) ∧ ValidPoint ctx (w.point b) ∧
      ctx.jubjub.add (w.point a) (w.point b) = .ok (w.point dst) ∧
      ValidPoint ctx (w.point dst)
  | .persistentHash alignment inputs dst =>
    ∃ bytes, preimage alignment (inputs.map (·.read w.native)) = some bytes ∧
      ctx.persistentHash32 bytes = .ok (w.digest dst) ∧ ValidDigest (w.digest dst)
  | .bytesIntoNatives bytes lo hi =>
    ValidDigest (w.digest bytes) ∧ (w.native lo).val < 2 ^ 248 ∧ (w.native hi).val < 256 ∧
      w.digest bytes = littleEndian (w.native lo).val 31 ++ [(w.native hi).val]
  | .encode k dst => (w.native dst).val = (w.exponent k).val

def inputNames (rows : List Row) (visibility : Visibility) : List String :=
  rows.filterMap fun row => match row with
    | .scalar (.input found dst) => if found == visibility then some dst else none
    | _ => none

/-- Guarded-off rows still contribute their full width in zero public fields.
The activity flag itself is not an additional public field. -/
def impactFields (w : Assignment) : Row → Option (List Scalar)
  | .scalar (.impact guard inputs) =>
    some (if guard.read w = one then inputs.map (·.read w)
      else List.replicate inputs.length zero)
  | .guardedImpact guard inputs =>
    some (if w guard = one then inputs.map (·.read w) else List.replicate inputs.length zero)
  | _ => none

/-- The inactive path reserves its public width without consuming Impact
operands. The scalar and reference guard forms share one skip convention. -/
def impactSkip (w : Assignment) : Row → Option (Option Nat)
  | .scalar (.impact guard inputs) =>
    some (if guard.read w = one then none else some inputs.length)
  | .guardedImpact guard inputs =>
    some (if w guard = one then none else some inputs.length)
  | _ => none

theorem inactive_scalar_impact_observations (w : Assignment) (inputs : List Operand) :
    impactFields w (.scalar (.impact (.immediate zero) inputs)) =
      some (List.replicate inputs.length zero) ∧
    impactSkip w (.scalar (.impact (.immediate zero) inputs)) =
      some (some inputs.length) := by
  simp [impactFields, impactSkip, Operand.read, zero_ne_one]

theorem active_scalar_impact_fields (w : Assignment) (inputs : List Operand) :
    impactFields w (.scalar (.impact (.immediate one) inputs)) =
      some (inputs.map (·.read w)) := by
  simp [impactFields, Operand.read]

theorem nonboolean_scalar_impact_rejected (ctx : EvalContext) (hash : Hash)
    (w : Witness) (inputs : List Operand) :
    ¬ Holds ctx hash w (.scalar (.impact (.immediate (scalar 2)) inputs)) :=
  immediate_nonboolean_impact_rejected hash w.native inputs

/-- Ordered call arguments are separate from the public and private tapes.
The groups are padded circuit public fields. The external commitment and
the active-only preprocessing transcript require separate checks. -/
structure Satisfies (ctx : EvalContext) (hash : Hash) (p : MintProgram) (w : Witness)
    (args : List Scalar) (streams : InputStreams) (groups : List (List Scalar)) : Prop where
  modulus : ctx.modulus = Field.modulus
  constraints : ∀ row ∈ p.rows, Holds ctx hash w row
  arguments : p.arguments.map w.native = args
  publicInputs : (inputNames p.rows .public).map w.native = streams.publicValues
  privateInputs : (inputNames p.rows .private).map w.native = streams.privateValues
  impacts : p.rows.filterMap (impactFields w.native) = groups

variable {ctx : EvalContext} {hash : Hash} {p : MintProgram} {w : Witness}
    {args : List Scalar} {streams : InputStreams} {groups : List (List Scalar)}

/-- The projected relation uses the original assignment and the original
wire values. Membership in the exact ordered projection implies membership
in the decoded full program. -/
theorem supply_projection
    (selected : p.selected = supplyProgram.instructions.map Row.scalar)
    (sat : Satisfies ctx hash p w args streams groups) :
    CircuitSatisfies hash supplyProgram ⟨[w.native "%input_oldSupply"], []⟩ w.native
      (supplyProgram.groups w.native) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro instruction h
  apply sat.constraints (.scalar instruction)
  apply MintProgram.selected_mem
  rw [selected]
  exact List.mem_map_of_mem h

def publicNames : List String :=
  ["%input_recipientPk_x", "%input_recipientPk_y", "%input_previousC1X", "%input_previousC1Y",
   "%input_previousC2X", "%input_previousC2Y", "%input_epoch", "%input_isInitialized",
   "%input_registered", "%input_recipientKey_x", "%input_recipientKey_y",
   "%input_previousPending_c1x", "%input_previousPending_c1y", "%input_previousPending_c2x",
   "%input_previousPending_c2y", "%input_memoListPresent", "%input_epochPresent",
   "%input_actualEpoch", "%input_oldSupply"]

def seedNames : List String := (List.range 32).map fun i => s!"%input_$helper8_byte_{i}"

def seedRows : List Row := seedNames.flatMap fun name =>
  [.scalar (.input .private name), .scalar (.bits (.reference name) 8)]

def chunkWidths : List Row :=
  [.scalar (.bits (.reference "%input_recipient_call_chunk_0") 8),
   .scalar (.bits (.reference "%input_recipient_call_chunk_1") 248)]

def isImpact : Row → _root_.Bool
  | .scalar (.impact ..) | .guardedImpact .. => Bool.true
  | _ => Bool.false

/-- Check positions and names on the full decoded stream, separately from the
supply-only instruction comparison. -/
abbrev Layout (program : MintProgram) : Prop :=
  program.rows.take 2 = chunkWidths ∧ (program.rows.drop 15).take 64 = seedRows ∧
  inputNames program.rows .public = publicNames ∧ inputNames program.rows .private = seedNames ∧
  (program.rows.take 305).countP isImpact = 69 ∧
  program.rows.drop 305 = (supplyProgram.instructions.drop 3).map Row.scalar

def check (bytes : ArtifactBytes.Bytes) : _root_.Bool :=
  ConfidentialTokenMintRelation.check bytes &&
    match decode (ArtifactBytes.tree bytes) with
    | .ok program => decide (Layout program)
    | .error _ => Bool.false

theorem check_sound {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true) :
    ArtifactBytes.parse bytes = .ok (ArtifactBytes.tree bytes) ∧
    ∃ program, decode (ArtifactBytes.tree bytes) = .ok program ∧
      program.arguments = supplyCall.arguments ∧ program.rows.length = 317 ∧
      program.selected = supplyProgram.instructions.map Row.scalar ∧ Layout program := by
  obtain ⟨typed, found⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨parsed, _, program, decoded, arguments, count, selected⟩ :=
    ConfidentialTokenMintRelation.check_sound typed
  rw [decoded] at found
  exact ⟨parsed, program, decoded, arguments, count, selected, of_decide_eq_true found⟩

private theorem impact_present (assignment : Assignment) :
    (fun row => (impactFields assignment row).isSome) = isImpact := by
  funext row
  cases row with
  | scalar instruction => cases instruction <;> rfl
  | _ => rfl

/-- Every fixed-width private seed lane and both recipient chunks have the
claimed ranges. The amount and supply ranges follow from supply_projection. -/
theorem typed_inputs (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups) :
    (w.native "%input_recipient_call_chunk_0").val < 256 ∧
    (w.native "%input_recipient_call_chunk_1").val < 2 ^ 248 ∧
    streams.privateValues = seedNames.map w.native ∧
    (∀ b ∈ streams.privateValues, b.val < 256) ∧
    streams.publicValues = publicNames.map w.native := by
  obtain ⟨chunks, seeds, pub, priv, _⟩ := layout
  have widths : ∀ row ∈ chunkWidths, Holds ctx hash w row := by
    rw [← chunks]
    exact fun row h => sat.constraints row (List.mem_of_mem_take h)
  have privateEq := sat.privateInputs.symm
  rw [priv] at privateEq
  have hi := widths (.scalar (.bits (.reference "%input_recipient_call_chunk_0") 8))
    (by simp [chunkWidths])
  have lo := widths (.scalar (.bits (.reference "%input_recipient_call_chunk_1") 248))
    (by simp [chunkWidths])
  refine ⟨hi, lo, privateEq, ?_, by rw [← sat.publicInputs, pub]⟩
  rw [privateEq]
  intro b hb
  obtain ⟨name, memberName, rfl⟩ := List.mem_map.mp hb
  have h : Row.scalar (.bits (.reference name) 8) ∈ seedRows :=
    List.mem_flatMap.mpr ⟨name, memberName, by simp⟩
  rw [← seeds] at h
  exact sat.constraints _ (List.mem_of_mem_drop (List.mem_of_mem_take h))

/-- Keep each public group boundary. Six unconditional supply groups follow
69 groups, including the masked widths of any inactive instructions. -/
theorem supply_transcript (layout : Layout p) (sat : Satisfies ctx hash p w args streams groups) :
    ∃ earlier, earlier.length = 69 ∧ groups = earlier ++ supplyProgram.groups w.native := by
  obtain ⟨_, _, _, _, count, tail⟩ := layout
  refine ⟨(p.rows.take 305).filterMap (impactFields w.native), ?_, ?_⟩
  · rw [List.length_filterMap_eq_countP, impact_present, count]
  · have emitted := sat.impacts
    rw [← List.take_append_drop 305 p.rows, List.filterMap_append, tail] at emitted
    exact emitted.symm

/-- The three ordered call fields, public supply read and final transcript
follow from the same full assignment. The whole artifact identity is pinned
separately by the host. -/
theorem checked_observations {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    args = [w.native "%input_recipient_call_chunk_0", w.native "%input_recipient_call_chunk_1",
      w.native "%input_value"] ∧
    streams.publicValues[18]? = some (w.native "%input_oldSupply") ∧
    (w.native "%v137").val = (w.native "%input_oldSupply").val + (w.native "%input_value").val ∧
    (w.native "%v137").val < 2 ^ 128 ∧
    ∃ earlier, earlier.length = 69 ∧ groups = earlier ++ NativeState.groups
      (supplyOps (w.native "%input_oldSupply") (w.native "%v137")) := by
  obtain ⟨_, program, hp, arguments, _, selected, layout⟩ := check_sound checked
  rw [decoded] at hp
  cases Except.ok.inj hp
  obtain ⟨_, _, _, _, exactSum, fits, _⟩ := supply_sound (supply_projection selected sat)
  obtain ⟨_, _, _, _, pub⟩ := typed_inputs layout sat
  obtain ⟨earlier, lengthEq, transcript⟩ := supply_transcript layout sat
  rw [supply_groups] at transcript
  refine ⟨?_, ?_, exactSum, ?_, earlier, lengthEq, transcript⟩
  · rw [← sat.arguments, arguments]
    rfl
  · rw [pub]
    rfl
  · unfold ConfidentialTokenMintSupply.uint128Max at fits
    omega

/-- Project the observed full tape and padded circuit groups directly. The
supply suffix consumes no private seed inputs. -/
theorem checked_supply_projection {bytes : ArtifactBytes.Bytes} (checked : check bytes = Bool.true)
    (decoded : decode (ArtifactBytes.tree bytes) = .ok p)
    (sat : Satisfies ctx hash p w args streams groups) :
    CircuitSatisfies hash supplyProgram ⟨streams.publicValues.drop 18, []⟩ w.native
      (groups.drop 69) := by
  obtain ⟨_, program, hp, _, _, selected, layout⟩ := check_sound checked
  rw [decoded] at hp
  cases Except.ok.inj hp
  obtain ⟨earlier, count, emitted⟩ := supply_transcript layout sat
  obtain ⟨_, _, _, _, pub⟩ := typed_inputs layout sat
  rw [pub, emitted, List.drop_left' count]
  exact supply_projection selected sat

/-- Digest outputs are low-first. Reversing the two output wires for the FAB
Bytes32 atom recovers the exact digest as the next hash preimage. -/
theorem digest_roundtrip {src lo hi : String}
    (holds : Holds ctx hash w (.bytesIntoNatives src lo hi)) :
    preimage [.bytes32] [w.native hi, w.native lo] = some (w.digest src) := by
  obtain ⟨_, low, high, bytes⟩ := holds
  simp [preimage, low, high, bytes]

/-- Widen one byte or recipient chunk in the actual input. The altered
program must still decode and pass the supply-only check. -/
private def rejectWidth (json : Lean.Json) (index width : Nat) : IO Unit := do
  let fields ← IO.ofExcept json.getObj?
  let rows ← IO.ofExcept (NativeRelationJson.arrayField json "instructions")
  let some row := rows[index]? | throw (IO.userError "missing mint width row")
  let attrs ← IO.ofExcept row.getObj?
  let altered := Lean.Json.obj (attrs.insert "bits" (Lean.toJson width))
  let changed := Lean.Json.obj (fields.insert "instructions" (.arr (rows.set! index altered)))
  let raw := changed.pretty.toUTF8.data.toList
  unless ConfidentialTokenMintRelation.check raw do
    throw (IO.userError s!"row {index} failed before the mint input check")
  if check raw then throw (IO.userError s!"accepted widened mint input row {index}")

def run (zkirPath : System.FilePath) : IO Unit := do
  let bytes := (← IO.FS.readBinFile zkirPath).data.toList
  unless check bytes do throw (IO.userError "unexpected mint wire layout")
  let json := ArtifactBytes.tree bytes
  rejectWidth json 0 9
  rejectWidth json 16 9
  IO.println "mint input layout: 3 call fields, 19 public values, 32 private bytes, 2 widened inputs rejected"

end OpenZeppelinPort.ConfidentialTokenMintNativeMeaning
