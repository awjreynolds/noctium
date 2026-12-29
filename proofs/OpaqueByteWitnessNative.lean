import proofs.OpaqueByteWitnessDisclosure
import Noctium.Backend.ArtifactBytes
import Noctium.Verification.NativeRelationJson
import Noctium.Verification.SourceEffects
import Noctium.Target

/-! The declared OpaqueBytes Cell in OpaqueByteWitnessCell. Native Compress
retains an encoded atom in storage and exposes a single field in the transcript.
The raw machine below projects that declared Cell; the runtime separately
authenticates its hidden codec marker. Logical readback decodes the envelope.
No Compress injectivity is assumed. -/
namespace OpaqueByteWitnessNative

open Lean Noctium Noctium.Verification NativeRelation
open NativeRelationJson (arrayField ensure)

structure Files where
  publish : ArtifactBytes.Bytes
  readBytes : ArtifactBytes.Bytes
  discloseBytes : ArtifactBytes.Bytes
  readCell : ArtifactBytes.Bytes
  writePlan : ArtifactBytes.Bytes
  readPlan : ArtifactBytes.Bytes

/-- Each constructor fixes the operand's type, expression, alignment and
storage strength for this fragment. -/
inductive Op where
  | pushCase | checkCase | pushSlot | pushBytes | insert | dup | index | checkBytes
  deriving DecidableEq, Repr

structure Decoded where
  publish : Program
  readBytes : Program
  discloseBytes : Program
  readCell : Program
  writeOps : List Op
  readOps : List Op
  deriving DecidableEq, Repr

private def caseCast : Json :=
  json% {"tag":"cast","type":"Native","value":{"tag":"reference","name":"caseId"}}

private def Op.json : Op → Json
  | .pushCase => json% {"op":"push","storage":false,"alignment":"field","expression":$(caseCast)}
  | .checkCase => json% {"op":"popeq","alignment":"field","expression":$(caseCast)}
  | .pushSlot => json% {"op":"push","storage":false,"alignment":"bytes:1",
      "expression":{"tag":"constant","value":"0"}}
  | .pushBytes => json% {"op":"push","storage":true,"alignment":"compress",
      "expression":{"tag":"reference","name":"disclosedBytes"}}
  | .insert => json% {"op":"insert","n":1}
  | .dup => json% {"op":"dup"}
  | .index => json% {"op":"index","slot":0,"pushPath":false}
  | .checkBytes => json% {"op":"popeq","alignment":"compress",
      "expression":{"tag":"reference","name":"stored"}}

private def decodeOp (raw : Json) : Except String Op := do
  let options : List Op := [.pushCase, .checkCase, .pushSlot, .pushBytes, .insert, .dup, .index, .checkBytes]
  let some op := options.find? (fun op => op.json == raw) | throw "unsupported opaque Cell operation"
  return op

private def plan (writing : _root_.Bool) (operations : Json) : Json :=
  let common := json% {
    "schemaVersion":2,
    "opaqueBytesCodec":"suffix-01-v1",
    "constructor":{"parameters":[{"name":"initial","type":"OpaqueBytes"}],
      "initializers":[{"state":"bytes","type":"OpaqueBytes",
        "value":{"kind":"scalarExpression","expression":{"tag":"reference","name":"initial"}}}]},
    "target":"midnight-ledger-10-zkir-4.0.0-rc.2",
    "targetProfile":$(toJson TargetProfile.current),
    "contractName":"OpaqueByteWitnessCell.OpaqueByteWitnessCell",
    "stateLayout":$(NativeRelationJson.checkedLayout),
    "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
    "guards":[],"operations":$(operations)}
  let fields := if writing then json% {
      "entrypoint":"publish",
      "nativeCircuitFile":"OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.zkir",
      "reads":[{"name":"caseId","type":"UIntRange<256>"}],
      "circuit":{"sharedBindings":[],"name":"OpaqueByteWitnessCell.discloseBytes",
        "file":"OpaqueByteWitnessCell.discloseBytes.zkir","constraints":[],
        "inputs":[{"name":"caseId","type":"UIntRange<256>","visibility":"public"},
          {"name":"$helper2","type":"OpaqueBytes","visibility":"private"}],
        "outputs":[{"name":"disclosedBytes","type":"OpaqueBytes","visibility":"public",
          "expression":{"tag":"let","name":"$helper3",
            "value":{"tag":"reference","name":"$helper2"},
            "body":{"tag":"reference","name":"$helper3"}}}]}}
    else json% {
      "entrypoint":"readBytes",
      "nativeCircuitFile":"OpaqueByteWitnessCell.OpaqueByteWitnessCell.readBytes.zkir",
      "reads":[{"name":"stored","type":"OpaqueBytes"}],
      "returns":[{"name":"payload","type":"OpaqueBytes","visibility":"public",
        "expression":{"tag":"reference","name":"stored"}}],
      "circuit":{"sharedBindings":[],"name":"OpaqueByteWitnessCell.readCell","file":"OpaqueByteWitnessCell.readCell.zkir",
        "inputs":[],"outputs":[],"constraints":[]}}
  (fields.getObj?.toOption.getD {}).toList.foldl (fun x (k,v) => x.setObjVal! k v) common

private def decodePlan (writing : _root_.Bool) (bytes : ArtifactBytes.Bytes) : Except String (List Op) := do
  let raw ← ArtifactBytes.parse bytes
  let operations ← arrayField raw "operations"
  ensure (raw == plan writing (.arr operations)) "incorrect opaque Cell metadata"
  operations.toList.mapM decodeOp

def decode (f : Files) : Except String Decoded := do
  let program := fun bytes => (ArtifactBytes.parse bytes).bind NativeRelationJson.decode
  return ⟨← program f.publish, ← program f.readBytes, ← program f.discloseBytes, ← program f.readCell,
    ← decodePlan Bool.true f.writePlan, ← decodePlan Bool.false f.readPlan⟩

private def fieldTag := scalar (Field.modulus - 2)
private def compressTag := scalar (Field.modulus - 1)
private def lit := Operand.immediate
private def caseWire := Operand.reference "%input_caseId"
private def byteWire := Operand.reference "%input_$helper2"
private def storedWire := Operand.reference "%input_stored"
private def emit (xs : List Operand) := Instruction.impact (lit one) xs

def expected : Decoded where
  publish := ⟨[.input .public "%input_caseId", .bits caseWire 8,
    .input .private "%input_$helper2",
    emit [lit (scalar 16), lit one, lit one, lit fieldTag, caseWire],
    emit [lit (scalar 12), lit one, lit fieldTag, caseWire],
    emit [lit (scalar 16), lit one, lit one, lit one, lit zero],
    emit [lit (scalar 17), lit one, lit one, lit compressTag, byteWire],
    emit [lit (scalar 145)], .output []], 0, Bool.true⟩
  readBytes := ⟨[.input .public "%input_stored", emit [lit (scalar 48)],
    emit [lit (scalar 80), lit one, lit one, lit zero],
    emit [lit (scalar 12), lit one, lit compressTag, storedWire], .output [storedWire]], 1, Bool.true⟩
  discloseBytes := ⟨[.input .public "%input_caseId", .bits caseWire 8, emit [caseWire],
    .input .private "%input_$helper2", emit [byteWire], .output [byteWire]], 1, Bool.false⟩
  readCell := ⟨[.output []], 0, Bool.false⟩
  writeOps := [.pushCase, .checkCase, .pushSlot, .pushBytes, .insert]
  readOps := [.dup, .index, .checkBytes]

def check (f : Files) : _root_.Bool := decide ((decode f).toOption = some expected)

theorem check_sound {f : Files} (checked : check f = Bool.true) : decode f = .ok expected := by
  have h := of_decide_eq_true checked
  cases hd : decode f <;> simp_all [Except.toOption]

private def file (directory : System.FilePath) (name : String) : IO ArtifactBytes.Bytes := do
  return (← IO.FS.readBinFile (directory / name)).data.toList

def load (directory : System.FilePath) : IO Files := do
  let root := "OpaqueByteWitnessCell.OpaqueByteWitnessCell."
  return ⟨← file directory (root ++ "publish.zkir"), ← file directory (root ++ "readBytes.zkir"),
    ← file directory "OpaqueByteWitnessCell.discloseBytes.zkir",
    ← file directory "OpaqueByteWitnessCell.readCell.zkir",
    ← file directory (root ++ "publish.impact.json"), ← file directory (root ++ "readBytes.impact.json")⟩

/-- FAB fields per operation. A Compress atom has an alignment tag and one
field even when the underlying byte list is empty. -/
def fields (k x : Scalar) : Op → List Scalar
  | .pushCase => [scalar 16, one, one, fieldTag, k]
  | .checkCase => [scalar 12, one, fieldTag, k]
  | .pushSlot => [scalar 16, one, one, one, zero]
  | .pushBytes => [scalar 17, one, one, compressTag, x]
  | .insert => [scalar 145]
  | .dup => [scalar 48]
  | .index => [scalar 80, one, one, zero]
  | .checkBytes => [scalar 12, one, compressTag, x]

abbrev Groups := List (List Scalar)

/-- The private publish stream carries the host's projection. The next call
reads the projection as a public input. The standalone Output instruction is
only observed, with the same field independently bound by the popeq group. -/
def Accepted (hash : Hash) (d : Decoded) (k x : Scalar)
    (sent seen : Groups) (returned : List Scalar) : Prop :=
  ∃ wp wr, Satisfies hash d.publish ⟨[k], [x]⟩ wp sent [] ∧
    Satisfies hash d.readBytes ⟨[x], []⟩ wr seen returned

variable {f : Files} {d : Decoded} {hash : Hash} {k x : Scalar}
    {sent seen : Groups} {returned : List Scalar}

private theorem fixed (checked : check f = Bool.true) (decoded : decode f = .ok d) :
    d = expected := Except.ok.inj (decoded.symm.trans (check_sound checked))

private def writeAssignment (k x : Scalar) : Assignment :=
  fun name => if name = "%input_caseId" then k else x

private theorem valid_write (hash : Hash) (x : Scalar) (ok : k.val < 256) :
    Satisfies hash expected.publish ⟨[k], [x]⟩ (writeAssignment k x)
      (expected.writeOps.map (fields k x)) [] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [expected, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, emit, Instruction.Holds, caseWire, lit, Operand.read]
  simp [writeAssignment, ok]

private theorem valid_read (hash : Hash) (k x : Scalar) :
    Satisfies hash expected.readBytes ⟨[x], []⟩ (fun _ => x)
      (expected.readOps.map (fields k x)) [x] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [expected, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, emit, Instruction.Holds, lit, Operand.read]
  simp

/-- Both directions quantify over the full public streams, with no success
premise for either circuit or any supplied assignment. -/
theorem native_iff (checked : check f = Bool.true) (decoded : decode f = .ok d) :
    Accepted hash d k x sent seen returned ↔
      k.val < 256 ∧ sent = d.writeOps.map (fields k x) ∧
      seen = d.readOps.map (fields k x) ∧ returned = [x] := by
  rw [fixed checked decoded]
  constructor
  · rintro ⟨wp, wr, pubSat, readSat⟩
    have pub : [wp "%input_caseId"] = [k] := pubSat.publicInputs
    have priv : [wp "%input_$helper2"] = [x] := pubSat.privateInputs
    have stored : [wr "%input_stored"] = [x] := readSat.publicInputs
    have width : (wp "%input_caseId").val < 256 :=
      pubSat.instructions (.bits caseWire 8) (List.mem_of_getElem? (i := 1) rfl)
    have eqCase := (List.cons.inj pub).1
    have eqBytes := (List.cons.inj priv).1
    have eqRead := (List.cons.inj stored).1
    rw [eqCase] at width
    refine ⟨width, ?_, ?_, ?_⟩
    · rw [← pubSat.groups]
      change expected.writeOps.map (fields (wp "%input_caseId") (wp "%input_$helper2")) = _
      rw [eqCase, eqBytes]
    · rw [← readSat.groups]
      change expected.readOps.map (fields k (wr "%input_stored")) = _
      rw [eqRead]
    · exact readSat.outputs.symm.trans stored
  · rintro ⟨width, rfl, rfl, rfl⟩
    exact ⟨_, _, valid_write hash x width, valid_read hash k x⟩

theorem altered_public_rejected (checked : check f = Bool.true) (decoded : decode f = .ok d)
    {other : Scalar} (different : other ≠ x) :
    ¬ Accepted hash d k x (d.writeOps.map (fields k other)) seen returned := by
  intro sat
  have eq := ((native_iff checked decoded).mp sat).2.1
  rw [fixed checked decoded] at eq
  have same := congrArg (fun gs : Groups => gs[3]?.bind (·[4]?)) eq
  exact different (Option.some.inj (show some other = some x from same))

/-- The projected machine keeps encoded Compress atoms independently of their
one-field projections. Its root is the declared Cell; runtime marker validation
is a separate precondition for reading the complete physical root. -/
private inductive Item where
  | root (bytes : List Nat)
  | field (v : Scalar)
  | atom (bytes : List Nat)

private def step (k : Scalar) (bs : List Nat) : List Item → Op → Option (List Item)
  | stack, .pushCase => some (.field k :: stack)
  | .field got :: tail, .checkCase => if got = k then some tail else none
  | stack, .pushSlot => some (.field zero :: stack)
  | stack, .pushBytes => some (.atom bs :: stack)
  | .atom value :: .field slot :: .root _ :: tail, .insert =>
    if slot = zero then some (.root value :: tail) else none
  | top :: tail, .dup => some (top :: top :: tail)
  | .root value :: tail, .index => some (.atom value :: tail)
  | .atom got :: tail, .checkBytes => if got = bs then some tail else none
  | _, _ => none

def execute (ops : List Op) (k : Scalar) (bs old : List Nat) : Option (List Nat) := do
  let [.root result] ← ops.foldlM (step k bs) [.root old] | none
  return result

private theorem read_matches (k : Scalar) (bs old : List Nat) :
    execute expected.readOps k bs old = if old = bs then some old else none := by
  change (do
    let [.root result] ← (if old = bs then some [Item.root old] else none) >>= pure | none
    return result) = _
  split <;> rfl

theorem raw_substitution_rejected (checked : check f = Bool.true) (decoded : decode f = .ok d)
    {bs other : List Nat} (different : other ≠ bs) :
    execute d.readOps k other bs = none := by
  rw [fixed checked decoded, read_matches, ite_eq_right (Ne.symm different)]

open OpaqueByteWitnessDisclosure (Canonical inputs published readback publish readBytes written)

/-- The host authenticates the typed witness reply and retains its encoded
atom for the Impact push. The selected FAB oracle determines the private
field for nonempty bytes. The protocol uses zero for the empty atom. -/
structure RawBinding (ctx : EvalContext) (reply : Value) (atom bs : List Nat) (x : Scalar) : Prop where
  suffixCodec : ctx.compactBinaryKeys = Bool.false
  typed : reply = .opaqueBytes bs
  retained : atom = encodeOpaqueBytes bs
  canonical : Canonical ctx bs
  nativeLength : atom.length ≤ maxOpaqueStringBytes
  compressed : (if bs.isEmpty then Except.ok 0 else ctx.opaqueBytesCompress atom) = .ok x.val

variable {ctx : EvalContext} {bs atom old : List Nat} {reply : Value} {id : Nat}

theorem empty_binding (context : EvalContext) (codec : context.compactBinaryKeys = Bool.false) :
    RawBinding context (.opaqueBytes []) [] [] zero :=
  ⟨codec, rfl, rfl, rfl, by decide, rfl⟩

theorem trailing_zero_binding (context : EvalContext) (field : Scalar)
    (codec : context.compactBinaryKeys = Bool.false)
    (compressed : context.opaqueBytesCompress [0, 255, 0, 1] = .ok field.val) :
    RawBinding context (.opaqueBytes [0, 255, 0]) [0, 255, 0, 1] [0, 255, 0] field :=
  ⟨codec, rfl, rfl, rfl, by decide, compressed⟩

theorem projected (modulus : ctx.modulus = Field.modulus)
    (binding : RawBinding ctx reply atom bs x) :
    (Expr.opaqueBytesProjection (.ref "$helper2")).eval ctx (inputs id reply) = .ok x.val := by
  have valid := binding.canonical
  have value : (Value.opaqueBytes bs).as .opaqueBytes = some bs := by
    change (if Noctium.canonical ctx .opaqueBytes bs then some bs else none) = _
    exact ite_eq_left valid
  have found : (Expr.ref "$helper2" : Expr .opaqueBytes).eval ctx (inputs id reply) = .ok bs := by
    rw [Expr.eval.eq_65, binding.typed, show (inputs id (.opaqueBytes bs)).lookup "$helper2" =
      some (.opaqueBytes bs) by rfl]
    simp only [value, canonical_eq]
    unfold Canonical Noctium.canonical at valid
    simp only [valid]
    rfl
  rw [Expr.eval.eq_8, found]
  change (do
    unless Noctium.canonical ctx .opaqueBytes bs do
      throw "invalid opaque byte input"
    if ctx.compactBinaryKeys && bs.getLast? == some 0 then
      throw "noncanonical binary key"
    let atom := if ctx.compactBinaryKeys then bs else encodeOpaqueBytes bs
    let result ← if bs.isEmpty then pure 0 else ctx.opaqueBytesCompress atom
    if result < ctx.modulus then pure result
    else throw "FAB Compress oracle returned a noncanonical field" : Except String Nat) = _
  simp only [binding.suffixCodec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have compressed := binding.compressed
  rw [binding.retained] at compressed
  unfold Canonical at valid
  cases empty : bs.isEmpty <;> simp only [empty, Bool.false_eq_true, ↓reduceIte] at compressed
  · simp [valid, compressed, modulus, x.isLt, Bind.bind, Except.bind]
    rfl
  · have same := Except.ok.inj compressed
    simp [valid, ← same, modulus, Bind.bind, Except.bind]
    rfl

theorem write_replaces (checked : check f = Bool.true) (decoded : decode f = .ok d)
    (id : Nat) (atom old : List Nat) :
    execute d.writeOps (scalar id) atom old = some atom := by
  rw [fixed checked decoded]
  simp [execute, expected, step]

/-- The decoded entrypoint programs authenticate the two ordered transcripts.
The source and raw Cell machine both store and read back the complete reply.
The theorem concerns the single typed Cell, before gas, serialization and
upstream proof verification. -/
theorem checked_roundtrip (checked : check f = Bool.true) (decoded : decode f = .ok d)
    (modulus : ctx.modulus = Field.modulus) (caseOk : id ≤ 255)
    (binding : RawBinding ctx reply atom bs x) {state : LedgerState}
    (present : state.cells.lookup "bytes" = some (.opaqueBytes old))
    (oldValid : Canonical ctx old) (hash : Hash) :
    publish.run ctx (inputs id reply) state =
      .ok ([("disclosedBytes", .opaqueBytes bs)], written state bs) ∧
    (written state bs).cells.lookup "bytes" = some (.opaqueBytes bs) ∧
    readBytes.run ctx [] (written state bs) = .ok ([("payload", .opaqueBytes bs)], written state bs) ∧
    (Expr.opaqueBytesProjection (.ref "$helper2")).eval ctx (inputs id reply) = .ok x.val ∧
    Accepted hash d (scalar id) x (d.writeOps.map (fields (scalar id) x))
      (d.readOps.map (fields (scalar id) x)) [x] ∧
    execute d.writeOps (scalar id) atom old = some atom ∧
    execute d.readOps (scalar id) atom atom = some atom ∧
    decodeOpaqueBytes atom = some bs := by
  refine ⟨?_, rfl, readback modulus binding.canonical state, projected modulus binding, ?_, ?_, ?_, ?_⟩
  · rw [binding.typed]
    exact published modulus caseOk binding.canonical present oldValid
  · apply (native_iff checked decoded).mpr
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [scalar_no_wrap _ (Nat.lt_of_le_of_lt caseOk (by decide))]
    exact Nat.lt_succ_of_le caseOk
  · exact write_replaces checked decoded id atom old
  · rw [fixed checked decoded, read_matches, ite_eq_left rfl]
  · rw [binding.retained]
    exact decodeOpaqueBytes_encode bs

/-- The two standalone circuits agree on the projected input and public
output. They have no communications commitment or ledger transition. -/
theorem standalone (checked : check f = Bool.true) (decoded : decode f = .ok d)
    (width : k.val < 256) (hash : Hash) (x : Scalar) :
    (∃ w, Satisfies hash d.discloseBytes ⟨[k], [x]⟩ w [[k], [x]] [x]) ∧
    (∃ w, Satisfies hash d.readCell ⟨[], []⟩ w [] []) := by
  rw [fixed checked decoded]
  refine ⟨⟨writeAssignment k x, ?_, rfl, rfl, rfl, rfl⟩,
    ⟨fun _ => zero, ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [expected, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, emit, Instruction.Holds, caseWire, lit, Operand.read]
    simp [writeAssignment, width]
  · simp [expected, Instruction.Holds]

private def bytesOf (j : Json) : ArtifactBytes.Bytes := j.compress.toUTF8.data.toList

/-- Test a well-formed scalar substitution separately from wrong raw alignment
and wrong return binding. No operation is executed against a live ledger. -/
def run (directory : System.FilePath) : IO Unit := do
  let f ← load directory
  let _ ← IO.ofExcept (decode f)
  unless check f do throw (IO.userError "unexpected OpaqueBytes entry or standalone artifacts")
  let raw := ArtifactBytes.tree f.publish
  let rows ← IO.ofExcept (arrayField raw "instructions")
  let some push := rows[6]? | throw (IO.userError "missing public Compress group")
  let values ← IO.ofExcept (arrayField push "inputs")
  let changed := push.setObjVal! "inputs" (.arr (values.set! 4 (.str "%input_caseId")))
  let wrongField := raw.setObjVal! "instructions" (.arr (rows.set! 6 changed))
  let substituted := {f with publish := bytesOf wrongField}
  let decoded ← IO.ofExcept (decode substituted)
  unless decoded.publish ≠ expected.publish && {decoded with publish := expected.publish} = expected do
    throw (IO.userError "expected only a changed publish program")
  if check substituted then throw (IO.userError "accepted caseId as the public Compress field")
  let writePlan := ArtifactBytes.tree f.writePlan
  IO.ofExcept (NativeRelationJson.refuseLayouts
    (fun changed => check {f with writePlan := bytesOf changed}) writePlan)
  IO.ofExcept (NativeRelationJson.refuseLayouts
    (fun changed => check {f with readPlan := bytesOf changed}) (ArtifactBytes.tree f.readPlan))
  let ops ← IO.ofExcept (arrayField writePlan "operations")
  let some store := ops[3]? | throw (IO.userError "missing raw Cell write")
  let wrongOp := store.setObjVal! "alignment" (.str "field")
  let wrongPlan := writePlan.setObjVal! "operations" (.arr (ops.set! 3 wrongOp))
  let .error "unsupported opaque Cell operation" := decode {f with writePlan := bytesOf wrongPlan} |
    throw (IO.userError "wrong opaque writePlan refusal")
  if check {f with writePlan := bytesOf wrongPlan} then
    throw (IO.userError "accepted a field-aligned opaque write")
  let wrongReturn := (ArtifactBytes.tree f.readPlan).setObjVal! "returns"
    (json% [{"name":"payload","type":"OpaqueBytes","visibility":"public",
      "expression":{"tag":"reference","name":"disclosedBytes"}}])
  let .error "incorrect opaque Cell metadata" := decode {f with readPlan := bytesOf wrongReturn} |
    throw (IO.userError "wrong opaque readPlan refusal")
  if check {f with readPlan := bytesOf wrongReturn} then
    throw (IO.userError "accepted the wrong public return reference")

end OpaqueByteWitnessNative
