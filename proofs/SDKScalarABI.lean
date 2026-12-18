import proofs.SDKScalarControl
import proofs.SDKScalarReconstruction
import Noctium.Verification.ImpactDecimal

/-! The projection starts after the generated record codecs select their named
fields. It includes the ordered witness sites and private read key from the
binding. Extra application properties, transport correlation and execution of
the JavaScript and Rust implementations are outside this model. -/
namespace Noctium.SDKScalarABI

open Lean Verification NativeRelation SDKScalarVerification SDKScalarControl

def decimal (n : Fin 256) := toString n.val

def parseByte (s : String) : Option (Fin 256) := do
  let n ← ImpactDecimal.parseCanonical s
  if h : n < 256 then some ⟨n, h⟩ else none

theorem parse_decimal (n : Fin 256) : parseByte (decimal n) = some n := by
  unfold parseByte decimal
  rw [ImpactDecimal.parseCanonical_toString]
  simp [n.isLt]

theorem parse_iff (s : String) (n : Fin 256) :
    parseByte s = some n ↔ s = decimal n := by
  refine ⟨?_, fun h => h.symm ▸ parse_decimal n⟩
  unfold parseByte ImpactDecimal.parseCanonical
  cases h : s.toNat? with
  | none => simp
  | some value =>
    by_cases printed : value.repr = s
    · by_cases bound : value < 256
      · simp [printed, bound]
        rintro rfl
        exact printed.symm
      · simp [printed, bound]
    · simp [printed]

abbrev Record := List (String × String)

structure Route where
  site : String
  name : String
  operation : String
  capability : String
  privateKey : Option String
  arguments : Record
  deriving DecidableEq

structure Frame where
  publicFields : Record
  privateFields : Record
  replies : List (Route × String)
  deriving DecidableEq

def route : ProviderCall → Route
  | (site, name, .key key) => ⟨site, name, "private_state.read.v1", "private", some key, []⟩
  | (site, name, .seed seed) =>
      ⟨site, name, "noctium.lookup.v1", "lookup", none, [("seed", decimal seed)]⟩

def encode (r : Request) : Frame :=
  ⟨[("expected", decimal r.expected)], [("seed", decimal r.seed)],
   ((providerTrace r.seed).map route).zip
     ([r.staged, r.firstRead, r.firstLookup, r.secondRead, r.secondLookup].map decimal)⟩

def values (f : Frame) : List String :=
  (f.publicFields ++ f.privateFields).map Prod.snd ++ f.replies.map Prod.snd

/-- Decode exactly seven bounded scalars. Re-encoding checks the public/private
split, names, operation, capability, read key and both seed arguments. -/
def decode (f : Frame) : Option Request := do
  let some [x, seed, staged, a, b, c, d] := (values f).mapM parseByte | none
  let r : Request := ⟨x, seed, staged, a, b, c, d⟩
  if f = encode r then some r else none

theorem parsed (r : Request) :
    (values (encode r)).mapM parseByte =
      some [r.expected, r.seed, r.staged, r.firstRead, r.firstLookup, r.secondRead, r.secondLookup] := by
  change [decimal r.expected, decimal r.seed, decimal r.staged, decimal r.firstRead,
    decimal r.firstLookup, decimal r.secondRead, decimal r.secondLookup].mapM parseByte = _
  simp [List.mapM_cons, parse_decimal]

theorem roundtrip (r : Request) : decode (encode r) = some r := by
  rw [decode, parsed]
  simp

theorem decode_iff (f : Frame) (r : Request) : decode f = some r ↔ f = encode r := by
  refine ⟨?_, fun h => h.symm ▸ roundtrip r⟩
  unfold decode
  split
  · dsimp only
    split
    · rintro h
      cases h
      assumption
    · simp
  · simp

/-- The declaration's output is consumed by the ledger write. The SDK has no
committed call arguments or returns, even though the circuit has a result. -/
theorem source_layout :
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("expected", .uint 255, .public), ("seed", .uint 255, .private),
       ("$helper3", .uint 255, .private), ("$helper6", .uint 255, .private),
       ("$helper9", .uint 255, .private), ("$helper12", .uint 255, .private),
       ("$helper15", .uint 255, .private)] ∧
    subject.entry.circuit.outputs.map (fun o => (o.name, o.ty)) = [("result", .uint 255)] ∧
    subject.entry.callInputs = [] ∧ subject.entry.returns = [] := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

theorem decoded_slots (f : Frame) (r : Request) (ok : decode f = some r) :
    ((values f).mapM parseByte).map (fun ns =>
      (subject.entry.circuit.inputs.map Input.name).zip (ns.map fun n => Value.uint 255 n.val)) =
        some r.env ∧
    ((values f).mapM parseByte).map (List.map embed) =
        some (embed r.expected :: r.privateFields) ∧
    f.replies.map Prod.fst = (providerTrace r.seed).map route := by
  rw [(decode_iff f r).mp ok, parsed]
  with_unfolding_all exact ⟨rfl, rfl, rfl⟩

def Represents (control : Json) (ctx : EvalContext) (old : Fin 256)
    (x : Scalar) (inputs : List Scalar) (f : Frame) : Prop :=
  ∃ r : Request, decode f = some r ∧ embed r.expected = x ∧
    r.privateFields = inputs ∧ SourceOutcome ctx r old ∧
    run control r = some (.completed (providerTrace r.seed) [("cache/last", r.expected)] r.expected)

/-- Successful source evaluation of a decoded frame supplies both the completed
host observation and the native witness for the same prior cell. -/
theorem accepted_of_frame (control plan call : Json) (ok : checked control = Bool.true)
    (matched : SDKScalarImpact.Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (f : Frame) (r : Request) (decoded : decode f = some r)
    (out : EvalEnv) (after : LedgerState)
    (source : subject.entry.run ctx r.env (ledger old) = .ok (out, after)) :
    Represents control ctx old (embed r.expected) r.privateFields f ∧
      SDKScalarImpact.Accepted plan call hash (embed r.expected) (embed old)
        (embed r.expected) (embed r.expected) r.privateFields (SDKScalarImpact.successor (embed r.expected)) := by
  obtain ⟨valid, rfl, rfl⟩ := (accepted ctx modulus r old out after).mp source
  have completed := successful_observation control ok r valid
  rw [successful_journal_is_latest_stage r valid] at completed
  exact ⟨⟨r, decoded, rfl, rfl, source, completed⟩,
    (native_iff plan call matched relation hash r old r.expected r.expected _).mpr
      ⟨valid, rfl, rfl, rfl⟩⟩

/-- Every accepted execution determines exactly one projected frame, including
the private seed. Only the prior cell needs an external byte invariant. -/
theorem unique_frame (control plan call : Json) (ok : checked control = Bool.true)
    (matched : SDKScalarImpact.Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (old : Fin 256) (x given proposed : Scalar) (inputs : List Scalar) (after : NativeState.Machine)
    (native : SDKScalarImpact.Accepted plan call hash x (embed old) given proposed inputs after) :
    ∃ f, Represents control ctx old x inputs f ∧
      ∀ other, Represents control ctx old x inputs other → other = f := by
  obtain ⟨r, publicEq, tapeEq, source, _, _, _, unique⟩ :=
    SDKScalarReconstruction.reconstruct plan call matched relation hash ctx modulus _ _ _ _ _ _ native
  have valid := ((accepted ctx modulus r old _ _).mp source).1
  have completed := successful_observation control ok r valid
  rw [successful_journal_is_latest_stage r valid] at completed
  refine ⟨encode r, ⟨r, roundtrip r, publicEq, tapeEq, source, completed⟩, ?_⟩
  rintro other ⟨q, decoded, pub, tape, _⟩
  rw [(decode_iff other q).mp decoded, unique q pub tape]

end Noctium.SDKScalarABI
