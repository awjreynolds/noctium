import proofs.SDKScalarABI
import proofs.SDKPairArgumentsFrame
import Noctium.Witness.StageErasure

/-! The generated pair codec projects named JSON properties and checks the
ordered structure fields. The frame also checks the provider route and binds
its request to the encoded private request. The reply has its own pair codec.
These are projected values from the SDK boundary. -/
namespace Noctium.SDKPairABI

open Lean Verification NativeRelation SDKPairArgumentsVerification
open SDKScalarABI (decimal parseByte parse_decimal)
open SDKPairArgumentsFrame (project project_encoded)

private def field (raw : Json) (name : String) : Option Json :=
  (raw.getObjVal? name).toOption

private def text (raw : Json) (name : String) : Option String :=
  (raw.getObjValAs? String name).toOption

structure PairFields where
  kind : String
  id : String
  amountName : String
  amountKind : String
  maximum : String
  amount : String
  okayName : String
  okayKind : String
  okay : _root_.Bool
  deriving DecidableEq

/-- Extra object properties disappear at projection. The field array must
still have two entries, and the flag value must be a JSON boolean. -/
def projectPair (raw : Json) : Option PairFields := do
  let fields ← (← field raw "fields").getArr?.toOption
  let [amount, okay] := fields.toList | none
  let av ← field amount "value"
  let bv ← field okay "value"
  return ⟨← text raw "kind", ← text raw "id", ← text amount "name", ← text av "kind",
    ← text av "maximum", ← text av "value", ← text okay "name", ← text bv "kind",
    ← (← field bv "value").getBool?.toOption⟩

def canonicalPair (p : Pair) : PairFields :=
  ⟨"struct", "TypedWitness.Pair", "amount", "uint", "255", decimal p.amount, "okay", "bool", p.okay⟩

def encodePair (p : Pair) : Json :=
  let wire := canonicalPair p
  Json.mkObj [("kind", toJson wire.kind), ("id", toJson wire.id), ("fields", .arr #[
    Json.mkObj [("name", toJson wire.amountName), ("value", Json.mkObj [
      ("kind", toJson wire.amountKind), ("maximum", toJson wire.maximum), ("value", toJson wire.amount)])],
    Json.mkObj [("name", toJson wire.okayName), ("value", Json.mkObj [
      ("kind", toJson wire.okayKind), ("value", toJson wire.okay)])]])]

private def decodePairFields (wire : PairFields) : Option Pair := do
  let amount ← parseByte wire.amount
  let p : Pair := ⟨amount, wire.okay⟩
  if wire = canonicalPair p then some p else none

private theorem pair_fields_roundtrip (p : Pair) :
    decodePairFields (canonicalPair p) = some p := by
  cases p
  simp [decodePairFields, canonicalPair, parse_decimal]

private theorem pair_fields_iff (wire : PairFields) (p : Pair) :
    decodePairFields wire = some p ↔ wire = canonicalPair p := by
  refine ⟨?_, fun same => same.symm ▸ pair_fields_roundtrip p⟩
  unfold decodePairFields
  cases parsed : parseByte wire.amount with
  | none => simp
  | some amount =>
    simp only [Bind.bind, Option.bind]
    split
    · intro same
      cases same
      assumption
    · simp

/-- A plain codec decode checks the pair only. Provider route and argument
correlation are properties of the full frame. -/
def decodePair (raw : Json) : Option Pair :=
  projectPair raw >>= decodePairFields

theorem pair_iff (raw : Json) (p : Pair) :
    decodePair raw = some p ↔ projectPair raw = some (canonicalPair p) := by
  unfold decodePair
  cases projectPair raw with
  | none => simp
  | some wire => simpa only [Bind.bind, Option.bind, Option.some.injEq] using pair_fields_iff wire p

theorem pair_roundtrip (p : Pair) : decodePair (encodePair p) = some p := by
  apply (pair_iff _ _).mpr
  with_unfolding_all rfl

structure Route where
  name : String
  operation : String
  capability : String
  deriving DecidableEq

def pairRoute : Route := ⟨"pair", "noctium.pair.v1", "pair"⟩

structure FrameFields where
  expected : String
  request : PairFields
  route : Route
  providerRequest : PairFields
  reply : PairFields
  deriving DecidableEq

def projectRequest (raw : Json) : Option PairFields :=
  field raw "request" >>= projectPair

def publicExpected (raw : Json) : Option String :=
  text raw "expected"

def projectFrame (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) : Option FrameFields := do
  return ⟨← publicExpected publicInput, ← projectRequest privateInput, route,
    ← projectRequest providerArgs, ← projectPair providerReply⟩

def canonicalFrame (r : Request) : FrameFields :=
  ⟨decimal r.expected, canonicalPair r.request, pairRoute, canonicalPair r.request,
    canonicalPair r.answer⟩

private def decodeFrameFields (wire : FrameFields) : Option Request := do
  let expected ← parseByte wire.expected
  let request ← decodePairFields wire.request
  let reply ← decodePairFields wire.reply
  let r : Request := ⟨expected, request, reply⟩
  if wire = canonicalFrame r then some r else none

private theorem frame_fields_roundtrip (r : Request) :
    decodeFrameFields (canonicalFrame r) = some r := by
  cases r
  simp [decodeFrameFields, canonicalFrame, parse_decimal, pair_fields_roundtrip]

private theorem projected_frame_iff (wire : FrameFields) (r : Request) :
    decodeFrameFields wire = some r ↔ wire = canonicalFrame r := by
  refine ⟨?_, fun same => same.symm ▸ frame_fields_roundtrip r⟩
  unfold decodeFrameFields
  cases parseByte wire.expected with
  | none => simp
  | some expected =>
    cases decodePairFields wire.request with
    | none => simp
    | some request =>
      cases decodePairFields wire.reply with
      | none => simp
      | some reply =>
        simp only [Bind.bind, Option.bind]
        split
        · intro same
          cases same
          assumption
        · simp

def decode (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) : Option Request :=
  projectFrame publicInput privateInput route providerArgs providerReply >>= decodeFrameFields

theorem frame_iff (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) (r : Request) :
    decode publicInput privateInput route providerArgs providerReply = some r ↔
      projectFrame publicInput privateInput route providerArgs providerReply = some (canonicalFrame r) := by
  unfold decode
  cases projectFrame publicInput privateInput route providerArgs providerReply with
  | none => simp
  | some wire => simpa only [Bind.bind, Option.bind, Option.some.injEq] using projected_frame_iff wire r

def encodePublic (expected : Fin 256) : Json :=
  Json.mkObj [("expected", toJson (decimal expected))]

def encodeRequest (p : Pair) : Json :=
  Json.mkObj [("request", encodePair p)]

/-- Every typed reply decodes, including any reply the source would reject. -/
theorem frame_roundtrip (r : Request) :
    decode (encodePublic r.expected) (encodeRequest r.request) pairRoute
      (encodeRequest r.request) (encodePair r.answer) = some r := by
  apply (frame_iff _ _ _ _ _ _).mpr
  with_unfolding_all rfl

theorem frame_fields_iff (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) (r : Request) :
    decode publicInput privateInput route providerArgs providerReply = some r ↔
      publicExpected publicInput = some (decimal r.expected) ∧
      projectRequest privateInput = some (canonicalPair r.request) ∧ route = pairRoute ∧
      projectRequest providerArgs = some (canonicalPair r.request) ∧
      decodePair providerReply = some r.answer := by
  rw [frame_iff, pair_iff]
  cases ep : publicExpected publicInput <;> cases req : projectRequest privateInput <;>
    cases arg : projectRequest providerArgs <;> cases reply : projectPair providerReply <;>
    simp [projectFrame, canonicalFrame, ep, req, arg, reply]

def rawInputs (r : Request) : InputStreams :=
  ⟨[embed r.expected], privateFields r⟩

def decodedProjection (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) : Option EvalEnv := do
  let r ← decode publicInput privateInput route providerArgs providerReply
  project (rawInputs r) (committedFields r)

/-- The checked ABI frame selects the actual source slots. Source success
additionally requires the matching reply amount and true flag. -/
theorem decoded_source (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) (r : Request)
    (decoded : decode publicInput privateInput route providerArgs providerReply = some r)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (old : Fin 256)
    (out : EvalEnv) (after : LedgerState) :
    decodedProjection publicInput privateInput route providerArgs providerReply = some r.env ∧
      (subject.entry.run ctx r.env (ledger old) = .ok (out, after) ↔
        r.valid ∧ out = result r.expected ∧ after = ledger r.expected) := by
  refine ⟨?_, accepted ctx modulus r old out after⟩
  unfold decodedProjection
  rw [decoded]
  exact project_encoded r (rawInputs r) (committedFields r) ⟨rfl, (header_iff _ _).mpr rfl, rfl⟩

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``pair_iff, ``pair_roundtrip, ``frame_iff, ``frame_roundtrip,
      ``frame_fields_iff, ``decoded_source] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress

end Noctium.SDKPairABI
