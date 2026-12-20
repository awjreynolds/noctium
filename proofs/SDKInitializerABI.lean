import proofs.SDKInitializerOperation

/-! The generated constructor codec projects the declared key before emitting
a singleton argument map. The projected JSON model begins after object
parsing. The native initializer consumes the emitted map. -/
namespace Noctium.SDKInitializerABI

open Lean Verification
open SDKInitializerRelation (Arguments arguments checked readSeed readSeed_iff plan slots initializeState)
open SDKInitializerVerification (MatchesState evaluate accepted slots_match)
open SDKConstructorInspectVerification (ledger)

def project (wire : Json) : Option Arguments := do
  let value ← (wire.getObjVal? "seedValue").toOption
  return [("seedValue", value)]

def encode (seed : Fin 65536) : Json :=
  Json.mkObj [("seedValue", .str (toString seed.val))]

def decode (wire : Json) : Option (Fin 65536) :=
  project wire >>= readSeed plan.parameter

def initializeProjected (raw wire : Json) : Option NativeState.Machine :=
  project wire >>= initializeState raw

/-- The projected field must carry the canonical decimal spelling of a UInt16.
Unrelated fields do not participate in this check. -/
theorem decode_iff (wire : Json) (seed : Fin 65536) :
    decode wire = some seed ↔
      wire.getObjVal? "seedValue" = .ok (.str (toString seed.val)) := by
  have projection : project wire = some (arguments seed.val) ↔
      wire.getObjVal? "seedValue" = .ok (.str (toString seed.val)) := by
    cases field : wire.getObjVal? "seedValue" <;>
      simp [project, field, arguments, Bind.bind, Option.bind, Pure.pure, Except.toOption]
  rw [← projection]
  unfold decode
  cases projected : project wire with
  | none => simp
  | some args =>
    simpa only [Bind.bind, Option.bind, Option.some.injEq] using readSeed_iff args seed

theorem encode_roundtrip (seed : Fin 65536) : decode (encode seed) = some seed := by
  apply (decode_iff _ _).mpr
  with_unfolding_all rfl

/-- The selected plan consumes the projected value and fixes both native
slots. This comparison preserves the wire value before initialization. -/
theorem initialize_iff (raw wire : Json) (ok : checked raw = Bool.true)
    (after : NativeState.Machine) :
    initializeProjected raw wire = some after ↔
      ∃ seed : Fin 65536, decode wire = some seed ∧ after = slots seed := by
  unfold initializeProjected decode
  cases projected : project wire with
  | none => simp
  | some args =>
    change initializeState raw args = some after ↔
      ∃ seed : Fin 65536, readSeed plan.parameter args = some seed ∧ after = slots seed
    simp only [SDKInitializerRelation.initialize_iff raw ok, readSeed_iff]

theorem malformed_refused (raw wire : Json) (ok : checked raw = Bool.true)
    (malformed : decode wire = none) : initializeProjected raw wire = none := by
  cases result : initializeProjected raw wire with
  | none => rfl
  | some after =>
    obtain ⟨seed, decoded, _⟩ := (initialize_iff raw wire ok after).mp result
    rw [malformed] at decoded
    cases decoded

/-- From a canonical encoder input, the quoted source constructor and the
decoded initializer agree on the seed and the initial spent bit. -/
theorem encoded_source_and_slots (raw : Json) (ok : checked raw = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (seed : Fin 65536) :
    evaluate ctx seed.val = .ok (ledger seed Bool.false) ∧
    initializeProjected raw (encode seed) = some (slots seed) ∧
    MatchesState (ledger seed Bool.false) (slots seed) :=
  ⟨(accepted ctx modulus seed.val _).mpr ⟨seed, rfl, rfl⟩,
    (initialize_iff raw (encode seed) ok (slots seed)).mpr ⟨seed, encode_roundtrip seed, rfl⟩,
    slots_match seed⟩

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``decode_iff, ``encode_roundtrip, ``initialize_iff, ``malformed_refused,
      ``encoded_source_and_slots] do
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

end Noctium.SDKInitializerABI
