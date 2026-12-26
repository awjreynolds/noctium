import proofs.SDKInitializerABI
import proofs.SDKInspectABI

/-! ConstructorPreflight after JSON parsing, for a checked initializer plan.
Projection ignores undeclared fields. Native arguments model the complete
parsed map. Readback models the two field cells before the first inspect call.
JSON parsing, host execution and persistence lie outside these definitions. -/
namespace Noctium.SDKConstructorConformance

open Lean Verification
open SDKInitializerABI (project decode initializeProjected)
open SDKInitializerRelation (Arguments arguments checked initializeState slots)
open SDKInitializerVerification (evaluate accepted MatchesState slots_match)
open SDKConstructorInspectVerification (ledger)
open SDKInspectABI (encodeState decodeState)

theorem projected_iff (wire : Json) (seed : Fin 65536) :
    decode wire = some seed ↔ project wire = some (arguments seed.val) := by
  unfold decode
  cases project wire with
  | none => simp
  | some args =>
    simpa only [Bind.bind, Option.bind, Option.some.injEq] using
      SDKInitializerRelation.readSeed_iff args seed

theorem native_iff (raw : Json) (ok : checked raw = Bool.true) (args : Arguments) :
    (∃ after, initializeState raw args = some after) ↔
      ∃ seed : Fin 65536, args = arguments seed.val := by
  constructor
  · rintro ⟨after, init⟩
    obtain ⟨seed, exactMap, _⟩ := (SDKInitializerRelation.initialize_iff raw ok args after).mp init
    exact ⟨seed, exactMap⟩
  · rintro ⟨seed, rfl⟩
    exact ⟨slots seed, (SDKInitializerRelation.initialize_iff raw ok _ _).mpr ⟨seed, rfl, rfl⟩⟩

def readback : NativeState.Machine → Option Json
  | ⟨[.vector [.cell ⟨.bytes 2, amount⟩, .cell ⟨.bytes 1, spent⟩]], []⟩ =>
    if h : amount.val < 65536 then
      if spent.val ≤ 1 then some (encodeState ⟨amount.val, h⟩ (spent.val == 1))
      else none
    else none
  | _ => none

theorem readback_slots (seed : Fin 65536) :
    readback (slots seed) = some (encodeState seed Bool.false) ∧
    (readback (slots seed) >>= decodeState) = some (seed, Bool.false) := by
  have below := Nat.lt_trans seed.isLt (show 65536 < Field.modulus by decide)
  have amount : NativeRelation.scalar seed.val = ⟨seed.val, below⟩ :=
    Fin.ext (Nat.mod_eq_of_lt below)
  have result : readback (slots seed) = some (encodeState seed Bool.false) := by
    unfold slots
    rw [amount]
    simp [readback, NativeState.sized, NativeState.boolean, NativeRelation.bit,
      NativeRelation.zero, seed.isLt]
  rw [result]
  exact ⟨rfl, (SDKInspectABI.encode_roundtrip Bool.true seed Bool.false).2.2.1⟩

theorem agreement (raw wire : Json) (ok : checked raw = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (seed : Fin 65536)
    (args : Arguments) (after : NativeState.Machine) :
    (decode wire = some seed ∧ project wire = some args ∧
      initializeState raw args = some after) ↔
    wire.getObjVal? "seedValue" = .ok (.str (toString seed.val)) ∧
    args = arguments seed.val ∧ after = slots seed ∧
    evaluate ctx seed.val = .ok (ledger seed Bool.false) ∧
    MatchesState (ledger seed Bool.false) after ∧
    initializeProjected raw wire = some after ∧
    readback after = some (encodeState seed Bool.false) ∧
    (readback after >>= decodeState) = some (seed, Bool.false) := by
  have init := (SDKInitializerRelation.initialize_iff raw ok (arguments seed.val)
    (slots seed)).mpr ⟨seed, rfl, rfl⟩
  constructor
  · rintro ⟨decoded, projected, initialized⟩
    have eq := Option.some.inj (projected.symm.trans ((projected_iff wire seed).mp decoded))
    subst args
    have same := Option.some.inj (initialized.symm.trans init)
    subst after
    exact ⟨(SDKInitializerABI.decode_iff wire seed).mp decoded, rfl, rfl,
      (accepted ctx modulus seed.val _).mpr ⟨seed, rfl, rfl⟩, slots_match seed,
      (SDKInitializerABI.initialize_iff raw wire ok _).mpr ⟨seed, decoded, rfl⟩, readback_slots seed⟩
  · rintro ⟨field, rfl, rfl, _⟩
    have decoded := (SDKInitializerABI.decode_iff wire seed).mpr field
    exact ⟨decoded, (projected_iff wire seed).mp decoded, init⟩

theorem malformed_refused (raw wire : Json) (ok : checked raw = Bool.true)
    (bad : decode wire = none) :
    initializeProjected raw wire = none ∧
    ∀ args, project wire = some args → initializeState raw args = none := by
  have refused := SDKInitializerABI.malformed_refused raw wire ok bad
  refine ⟨refused, ?_⟩
  intro args projected
  simpa [initializeProjected, projected] using refused

theorem extra_refused (raw wire : Json) (ok : checked raw = Bool.true)
    (seed : Fin 65536) (field : wire.getObjVal? "seedValue" = .ok (.str (toString seed.val)))
    (extra : String × Json) (rest : Arguments) :
    initializeProjected raw wire = some (slots seed) ∧
    initializeState raw (arguments seed.val ++ extra :: rest) = none := by
  refine ⟨(SDKInitializerABI.initialize_iff raw wire ok _).mpr
    ⟨seed, (SDKInitializerABI.decode_iff wire seed).mpr field, rfl⟩, ?_⟩
  cases init : initializeState raw (arguments seed.val ++ extra :: rest) with
  | none => rfl
  | some after =>
    obtain ⟨n, eq⟩ := (native_iff raw ok _).mp ⟨after, init⟩
    simp [arguments] at eq

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``projected_iff, ``native_iff, ``readback_slots, ``agreement,
      ``malformed_refused, ``extra_refused] do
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

end Noctium.SDKConstructorConformance
