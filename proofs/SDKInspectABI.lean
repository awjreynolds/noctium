import proofs.SDKConstructorInspectOperation
import proofs.SDKInitializerRelation

/-! Generated ConstructorPreflight.inspect records after JSON parsing. Project
declared keys, including the empty private record. Reuse the initializer's
canonical UInt16 parser for each decimal field. -/
namespace Noctium.SDKInspectABI

open Lean Verification NativeRelation SDKConstructorInspectImpact
open SDKInitializerRelation (readSeed readSeed_iff plan arguments)
open SDKConstructorInspectVerification

private def flag (wire : Json) (key : String) : Option _root_.Bool :=
  match wire.getObjVal? key with
  | .ok (.bool b) => some b
  | _ => none

private def uint16 (wire : Json) (key : String) : Option (Fin 65536) := do
  let value ← (wire.getObjVal? key).toOption
  readSeed plan.parameter [(plan.parameter, value)]

private theorem flag_iff (wire : Json) (key : String) (b : _root_.Bool) :
    flag wire key = some b ↔ wire.getObjVal? key = .ok (.bool b) := by
  unfold flag
  cases wire.getObjVal? key with
  | error => simp
  | ok value => cases value <;> simp

private theorem uint16_iff (wire : Json) (key : String) (n : Fin 65536) :
    uint16 wire key = some n ↔ wire.getObjVal? key = .ok (.str (toString n.val)) := by
  unfold uint16
  cases wire.getObjVal? key with
  | error => simp [Except.toOption]
  | ok value =>
    change readSeed plan.parameter [(plan.parameter, value)] = some n ↔ _
    rw [readSeed_iff]
    simp [arguments, plan]

def encodePublic (allow : _root_.Bool) : Json := Json.mkObj [("allowCall", .bool allow)]
def encodePrivate : Json := Json.mkObj []
def encodeState (amount : Fin 65536) (spent : _root_.Bool) : Json :=
  Json.mkObj [("initialAmount", .str (toString amount.val)), ("spent", .bool spent)]
def encodeResult (amount : Fin 65536) : Json :=
  Json.mkObj [("amountResult", .str (toString amount.val))]

def decodePublic (wire : Json) := flag wire "allowCall"
def decodePrivate : Json → Option Unit
  | .obj _ => some ()
  | _ => none
def decodeState (wire : Json) : Option (Fin 65536 × _root_.Bool) := do
  return (← uint16 wire "initialAmount", ← flag wire "spent")
def decodeResult (wire : Json) := uint16 wire "amountResult"

theorem public_iff (wire : Json) (allow : _root_.Bool) :
    decodePublic wire = some allow ↔ wire.getObjVal? "allowCall" = .ok (.bool allow) :=
  flag_iff _ _ _

theorem private_iff (wire : Json) :
    decodePrivate wire = some () ↔ ∃ fields, wire = .obj fields := by
  cases wire <;> simp [decodePrivate]

theorem state_iff (wire : Json) (amount : Fin 65536) (spent : _root_.Bool) :
    decodeState wire = some (amount, spent) ↔
      wire.getObjVal? "initialAmount" = .ok (.str (toString amount.val)) ∧
      wire.getObjVal? "spent" = .ok (.bool spent) := by
  rw [← uint16_iff, ← flag_iff]
  unfold decodeState
  cases uint16 wire "initialAmount" <;> cases flag wire "spent" <;> simp

theorem result_iff (wire : Json) (amount : Fin 65536) :
    decodeResult wire = some amount ↔
      wire.getObjVal? "amountResult" = .ok (.str (toString amount.val)) :=
  uint16_iff _ _ _

theorem encode_roundtrip (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool) :
    decodePublic (encodePublic allow) = some allow ∧
    decodePrivate encodePrivate = some () ∧
    decodeState (encodeState amount spent) = some (amount, spent) ∧
    decodeResult (encodeResult amount) = some amount := by
  rw [public_iff, state_iff, result_iff]
  exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

theorem no_private_inputs :
    subject.entry.circuit.privateOrigins = [] ∧ subject.entry.callInputs = [] ∧
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("allowCall", .bool, .«public»)] := ⟨rfl, rfl, rfl⟩

/-- Model the successful result and successor records at the binding boundary.
The source and native relations below establish the transition independently. -/
def inspect (pub priv state : Json) : Option (Json × Json) := do
  let allow ← decodePublic pub
  let () ← decodePrivate priv
  let (amount, spent) ← decodeState state
  if allow && !spent then
    some (encodeResult amount, encodeState amount Bool.true)
  else none

theorem malformed_refused (pub priv state : Json)
    (bad : decodePublic pub = none ∨ decodePrivate priv = none ∨ decodeState state = none) :
    inspect pub priv state = none := by
  unfold inspect
  rcases bad with h | h | h <;> simp [h]

theorem agreement (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (pub priv state : Json) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (p : decodePublic pub = some allow) (q : decodePrivate priv = some ())
    (s : decodeState state = some (amount, spent)) (reply next : Json) :
    inspect pub priv state = some (reply, next) ↔
      subject.entry.run ctx (inputs allow) (ledger amount spent) =
        .ok (result amount, ledger amount Bool.true) ∧
      Accepted raw call hash allow amount spent (observed amount) (successor (embed amount)) ∧
      ReturnMatches (result amount) (observed amount).returns ∧
      reply = encodeResult amount ∧ next = encodeState amount Bool.true ∧
      decodeResult reply = some amount ∧ decodeState next = some (amount, Bool.true) := by
  rw [accepted ctx modulus, native_iff raw call matched checked]
  have round := encode_roundtrip allow amount Bool.true
  have returns : ReturnMatches (result amount) (observed amount).returns := rfl
  simp [inspect, p, q, s, returns]
  intro _ _
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, round.2.2.2, round.2.2.1⟩
  · rintro ⟨rfl, rfl, _, _⟩
    exact ⟨rfl, rfl⟩

theorem refused (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (pub priv state : Json) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (p : decodePublic pub = some allow) (q : decodePrivate priv = some ())
    (s : decodeState state = some (amount, spent))
    (denied : allow = Bool.false ∨ spent = Bool.true) :
    inspect pub priv state = none ∧
    (∀ out after, subject.entry.run ctx (inputs allow) (ledger amount spent) ≠ .ok (out, after)) ∧
    (∀ obs after, ¬ Accepted raw call hash allow amount spent obs after) := by
  cases allow <;> cases spent <;>
    simp [inspect, p, q, s, accepted ctx modulus, native_iff raw call matched checked] at *

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``source_layout, ``no_private_inputs, ``public_iff, ``private_iff, ``state_iff,
      ``result_iff, ``encode_roundtrip, ``malformed_refused, ``agreement, ``refused] do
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

end Noctium.SDKInspectABI
