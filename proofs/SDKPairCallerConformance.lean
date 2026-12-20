import proofs.SDKPairLinkedFrame
import proofs.SDKScalarABI

/-! PairCaller.forward inspects one claim. A checked continuation gives an
independent callee run. Neither step executes a foreign dispatch. -/
namespace Noctium.SDKPairCallerConformance

open Lean Verification NativeRelation SDKPairComposition SDKPairCallerVerification
open SDKPairCallerImpact (Matches trace Trace)
open SDKPairCallerReconstruction (encode decodeInputs decode_encode)
open SDKPairNativeJoin (Frame check emit request)
open SDKScalarABI (decimal parseByte parse_decimal)

/-- After record projection, the public input is empty. Route comes from
state. The scalar flag is a JSON Boolean, unlike a struct member. -/
structure Wire where
  opening : String
  requestAmount : String
  requestOkay : _root_.Bool
  expected : String
  kind : String
  values : List Nat
  deriving DecidableEq

def project (pub priv state : Json) : Option Wire := do
  let _ ← pub.getObj?.toOption
  let route ← (state.getObjVal? "route").toOption
  return ⟨← (priv.getObjValAs? String "opening").toOption,
    ← (priv.getObjValAs? String "requestAmount").toOption,
    ← (priv.getObjValAs? _root_.Bool "requestOkay").toOption,
    ← (priv.getObjValAs? String "expected").toOption,
    ← (route.getObjValAs? String "kind").toOption,
    ← (route.getObjValAs? (List Nat) "values").toOption⟩

def canonical (route : List Nat) (f : Forward) : Wire :=
  ⟨toString f.opening.val, decimal f.request.amount, f.request.okay, decimal f.expected,
    "bytes", route⟩

private instance (route : List Nat) : Decidable (Address route) := by
  unfold Address
  infer_instance

def decode (wire : Option Wire) : Option (List Nat × Forward) := do
  let w ← wire
  let n ← ImpactDecimal.parseCanonical w.opening
  if h : n < Field.modulus then
    let a ← parseByte w.requestAmount
    let x ← parseByte w.expected
    let f : Forward := ⟨⟨n, h⟩, ⟨a, w.requestOkay⟩, x⟩
    if Address w.values ∧ w = canonical w.values f then some (w.values, f) else none
  else none

theorem decode_iff (wire : Option Wire) (route : List Nat) (f : Forward) :
    decode wire = some (route, f) ↔ Address route ∧ wire = some (canonical route f) := by
  constructor
  · cases wire with
    | none => simp [decode]
    | some w =>
      cases n : ImpactDecimal.parseCanonical w.opening with
      | none => simp [decode, n]
      | some v =>
        by_cases h : v < Field.modulus
        · cases a : parseByte w.requestAmount with
          | none => simp [decode, n, a]
          | some amount =>
            cases x : parseByte w.expected with
            | none => simp [decode, n, a, x]
            | some expected =>
              simp only [decode, n, h, a, x, dite_eq_left, Option.bind_eq_bind, Option.bind_some]
              split
              · rename_i ok
                intro eq
                cases eq
                exact ⟨ok.1, congrArg some ok.2⟩
              · simp
        · simp [decode, n, h]
  · rintro ⟨ok, rfl⟩
    simp only [decode, canonical, ImpactDecimal.parseCanonical_toString, f.opening.isLt,
      parse_decimal, ok, Option.bind_eq_bind, Option.bind_some, dite_eq_left, and_self, ite_true]

/-- Malformed projections fail before inspection. A decoded inspection
has no observation exactly when the oracle fails or reports a non-field value. -/
theorem refused (wire : Option Wire) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    (decode wire >>= fun (route, f) => (evaluate ctx f route).toOption) = none ↔
      ∀ route f, (Address route ∧ wire = some (canonical route f)) →
        ¬ ∃ d, ctx.transientHash f.fields = .ok d ∧ d < Field.modulus := by
  simp only [← decode_iff]
  cases dec : decode wire with
  | none => simp
  | some pair =>
    obtain ⟨route, f⟩ := pair
    have ok := ((decode_iff _ _ _).mp dec).1
    constructor
    · intro empty r g same
      cases same
      rintro ⟨d, eq, bound⟩
      have success := (accepted ctx modulus f route ok route operation d).mpr ⟨rfl, rfl, eq, bound⟩
      simp [success, Except.toOption] at empty
    · intro failed
      have bad := failed route f rfl
      cases ev : evaluate ctx f route with
      | error => simp [ev, Except.toOption]
      | ok obs =>
        obtain ⟨target, op, d⟩ := obs
        exact (bad ⟨d, ((accepted ctx modulus f route ok target op d).mp ev).2.2⟩).elim

theorem agreement (wire : Option Wire) (route : List Nat) (f : Forward)
    (decoded : decode wire = some (route, f)) (plan call : Json) (matched : Matches plan)
    (checked : SDKPairCallerRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    caller.returns = [] ∧ decodeInputs (encode route f) = some (route, f) ∧
    (privateFields f).map Fin.val = f.fields ∧
    caller.run ctx f.env (routeState route) =
      .error "reference evaluator does not execute cross-contract claims" ∧
    (∀ obs : Trace, Inspected plan call hash route f obs ↔
      obs = trace route (hash (privateFields f))) ∧
    (HashAgrees ctx hash f ↔ ∃ obs : Trace, Inspected plan call hash route f obs ∧
      evaluate ctx f route = .ok (obs.target, obs.selector, obs.commitment.val)) := by
  have ok := ((decode_iff _ _ _).mp decoded).1
  refine ⟨rfl, decode_encode route ok f, fields_exact f, dispatch_rejected ctx modulus f route ok,
    native_iff plan call matched checked hash route ok f, ?_⟩
  constructor
  · intro agrees
    have sat := (native_iff plan call matched checked hash route ok f _).mpr rfl
    exact ⟨_, sat, (soundness plan call matched checked hash ctx modulus route ok f agrees _ sat).1⟩
  · rintro ⟨obs, sat, inspected⟩
    rw [(native_iff plan call matched checked hash route ok f obs).mp sat] at inspected
    exact ((accepted ctx modulus f route ok _ _ _).mp inspected).2.2.1

/-- The caller tape pins the route and private arguments of any checked offer.
The single callee return belongs to the continuation, never to forward. -/
theorem continuation (wire : Option Wire) (route : List Nat) (f : Forward)
    (decoded : decode wire = some (route, f)) (hash offer : Hash) (t : Frame)
    (tape : t.callerTape = encode route f) (linked : check hash offer t = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) (old : Fin 256) :
    t.target = route ∧ t = emit route f (hash (privateFields f)) ∧
    t.returns = [SDKPairArgumentsVerification.embed f.expected] ∧
    SDKPairArgumentsVerification.subject.entry.run ctx (request f).env
      (SDKPairArgumentsVerification.ledger old) =
        .ok (SDKPairArgumentsVerification.result f.expected,
          SDKPairArgumentsVerification.ledger f.expected) := by
  have ok := ((decode_iff _ _ _).mp decoded).1
  obtain ⟨g, seen, _, _, _, source⟩ := SDKPairLinkedFrame.decoded_source linked
  rw [tape, decode_encode route ok f] at seen
  obtain ⟨target, rfl⟩ := Prod.mk.inj (Option.some.inj seen)
  obtain ⟨u, addr, shape, digest, _⟩ := SDKPairNativeJoin.reconstruct linked
  have same : encode route f = encode t.target u := tape.symm.trans (congrArg Frame.callerTape shape)
  have decodedTape := decode_encode route ok f
  rw [same, decode_encode _ addr _] at decodedTape
  have eq := (Prod.mk.inj (Option.some.inj decodedTape)).2
  subst u
  rw [← digest, ← target] at shape
  exact ⟨target.symm, shape, congrArg Frame.returns shape, source ctx modulus old⟩

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``decode_iff, ``refused, ``agreement, ``continuation] do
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

end Noctium.SDKPairCallerConformance
