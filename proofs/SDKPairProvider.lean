import proofs.SDKPairABI
import proofs.SDKPairObservers
import Noctium.Witness.Semantics

/-! Check the straight-line schedule of the declared pair helper and its
caller before interpreting it with typed requests and replies. The schedule
models one authorized provider and an initially empty invocation journal.
The erased program evaluates the stage operand without recording a write. -/
namespace Noctium.SDKPairProvider

open Lean Helpers
open SDKPairABI (Route decode pairRoute)
open SDKPairWitnessVerification (Request)
open SDKPairWitnessControl (Fields Observation fields interpret)

structure Schedule where
  site : String
  path : List DeclarationId
  route : Route
  privateStage : Option (String × String)

/-- Recognize the two actual helper bodies, including the reference passed
through both bindings and the order of the checks before the stage. -/
def extract (p : Program) : Option Schedule := do
  let [helper, claim] := p.declarations | none
  let [exported] := p.exports | none
  let [signature] := p.witnesses | none
  let [shape] := p.composites.structures | none
  let [expected, request] := claim.parameters | none
  let [parameter] := helper.parameters | none
  let [publicInput] := exported.inputs | none
  let [privateInput] := exported.compositeInputs | none
  let [argument] := signature.parameters | none
  let pair := ResultType.composite TypedWitness.pairType
  guard (exported.name == "pair" && exported.target == claim.id &&
    claim.name == "claimPair" && helper.name == "fetchPair" && claim.id != helper.id)
  guard (shape.id == "TypedWitness.Pair" &&
    shape.fields.map (fun f => (f.name, f.type)) ==
      [("amount", .scalar (.uint 255)), ("okay", .scalar .bool)])
  guard (expected.name == "expected" && request.name == "request" && parameter.name == "request" &&
    claim.parameterType expected == .scalar (.uint 255) &&
    claim.parameterType request == pair && helper.parameterType parameter == pair &&
    claim.result == pair && helper.result == pair)
  guard (publicInput.name == expected.name && publicInput.ty == .uint 255 &&
    publicInput.visibility == .public && privateInput.name == request.name &&
    privateInput.type == TypedWitness.pairType && privateInput.visibility == .private)
  guard (argument.name == "request" && argument.type == pair &&
    signature.result == pair && signature.privateKey.isNone)
  let [.return (some (.witnessCall site witnessName [.ref sent]))] := helper.body | none
  let [.bind answer bindType (.call called [.ref forwarded]),
      .assert (.eq (.project (.ref checkedAmount) (.field "amount")) (.ref checkedExpected)),
      .assert (.project (.ref checkedFlag) (.field "okay")),
      statement,
      .return (some (.disclose _ (.ref disclosed)))] := claim.body | none
  guard (witnessName == signature.name && sent == parameter.name &&
    called == helper.name && forwarded == request.name && bindType == pair)
  guard (answer == "answer" && checkedAmount == answer && checkedExpected == expected.name &&
    checkedFlag == answer && disclosed == answer)
  let privateStage ← match statement with
    | .stage capability key (.scalar (.uint 255)) (.project (.ref value) (.field "amount")) => do
      guard (value == answer)
      some (some (capability, key))
    | .evaluate (.project (.ref value) (.field "amount")) => do
      guard (value == answer)
      some none
    | _ => none
  return ⟨site, [claim.id, helper.id], ⟨signature.name, signature.operation, signature.capability⟩,
    privateStage⟩

def sourceSchedule : Schedule :=
  ⟨"fetch-pair", [⟨0, 1⟩, ⟨0, 0⟩], pairRoute, some ("private", "cache/last")⟩

theorem source_schedule : extract TypedWitness.pairProgram = some sourceSchedule := by
  with_unfolding_all rfl

theorem erased_schedule :
    extract (Witness.eraseProgram TypedWitness.pairProgram) =
      some {sourceSchedule with privateStage := none} := by
  change extract {TypedWitness.pairProgram with
    declarations := (Witness.eraseProgram TypedWitness.pairProgram).declarations} = _
  rw [Witness.Semantics.eraseProgram_uses_eraseStages]
  simp only [TypedWitness.pairProgram, List.map_cons, List.map_nil, Witness.eraseStages]
  with_unfolding_all rfl

structure Callback where
  site : String
  path : List DeclarationId
  route : Route
  arguments : List Fields

/-- The extracted call occurs before the two reply assertions. -/
def providerRequest (p : Program) (r : Request) : Option Callback := do
  let schedule ← extract p
  return ⟨schedule.site, schedule.path, schedule.route, [fields r.request]⟩

private instance (r : Request) : Decidable r.valid := by
  unfold SDKPairWitnessVerification.Request.valid
  infer_instance

def observe (p : Program) (r : Request) : Option Observation := do
  let schedule ← extract p
  let seen : Observation := ⟨fields r.request, fields r.answer, none, []⟩
  if r.valid then
    return {
      seen with
      disclosed := some (fields r.answer)
      writes := schedule.privateStage.toList.map fun (_, key) => (key, r.answer.amount)
    }
  else return seen

theorem source_observation (r : Request) :
    providerRequest TypedWitness.pairProgram r =
      some ⟨"fetch-pair", [⟨0, 1⟩, ⟨0, 0⟩], pairRoute, [fields r.request]⟩ ∧
    observe TypedWitness.pairProgram r = some (interpret r) := by
  refine ⟨by rw [providerRequest, source_schedule] <;> rfl, ?_⟩
  rw [observe, source_schedule]
  by_cases valid : r.valid
  · simp [valid, SDKPairWitnessControl.successful r valid, sourceSchedule, fields, valid.1, valid.2]
  · simp [valid, SDKPairWitnessControl.refused r valid]

theorem erased_observation (r : Request) :
    providerRequest (Witness.eraseProgram TypedWitness.pairProgram) r =
      providerRequest TypedWitness.pairProgram r ∧
    observe (Witness.eraseProgram TypedWitness.pairProgram) r =
      some {interpret r with writes := []} := by
  refine ⟨by rw [providerRequest, erased_schedule, providerRequest, source_schedule] <;> rfl, ?_⟩
  rw [observe, erased_schedule]
  by_cases valid : r.valid
  · simp [valid, SDKPairWitnessControl.successful r valid, fields, valid.1, valid.2]
  · simp [valid, SDKPairWitnessControl.refused r valid]

def observeDecoded (p : Program) (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) : Option Observation := do
  let r ← decode publicInput privateInput route providerArgs providerReply
  observe p r

theorem decoded_observation (publicInput privateInput : Json) (route : Route)
    (providerArgs providerReply : Json) (r : Request)
    (decoded : decode publicInput privateInput route providerArgs providerReply = some r) :
    observeDecoded TypedWitness.pairProgram publicInput privateInput route providerArgs providerReply =
      some (interpret r) ∧
    observeDecoded (Witness.eraseProgram TypedWitness.pairProgram)
      publicInput privateInput route providerArgs providerReply = some {interpret r with writes := []} := by
  unfold observeDecoded
  rw [decoded]
  exact ⟨(source_observation r).2, (erased_observation r).2⟩

/-- The two encoded frames share the public input. Provider observation
equality checks both private pairs. Staged journal equality checks whether
both replies are valid or both replies are invalid. -/
theorem decoded_observers_iff (publicInput privateA privateB : Json) (routeA routeB : Route)
    (argsA replyA argsB replyB : Json) (a b : Request)
    (left : decode publicInput privateA routeA argsA replyA = some a)
    (right : decode publicInput privateB routeB argsB replyB = some b) :
    let observedA := observeDecoded TypedWitness.pairProgram publicInput privateA routeA argsA replyA
    let observedB := observeDecoded TypedWitness.pairProgram publicInput privateB routeB argsB replyB
    (observedA.map Observation.providerView = observedB.map Observation.providerView ↔
      fields a.request = fields b.request ∧ fields a.answer = fields b.answer) ∧
    (observedA.map Observation.writes = observedB.map Observation.writes ↔ (a.valid ↔ b.valid)) := by
  have expectedA := (SDKPairABI.frame_fields_iff _ _ _ _ _ _).mp left |>.1
  have expectedB := (SDKPairABI.frame_fields_iff _ _ _ _ _ _).mp right |>.1
  have same := congrArg SDKScalarABI.parseByte (Option.some.inj (expectedA.symm.trans expectedB))
  rw [SDKScalarABI.parse_decimal, SDKScalarABI.parse_decimal] at same
  dsimp only
  rw [(decoded_observation _ _ _ _ _ _ left).1, (decoded_observation _ _ _ _ _ _ right).1]
  simp only [Option.map_some, Option.some.injEq]
  exact ⟨SDKPairObservers.provider_iff a b, (SDKPairObservers.stages_iff a b (Option.some.inj same)).2⟩

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``source_schedule, ``erased_schedule, ``source_observation, ``erased_observation,
      ``decoded_observation, ``decoded_observers_iff] do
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

end Noctium.SDKPairProvider
