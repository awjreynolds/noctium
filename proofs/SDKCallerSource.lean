import proofs.SDKPairCallerVerification

/-! Fixed syntax of the private circuit and caller in contracts/WitnessSource.lean.
The syntax driver checks types, visibility, disclosure and list arities.
The reviewed selector uses the published claim bytes from the composition model.
No general parser or selector hashing correctness is assumed here. -/
namespace Noctium.SDKCallerSource

open SDKPairComposition

structure Fragment where
  scope : String
  circuitName : String
  opening : String
  requestAmount : String
  requestOkay : String
  expected : String
  contractName : String
  route : String
  entryName : String
  usesCircuit : String
  readCell : String
  binding : String
  target : String
  callee : String
  selector : String
  openingRef : String
  requestLabel : String
  amountRef : String
  okayRef : String
  expectedRef : String
  deriving BEq

def reviewed : Fragment :=
  ⟨"TypedWitness", "pairClaimInputs", "opening", "requestAmount", "requestOkay", "expected",
    "PairCaller", "route", "forward", "pairClaimInputs", "route", "target", "target",
    "PairCallArguments", "claim", "opening", "request", "requestAmount", "requestOkay", "expected"⟩

structure Locations where
  circuit : SourceSpan
  opening : SourceSpan
  amount : SourceSpan
  okay : SourceSpan
  expected : SourceSpan
  contract : SourceSpan
  route : SourceSpan
  entryLoc : SourceSpan
  readLoc : SourceSpan
  callLoc : SourceSpan
  disclosure : SourceSpan
  deriving Inhabited

def circuit (p : Fragment) (s : Locations) : Circuit := {
  name := p.scope ++ "." ++ p.circuitName
  inputs := [⟨p.opening, .native, .private, s.opening⟩,
    ⟨p.requestAmount, .uint 255, .private, s.amount⟩,
    ⟨p.requestOkay, .bool, .private, s.okay⟩,
    ⟨p.expected, .uint 255, .private, s.expected⟩]
  span := s.circuit }

def commitment (p : Fragment) (s : Locations) : Expr .native :=
  .disclose s.disclosure <|
    .letE "_noctium_call_0_0" (.ref (ty := .native) p.openingRef) <|
    .letE "_noctium_call_1_0" (.ref (ty := .uint 255) p.amountRef) <|
    .letE "_noctium_call_2_0" (.ref (ty := .bool) p.okayRef) <|
    .letE "_noctium_call_3_0" (.ref (ty := .uint 255) p.expectedRef) <|
    .transientHash (List.flatten [
      Expr.nativeCallFields (.ref (ty := .native) "_noctium_call_0_0"),
      Expr.nativeCallFields (.ref (ty := .uint 255) "_noctium_call_1_0"),
      Expr.nativeCallFields (.ref (ty := .bool) "_noctium_call_2_0"),
      Expr.nativeCallFields (.ref (ty := .uint 255) "_noctium_call_3_0")])

def interpret (p : Fragment) (s : Locations) : Option Contract := do
  guard (p.scope == "TypedWitness" && p.usesCircuit == p.circuitName &&
    p.readCell == p.route && p.target == p.binding)
  guard (p.callee == "PairCallArguments" && p.selector == "claim" && p.requestLabel == "request")
  guard (p.openingRef == p.opening && p.amountRef == p.requestAmount &&
    p.okayRef == p.requestOkay && p.expectedRef == p.expected)
  let op : Entrypoint := {
    name := p.entryName
    circuit := circuit p s
    effects := [.readCell p.readCell p.binding (.bytes 32),
      .claimContractCall (.ref p.target) (.bytes32Literal operation) (commitment p s)]
    effectGuards := [none, none]
    effectSpans := [s.readLoc, s.callLoc]
    span := s.entryLoc }
  return { name := p.scope ++ "." ++ p.contractName
           state := [{ name := p.route, kind := .cell (.bytes 32), span := s.route }]
           «constructor» := some {
             parameters := [⟨p.route, .scalar (.bytes 32)⟩]
             initializers := [⟨p.route, .scalar (.bytes 32), .scalar (.ref (ty := .bytes 32) p.route)⟩] }
           entrypoints := [op]
           span := s.contract }

theorem exact_declaration :
    ∃ s, circuit reviewed s = TypedWitness.pairClaimInputs ∧
      interpret reviewed s = some TypedWitness.PairCaller := by
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl⟩

def select (p : Fragment) (s : Locations) : Option Entrypoint := do
  let c ← interpret p s
  guard (c.name == "TypedWitness.PairCaller")
  let [op] := c.entrypoints.filter (·.name == "forward") | none
  return op

def observe (op : Entrypoint) (ctx : EvalContext) (f : Forward) (route : List Nat) :
    Except String SDKPairCallerVerification.Observation := do
  let [readOp, callOp] := op.effects | throw "expected read and claim"
  let outputs ← op.circuit.run ctx f.env
  let (env, _) ← runEffectWithEnv ctx readOp (outputs ++ f.env) (routeState route)
  inspect ctx env callOp

theorem inspection :
    ∃ s, interpret reviewed s = some TypedWitness.PairCaller ∧
      ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
      ∀ (f : Forward) (route : List Nat), Address route →
        (select reviewed s).map (fun op => observe op ctx f route) =
          some (claim ctx route operation [f.opening.val, f.request.amount.val,
            f.request.okay.toNat, f.expected.val]) := by
  obtain ⟨s, _, declared⟩ := exact_declaration
  refine ⟨s, declared, ?_⟩
  intro ctx modulus f route ok
  unfold select
  rw [declared]
  exact congrArg some (SDKPairCallerVerification.evaluation ctx modulus f route ok)

/-- The read completes before inspection. Preserve the resulting ledger even
when the hash oracle refuses or returns a noncanonical value. -/
def observeState (op : Entrypoint) (ctx : EvalContext) (f : Forward) (route : List Nat) :
    Except String (EvalEnv × LedgerState × Except String SDKPairCallerVerification.Observation) := do
  let [readOp, callOp] := op.effects | throw "expected read and claim"
  let outputs ← op.circuit.run ctx f.env
  let (env, after) ← runEffectWithEnv ctx readOp (outputs ++ f.env) (routeState route)
  return (env, after, inspect ctx env callOp)

theorem route_preserved :
    reviewed.scope ++ "." ++ reviewed.callee = SDKPairArgumentsVerification.subject.contract.name ∧
    reviewed.selector = SDKPairArgumentsVerification.subject.entry.name ∧
    ∃ s, interpret reviewed s = some TypedWitness.PairCaller ∧
      ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
      ∀ (f : Forward) (route : List Nat), Address route →
        (select reviewed s).map (fun op => observeState op ctx f route) =
          some (.ok (routed f route, routeState route,
            claim ctx route (EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name)
              [f.opening.val, f.request.amount.val, f.request.okay.toNat, f.expected.val])) := by
  obtain ⟨s, _, declared⟩ := exact_declaration
  refine ⟨rfl, rfl, s, declared, ?_⟩
  intro ctx modulus f route ok
  have selector : operation = EntryPointHash.hash SDKPairArgumentsVerification.subject.entry.name := by
    change operation = EntryPointHash.hash "claim"
    decide +kernel
  unfold select
  rw [declared, ← selector]
  change some (observeState caller ctx f route) = _
  unfold observeState
  change some ((caller.circuit.run ctx f.env) >>= _) = _
  rw [caller_run ctx modulus f]
  change some ((runEffectWithEnv ctx caller.effects[0] f.env (routeState route)) >>= _) = _
  rw [route_read ctx f route ok]
  change some (Except.ok (routed f route, routeState route,
    inspect ctx (routed f route) caller.effects[1])) = _
  rw [inspect_caller ctx modulus f route ok]
  rfl

theorem dispatch_rejected :
    ∃ s, interpret reviewed s = some TypedWitness.PairCaller ∧
      ∀ (ctx : EvalContext), ctx.modulus = Field.modulus →
      ∀ (f : Forward) (route : List Nat), Address route →
        (select reviewed s).map (fun op => op.run ctx f.env (routeState route)) =
          some (.error "reference evaluator does not execute cross-contract claims") := by
  obtain ⟨s, _, declared⟩ := exact_declaration
  refine ⟨s, declared, ?_⟩
  intro ctx modulus f route ok
  unfold select
  rw [declared]
  exact congrArg some (SDKPairCallerVerification.dispatch_rejected ctx modulus f route ok)

theorem crossed_arguments (s : Locations) :
    interpret { reviewed with amountRef := "expected", expectedRef := "requestAmount" } s = none := by
  with_unfolding_all rfl

open Lean
set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``exact_declaration, ``inspection, ``route_preserved, ``dispatch_rejected, ``crossed_arguments] do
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

end Noctium.SDKCallerSource
