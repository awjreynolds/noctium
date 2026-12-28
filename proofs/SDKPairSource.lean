import proofs.SDKPairArgumentsElaboration

/-! Interpret the two pair wrappers from contracts/WitnessSource.lean. The syntax
driver checks the shared export and both fragments. The circuit comparison
starts at typed IR and does not validate the general helper compiler. -/
namespace Noctium.SDKPairSource

open SDKPairWitnessVerification (Request ledger)
open SDKPairWitnessElaboration (frame)

structure Fragment where
  scope : String
  programName : String
  exportName : String
  circuitName : String
  contractName : String
  cellName : String
  bits : Nat
  entryName : String
  usesCircuit : String
  arguments : List String
  destination : String
  writeBits : Nat
  writeRef : String
  returns : List (String × Nat × Nat × String)
  deriving BEq

def «witness» : Fragment :=
  ⟨"TypedWitness", "pairProgram", "pair", "pairRelation", "PairWitness", "total", 8,
    "claim", "pairRelation", [], "total", 8, "result.amount", []⟩

def callArguments : Fragment :=
  { «witness» with
    contractName := "PairCallArguments"
    arguments := ["request"]
    returns := [("amount", 8, 8, "result.amount")] }

private def fits (value : Expr .native) (max : Nat) : Expr .bool :=
  let raw := Expr.select (.bool Bool.true) value (.native 0)
  .eq (.cast .native (.cast (.uint max) raw)) raw

private def narrow (name : String) : Expr (.uint 255) :=
  .cast (.uint 255) (.ref (ty := .native) name)

private def amount : Expr .native :=
  .letE "$helper9" (.ref (ty := .native) "$helper7")
    (.letE "$helper11" (narrow "$helper9") (.disclose {} (.ref "$helper9")))

private def okay : Expr .native :=
  .letE "$helper9" (.ref (ty := .native) "$helper7")
    (.letE "$helper10" (.ref (ty := .native) "$helper8")
      (.letE "$helper11" (narrow "$helper9") (.disclose {} (.ref "$helper10"))))

def circuit (name : String) : Circuit := {
  name
  inputs := [⟨"expected", .uint 255, .public, {}⟩,
    ⟨"request.amount", .native, .private, {}⟩, ⟨"request.okay", .native, .private, {}⟩,
    ⟨"$helper7", .native, .private, {}⟩, ⟨"$helper8", .native, .private, {}⟩]
  outputs := [⟨"result.amount", .native, amount, {}⟩, ⟨"result.okay", .native, okay, {}⟩]
  constraints := [fits (.ref "request.amount") 255, fits (.ref "request.okay") 1,
    fits (.ref "$helper7") 255, fits (.ref "$helper8") 1,
    .letE "$helper0" (.ref (ty := .uint 255) "expected")
      (.letE "$helper9" (.ref (ty := .native) "$helper7")
        (.eq (.eq (narrow "$helper9") (.ref "$helper0")) (.bool Bool.true))),
    .letE "$helper10" (.ref (ty := .native) "$helper8")
      (.eq (.cast .bool (.ref (ty := .native) "$helper10")) (.bool Bool.true)),
    fits amount 255, fits okay 1]
  privateOrigins := [("$helper7", .provider), ("$helper8", .provider)] }

theorem exact_circuit : circuit "TypedWitness.pairRelation" = TypedWitness.pairRelation := by
  with_unfolding_all rfl

structure Locations where
  contract : SourceSpan
  cellLoc : SourceSpan
  entryLoc : SourceSpan
  writeLoc : SourceSpan
  result : SourceSpan
  deriving Inhabited

private def view (name : String) : CallInputView :=
  ⟨name, [(name ++ ".amount", .uint 255), (name ++ ".okay", .bool)]⟩

def interpret (p : Fragment) (s : Locations) : Option Contract := do
  guard (p.scope == "TypedWitness" && p.programName == "pairProgram" && p.exportName == "pair")
  guard (p.circuitName == p.usesCircuit && p.bits == 8 && p.writeBits == p.bits &&
    p.cellName == p.destination && p.writeRef == "result.amount")
  guard (p.arguments == [] || p.arguments == ["request"])
  let views := p.arguments.map view
  let ty := Ty.uint (2 ^ p.bits - 1)
  let outputs ← p.returns.mapM fun (name, bits, castBits, ref) => do
    guard (bits == 8 && castBits == bits && ref == "result.amount")
    let outTy := Ty.uint (2 ^ bits - 1)
    pure (Output.mk name outTy (.cast outTy (.ref (ty := .native) ref)) s.result)
  let op : Entrypoint := {
    name := p.entryName
    circuit := circuit (p.scope ++ "." ++ p.circuitName)
    callInputs := views.flatMap fun v => v.fields.map Prod.fst
    callInputViews := views
    effects := [.writeCell p.destination ty (.cast ty (.ref (ty := .native) p.writeRef))]
    effectGuards := [none]
    returns := outputs
    span := s.entryLoc
    effectSpans := [s.writeLoc] }
  return { name := p.scope ++ "." ++ p.contractName
           state := [{name := p.cellName, kind := .cell ty, span := s.cellLoc}]
           «constructor» := some {}
           entrypoints := [op]
           span := s.contract }

theorem exact_declaration :
    ∃ w a, interpret «witness» w = some TypedWitness.PairWitness ∧
      interpret callArguments a = some TypedWitness.PairCallArguments := by
  with_unfolding_all exact ⟨⟨_, _, _, _, {}⟩, ⟨_, _, _, _, _⟩, rfl, rfl⟩

def invoke (p : Fragment) (s : Locations) (ctx : EvalContext) (env : EvalEnv) (before : LedgerState) :
    Option (Except String (EvalEnv × LedgerState)) := do
  let c ← interpret p s
  let [op] := c.entrypoints.filter (·.name == "claim") | none
  return op.run ctx env before

theorem execution (s : Locations) (ctx : EvalContext) (env : EvalEnv) (before : LedgerState) :
    invoke «witness» s ctx env before = some (SDKPairWitnessVerification.subject.entry.run ctx env before) ∧
    invoke callArguments s ctx env before =
      some (SDKPairArgumentsVerification.subject.entry.run ctx env before) := by
  constructor <;> with_unfolding_all rfl

theorem refusal_iff (s : Locations) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) :
    let denied := ¬ ∃ r : Request, frame e a b c d = r.env ∧ r.valid
    ((∃ msg, invoke «witness» s ctx (frame e a b c d) (ledger old) = some (.error msg)) ↔ denied) ∧
    ((∃ msg, invoke callArguments s ctx (frame e a b c d) (ledger old) = some (.error msg)) ↔ denied) := by
  have both := execution s ctx (frame e a b c d) (ledger old)
  simp only [both.1, both.2, Option.some.injEq]
  refine ⟨⟨?_, ?_⟩, SDKPairArgumentsElaboration.rejection_iff ctx modulus e a b c d old⟩
  · rintro ⟨msg, failed⟩ ⟨r, same, valid⟩
    have success := (SDKPairWitnessVerification.accepted ctx modulus r old
      (SDKPairWitnessVerification.result r.expected) (ledger r.expected)).mpr ⟨valid, rfl, rfl⟩
    rw [same, success] at failed
    contradiction
  · intro denied
    cases ran : SDKPairWitnessVerification.subject.entry.run ctx (frame e a b c d) (ledger old) with
    | error msg => exact ⟨msg, rfl⟩
    | ok pair =>
      obtain ⟨out, after⟩ := pair
      obtain ⟨r, same, valid, _⟩ := (SDKPairWitnessElaboration.run_iff ctx modulus
        e a b c d old out after).mp ran
      exact (denied ⟨r, same, valid⟩).elim

end Noctium.SDKPairSource
