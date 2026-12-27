import proofs.SDKInitializerElaboration

/-! Fixed interpretation of the two reviewed commands in tests/ConstructorPreflight.lean.
The syntax check supplies the token stream. This models no other grammar. -/
namespace Noctium.SDKConstructorSource

open SDKConstructorInspectVerification (subject ledger)
open SDKInitializerElaboration (Binds)

def reviewedTokens : List String :=
  ["noctium_circuit", "constructorPreflightInputs", "where",
   "public", "allowCall", ":", "Bool",
   "assert", "eq(", "allowCall", ",", "true", ")", ",", "\"allowCall must be true\"", "end",
   "noctium_contract", "ConstructorPreflight", "where",
   "sealed", "cell", "initialAmount", ":", "UInt", "16",
   "cell", "spent", ":", "Bool",
   "constructor", "(", "seedValue", ":", "UInt", "16", ")", "where",
   "initialize", "initialAmount", ":=", "disclose(", "seedValue", ")",
   "initialize", "spent", ":=", "false", "end",
   "entry", "inspect", "uses", "constructorPreflightInputs", "where",
   "read", "initialAmount", "as", "observedAmount",
   "read", "spent", "as", "wasSpent",
   "assert", "eq(", "wasSpent", ",", "false", ")", ",", "\"wasSpent must be false\"",
   "write", "spent", ":=", "true",
   "return", "amountResult", ":", "UInt", "16", ":=", "observedAmount", "end", "end"]

structure Locations where
  circuit : SourceSpan
  input : SourceSpan
  contract : SourceSpan
  amount : SourceSpan
  spent : SourceSpan
  disclosure : SourceSpan
  entryLoc : SourceSpan
  firstRead : SourceSpan
  secondRead : SourceSpan
  guardSpan : SourceSpan
  writeLoc : SourceSpan
  result : SourceSpan
  deriving Inhabited

def circuit (s : Locations) : Circuit := {
  name := "constructorPreflightInputs"
  inputs := [⟨"allowCall", .bool, .public, s.input⟩]
  constraints := [.eq (.ref "allowCall") (.bool Bool.true)]
  span := s.circuit }

def inspect (s : Locations) : Entrypoint := {
  name := "inspect"
  circuit := circuit s
  effects := [.readCell "initialAmount" "observedAmount" (.uint 65535),
    .readCell "spent" "wasSpent" .bool,
    .require (.eq (.ref "wasSpent") (.bool Bool.false)),
    .writeCell "spent" .bool (.bool Bool.true)]
  returns := [⟨"amountResult", .uint 65535, .ref "observedAmount", s.result⟩]
  span := s.entryLoc
  effectSpans := [s.firstRead, s.secondRead, s.guardSpan, s.writeLoc]
  effectGuards := [none, none, none, none] }

def interpret (tokens : List String) (s : Locations) : Option Contract := do
  guard (tokens == reviewedTokens)
  return {
    name := "ConstructorPreflight"
    state := [{ name := "initialAmount", kind := .cell (.uint 65535), «sealed» := Bool.true,
                span := s.amount }, { name := "spent", kind := .cell .bool, span := s.spent }]
    «constructor» := some {
      parameters := [⟨"seedValue", .scalar (.uint 65535)⟩]
      initializers := [
        ⟨"initialAmount", .scalar (.uint 65535),
          .scalar (.disclose s.disclosure (.ref (ty := .uint 65535) "seedValue"))⟩,
        ⟨"spent", .scalar .bool, .scalar (.bool Bool.false)⟩] }
    entrypoints := [inspect s]
    span := s.contract }

theorem unreviewed (tokens : List String) (s : Locations) (other : tokens ≠ reviewedTokens) :
    interpret tokens s = none := by
  simp [interpret, other, guard]

theorem exact_declaration :
    ∃ s, circuit s = constructorPreflightInputs ∧
      interpret reviewedTokens s = some ConstructorPreflight := by
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, rfl, rfl⟩

def invoke (tokens : List String) (s : Locations) (ctx : EvalContext) (env : EvalEnv) (before : LedgerState) :
    Option (Except String (EvalEnv × LedgerState)) := do
  let c ← interpret tokens s
  let [op] := c.entrypoints.filter (·.name == "inspect") | none
  return op.run ctx env before

theorem execution :
    ∃ s, interpret reviewedTokens s = some ConstructorPreflight ∧
      ∀ (ctx : EvalContext) (env : EvalEnv) (before : LedgerState),
        invoke reviewedTokens s ctx env before = some (subject.entry.run ctx env before) := by
  obtain ⟨s, _, declared⟩ := exact_declaration
  refine ⟨s, declared, ?_⟩
  intro ctx env before
  unfold invoke
  rw [declared]
  rfl

def initializeSource (tokens : List String) (ctx : EvalContext) (env : EvalEnv) :
    Except String LedgerState := do
  let some ctor := (interpret tokens default).bind (·.constructor) | throw "missing constructor"
  ctor.initializers.foldlM (fun state item => do
    let .scalar (ty := ty) expr := item.value | throw "expected scalar initializer"
    let value ← expr.eval ctx env
    pure {state with cells := (item.state, Value.pack ty value) :: state.cells}) {}

theorem initialization (ctx : EvalContext) (env : EvalEnv) :
    initializeSource reviewedTokens ctx env = SDKInitializerElaboration.run ctx env := by
  with_unfolding_all rfl

theorem initialized_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) (after : LedgerState) :
    initializeSource reviewedTokens ctx env = .ok after ↔
      ∃ n : Fin 65536, Binds env n ∧ after = ledger n Bool.false ∧
        ∀ m, Binds env m → m = n := by
  rw [initialization, SDKInitializerElaboration.run_iff ctx modulus]

theorem rejected_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) :
    (∃ message, initializeSource reviewedTokens ctx env = .error message) ↔ ¬ ∃ n, Binds env n := by
  rw [initialization, SDKInitializerElaboration.rejection_iff ctx modulus]

open Lean
set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``unreviewed, ``exact_declaration, ``execution, ``initialization,
      ``initialized_iff, ``rejected_iff] do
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

end Noctium.SDKConstructorSource
