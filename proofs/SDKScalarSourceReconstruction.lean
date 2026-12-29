import proofs.SDKScalarElaboration

/-! The witness export and single-cell contract in contracts/WitnessSource.lean.
The syntax driver compares both commands with `reviewed`. The helper bodies
start at the typed Program. This does not verify parsing or general lowering. -/
namespace Noctium.SDKScalarSourceReconstruction

open SDKScalarVerification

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
  destination : String
  resultName : String
  deriving BEq

def reviewed : Fragment :=
  ⟨"TypedWitness", "scalarProgram", "scalar", "scalarRelation", "ScalarWitness",
    "total", 8, "claim", "scalarRelation", "total", "result"⟩

/-- Rebuild the argument order, provenance and expression independently of
the quoted circuit. The only public input is the expected value. -/
def circuit (name : String) : Circuit := {
  name
  inputs := [
    ⟨"expected", .uint 255, .public, {}⟩, ⟨"seed", .uint 255, .private, {}⟩,
    ⟨"$helper3", .uint 255, .private, {}⟩, ⟨"$helper6", .uint 255, .private, {}⟩,
    ⟨"$helper9", .uint 255, .private, {}⟩, ⟨"$helper12", .uint 255, .private, {}⟩,
    ⟨"$helper15", .uint 255, .private, {}⟩]
  outputs := SDKScalarSource.modeledOutputs
  privateOrigins := [("$helper3", .privateState), ("$helper6", .privateState),
    ("$helper9", .provider), ("$helper12", .privateState), ("$helper15", .provider)]
}

/-- Interpret only a direct scalar export, one UInt8 cell and one write
of the circuit result. No effect, guard or return comes from the quote. -/
def interpret (p : Fragment) : Option Contract := do
  guard (p.scope == "TypedWitness" && p.programName == "scalarProgram" && p.exportName == "scalar")
  guard (p.usesCircuit == p.circuitName && p.bits == 8 && p.destination == p.cellName &&
    p.resultName == "result")
  let ty := Ty.uint (2 ^ p.bits - 1)
  let op : Entrypoint := {
    name := p.entryName
    circuit := circuit (p.scope ++ "." ++ p.circuitName)
    effects := [.writeCell p.destination ty (.ref p.resultName)]
    effectGuards := [none] }
  return { name := p.scope ++ "." ++ p.contractName
           state := [{ name := p.cellName, kind := .cell ty }]
           «constructor» := some {}
           entrypoints := [op] }

/-- Only the wrapper's diagnostic locations differ. Keep the complete circuit. -/
def eraseLocations (c : Contract) : Contract :=
  { c with
    span := {}
    state := c.state.map fun s => { s with span := {} }
    entrypoints := c.entrypoints.map fun e => { e with span := {}, effectSpans := [] } }

theorem exact_declaration :
    interpret reviewed = some (eraseLocations TypedWitness.ScalarWitness) := by
  with_unfolding_all rfl

/-- Selection failure is distinct from a selected entry refusing a frame. -/
def invoke (p : Fragment) (ctx : EvalContext) (env : EvalEnv) (initial : LedgerState) :
    Option (Except String (EvalEnv × LedgerState)) := do
  let c ← interpret p
  guard (c.name == "TypedWitness.ScalarWitness")
  let [op] := c.entrypoints.filter (·.name == "claim") | none
  return op.run ctx env initial

theorem execution (ctx : EvalContext) (env : EvalEnv) (initial : LedgerState) :
    invoke reviewed ctx env initial = some (subject.entry.run ctx env initial) := by
  unfold invoke
  rw [exact_declaration]
  with_unfolding_all rfl

theorem success_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    invoke reviewed ctx r.env (ledger old) = some (.ok (out, after)) ↔
      ∃ n, SDKScalarElaboration.run TypedWitness.scalarProgram r =
        some (n, SDKScalarElaboration.writes n) ∧
        out = [("result", .uint 255 n.val)] ∧ after = ledger n := by
  rw [execution, Option.some.injEq]
  exact SDKScalarElaboration.preservation ctx modulus r old out after

theorem refusal_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    (invoke reviewed ctx r.env (ledger old)).map Except.toOption = some none ↔
      SDKScalarElaboration.run TypedWitness.scalarProgram r = none := by
  rw [execution, SDKScalarElaboration.refused ctx modulus]
  cases subject.entry.run ctx r.env (ledger old) with
  | error => simp [Except.toOption]
  | ok pair =>
    cases pair
    simp [Except.toOption]

theorem crossed_entry (ctx : EvalContext) (env : EvalEnv) (initial : LedgerState) :
    invoke { reviewed with entryName := "inspect" } ctx env initial = none := by
  with_unfolding_all rfl

end Noctium.SDKScalarSourceReconstruction
