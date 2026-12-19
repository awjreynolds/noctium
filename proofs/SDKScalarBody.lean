import proofs.SDKScalarSourceReconstruction

/-! A closed source fragment for the scalar witness export. The driver checks
the two declaration IDs, byte types, export target and visibility in syntax.
Here we reconstruct both bodies and provider signatures without quoting the
elaborated program. The parser and the decoder remain trusted. -/
namespace Noctium.SDKScalarBody

open Helpers SDKScalarVerification

inductive Operand where
  | one
  | ref (name : String)
  deriving DecidableEq

inductive Step where
  | stage (capability key : String) (value : Operand)
  | read (dest site providerName : String)
  | call (dest helper arg : String)
  | check (left : String) (right : Operand)
  | reply (site providerName arg : String)
  | result (name : String)
  deriving DecidableEq

structure Body where
  lookup : String × String × String × String
  cache : String × String × String × String
  fetch : String × String × List Step
  claim : String × String × String × List Step
  exportSpec : String × String × String
  deriving DecidableEq

def reviewed : Body := {
  lookup := ("lookup", "noctium.lookup.v1", "lookup", "seed")
  cache := ("cache", "private_state.read.v1", "private", "cache/last")
  fetch := ("fetch", "seed", [
    .read "previous" "read-cache" "cache",
    .check "previous" .one,
    .reply "fetch-value" "lookup" "seed"])
  claim := ("claim", "expected", "seed", [
    .stage "private" "cache/last" .one,
    .read "afterStage" "read-after-stage" "cache",
    .check "afterStage" .one,
    .call "first" "fetch" "seed",
    .call "second" "fetch" "seed",
    .check "first" (.ref "expected"),
    .check "second" (.ref "expected"),
    .stage "private" "cache/last" (.ref "second"),
    .result "expected"])
  exportSpec := ("scalar", "expected", "seed")
}

private def byte := ResultType.scalar (.uint 255)

def Operand.term : Operand → Term
  | .one => .uint 255 1
  | .ref name => .ref name

def Step.statement : Step → Statement
  | .stage cap key value => .stage cap key byte value.term
  | .read dest site providerName => .bind dest byte (.witnessCall site providerName [])
  | .call dest helper arg => .bind dest byte (.call helper [.ref arg])
  | .check left right => .assert (.eq (.ref left) right.term)
  | .reply site providerName arg => .return (some (.witnessCall site providerName [.ref arg]))
  | .result name => .return (some (.ref name))

def program (b : Body) : Program :=
  let (lookup, route, cap, arg) := b.lookup
  let (cache, readRoute, stateCap, key) := b.cache
  let (fetch, param, helper) := b.fetch
  let (claim, x, seed, body) := b.claim
  let (spec, publicName, privateName) := b.exportSpec
  { witnesses := [
      { name := lookup, operation := route, capability := cap,
        parameters := [{ name := arg, type := byte }], result := byte },
      { name := cache, operation := readRoute, capability := stateCap, privateKey := some key, result := byte }]
    declarations := [
      { id := ⟨0, 0⟩, name := fetch, parameters := [⟨param, .uint 255⟩],
        result := byte, body := helper.map Step.statement },
      { id := ⟨0, 1⟩, name := claim, parameters := [⟨x, .uint 255⟩, ⟨seed, .uint 255⟩],
        result := byte, body := body.map Step.statement }]
    exports := [{ name := spec, target := ⟨0, 1⟩, inputs := [
      ⟨publicName, .uint 255, .public, {}⟩, ⟨privateName, .uint 255, .private, {}⟩] }] }

/-- Include every field, including provider metadata, argument order and
visibility. A schedule alone would discard some of this information. -/
theorem exact_program : program reviewed = TypedWitness.scalarProgram := by
  with_unfolding_all rfl

theorem exact_schedule :
    SDKScalarElaboration.extract (program reviewed) = some SDKScalarElaboration.schedule := by
  rw [exact_program]
  exact SDKScalarElaboration.expanded

theorem success_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    SDKScalarSourceReconstruction.invoke SDKScalarSourceReconstruction.reviewed ctx r.env (ledger old) = some (.ok (out, after)) ↔
      ∃ n, SDKScalarElaboration.run (program reviewed) r = some (n, SDKScalarElaboration.writes n) ∧
        out = [("result", .uint 255 n.val)] ∧ after = ledger n := by
  rw [exact_program]
  exact SDKScalarSourceReconstruction.success_iff ctx modulus r old out after

theorem refusal_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    (SDKScalarSourceReconstruction.invoke SDKScalarSourceReconstruction.reviewed ctx r.env (ledger old)).map Except.toOption = some none ↔
      SDKScalarElaboration.run (program reviewed) r = none := by
  rw [exact_program]
  exact SDKScalarSourceReconstruction.refusal_iff ctx modulus r old

end Noctium.SDKScalarBody
