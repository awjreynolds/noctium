import proofs.SDKScalarBody
import proofs.SDKScalarCompilerAgreement

/-! One direct witness registration in contracts/WitnessSource.lean. The body
and wrapper syntax decoders remain trusted. The executable gate runs the
same Witness.compile call as registerWitnessCircuit, plus replay admission.
The compiler contains partial definitions, so the kernel checks the
equivalence below and the driver evaluates the closed gate separately.
Refusal here means no successful canonical frame. Stages are source writes,
not durable private commits or ledger call arguments. -/
namespace Noctium.SDKScalarRegistration

open SDKScalarVerification (Request subject ledger)
open SDKScalarElaboration (extract schedule writes)
open SDKScalarControlElaboration (projectCall)

/-- Compare the qualified name too. Replay alone normalizes the name. -/
def matchesRegistration (c : Witness.Compiled) : _root_.Bool :=
  decide (c.circuit.name = subject.entry.circuit.name) &&
    SDKScalarCompilerAgreement.agrees c.circuit && SDKScalarReplay.callsOK c.calls

/-- The standalone call rows omit argument expressions. Check the host
functions and both stages after binding the registered program to claim. -/
def bindClaim (c : Witness.Compiled) : Except Diagnostic Witness.Compiled := do
  let relation ← Backend.Zkir.lowerEntrypoint TypedWitness.ScalarWitness.state
    {subject.entry with circuit := c.circuit}
  Witness.bindEntrypoint c relation "TypedWitness.ScalarWitness" "claim"
    "TypedWitness.ScalarWitness.claim.zkir" "midnight-ledger-10-zkir-4.0.0-rc.2"

def boundOK (c : Witness.Compiled) : _root_.Bool :=
  match bindClaim c with
  | .ok linked => SDKScalarControl.checked linked.plan
  | .error _ => Bool.false

def checked : _root_.Bool :=
  SDKScalarCompilerAgreement.checked &&
    match Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" "" with
    | .ok c => matchesRegistration c && boundOK c
    | .error _ => Bool.false

/-- The full circuit, ordered external inputs and fresh result slots come
from registration. The selected wrapper supplies its own named ledger effect.
The independent schedule accounts for the seed arguments and both stages. -/
def Preservation : Prop :=
  checked = Bool.true ↔
    let p := SDKScalarBody.program SDKScalarBody.reviewed
    let wrapper := SDKScalarSourceReconstruction.reviewed
    p = TypedWitness.scalarProgram ∧
    SDKScalarSourceReconstruction.interpret wrapper =
      some (SDKScalarSourceReconstruction.eraseLocations TypedWitness.ScalarWitness) ∧
    extract p = some schedule ∧
    ∃ (c : Witness.Compiled) (a : Witness.Semantics.NativeAdmission) (linked : Witness.Compiled),
      Witness.compile p "scalar" "TypedWitness.scalarRelation" "" = .ok c ∧
      Witness.Semantics.admitNativeReplay {} p "scalar" = .ok a ∧
      bindClaim c = .ok linked ∧ SDKScalarControl.checked linked.plan = Bool.true ∧
      c.circuit = TypedWitness.scalarRelation ∧ c.circuit = subject.entry.circuit ∧
      {a.host.circuit with name := c.circuit.name} = c.circuit ∧
      SDKScalarReplay.callsOK c.calls = Bool.true ∧
      p.exports.map (·.inputs) = [c.circuit.inputs.take 2] ∧
      subject.entry.callInputs = [] ∧ subject.entry.returns = [] ∧
      ∀ (r : Request),
        (c.circuit.inputs.map Input.name).zip
          ([r.expected, r.seed, r.staged, r.firstRead, r.firstLookup, r.secondRead,
            r.secondLookup].map fun x => Value.uint 255 x.val) = r.env ∧
        (extract p).map (fun t => t.1.filterMap (projectCall r)) =
          some (SDKScalarControl.providerTrace r.seed) ∧
        (∀ n journal, SDKScalarElaboration.run p r = some (n, journal) ↔
          r.valid ∧ n = r.expected ∧ journal = writes r.expected) ∧
        (∀ n trace journal,
          SDKScalarControl.run linked.plan r = some (.completed trace journal n) ↔
            SDKScalarElaboration.run p r = some (n, writes n) ∧
              trace = SDKScalarControl.providerTrace r.seed ∧ journal = [("cache/last", n)]) ∧
        (SDKScalarElaboration.run p r = none ↔
          (∃ trace site, SDKScalarControl.run linked.plan r =
            some (.waiting trace SDKScalarControl.afterFirstStage site)) ∨
          (SDKScalarControl.run linked.plan r = some (.failed (SDKScalarControl.providerTrace r.seed)) ∧
            (SDKScalarControl.run linked.plan r).map SDKScalarControl.Outcome.invocationWrites = some [])) ∧
        ∀ (ctx : EvalContext), ctx.modulus = Field.modulus → ∀ (old : Fin 256),
          let result := {subject.entry with circuit := c.circuit}.run ctx r.env (ledger old)
          SDKScalarSourceReconstruction.invoke wrapper ctx r.env (ledger old) = some result ∧
          SDKScalarCompilerAgreement.run ctx r old = result ∧
          (∀ out after, result = .ok (out, after) ↔
            ∃ n, SDKScalarElaboration.run p r = some (n, writes n) ∧
              out = [("result", .uint 255 n.val)] ∧ after = ledger n) ∧
          (result.toOption = none ↔ SDKScalarElaboration.run p r = none)

end Noctium.SDKScalarRegistration
