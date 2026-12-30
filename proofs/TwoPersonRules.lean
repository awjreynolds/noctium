import proofs.EitherKeyRules

namespace TwoPersonRules

open Noctium (Contract Entrypoint LedgerState)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash bit)
open Noctium.EffectCall (Machine execute published returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open Noctium.Zkir.Constraint (Holds)
open EitherKeyRules (Bytes32 CodeHash context bytesCell flagCell secretTape
  View viewOf Run)

structure State where
  A : Bytes32
  B : Bytes32
  approvedA : Bool
  approvedB : Bool

def start (A B : Bytes32) : State := ⟨A, B, false, false⟩

def released (s : State) : Bool := s.approvedA && s.approvedB

inductive Owner where
  | a
  | b
  deriving DecidableEq

def eligible (s : State) (digest : Bytes32) : Owner → Prop
  | .a => digest = s.A ∧ s.approvedA = false
  | .b => digest = s.B ∧ s.approvedB = false

def mark (s : State) : Owner → State
  | .a => {s with approvedA := true}
  | .b => {s with approvedB := true}

def Installs (A B : Bytes32) (s : State) : Prop := A ≠ B ∧ s = start A B

def Approves (s : State) (digest : Bytes32) (t : State) (answer : Bool) : Prop :=
  ∃ who, eligible s digest who ∧ t = mark s who ∧ answer = released t

structure Names where
  a : String
  b : String
  flagA : String
  flagB : String
  hashA : String
  hashB : String
  code : String

def arguments (n : Names) (code : Bytes32) : Noctium.EvalEnv := [(n.code, code.value)]

structure Interface (n : Names) (contract : Contract) : Prop where
  distinct : [n.a, n.b, n.flagA, n.flagB].Nodup ∧ n.hashA ≠ n.hashB
  state : contract.state.map (fun d => (d.name, d.kind)) =
    [(n.a, .cell (.bytes 32)), (n.b, .cell (.bytes 32)),
      (n.flagA, .cell .bool), (n.flagB, .cell .bool)]
  constructor : contract.constructor.map (fun c => (c.parameters.map fun p => (p.name, p.type),
    c.witness.isSome)) = some ([(n.hashA, .scalar (.bytes 32)), (n.hashB, .scalar (.bytes 32))],
      false)
  exports : contract.entrypoints.map (·.name) = ["approve"]
  inputs : ∀ entry ∈ contract.entrypoints,
    entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [(n.code, .bytes 32, .private)]
  promoted : ∀ entry ∈ contract.entrypoints, entry.callInputs = [] ∧
    entry.callInputViews.length = 0
  returns : ∀ entry ∈ contract.entrypoints, entry.returns.map (·.ty) = [.bool] ∧
    entry.returnViews.length = 0 ∧ entry.circuit.outputs.length = 0 ∧
    entry.continuations.length = 0

def Stores (n : Names) (before : LedgerState) (s : State) : Prop :=
  before.cells.length = 4 ∧ before = {cells := before.cells} ∧
  before.cells.lookup n.a = some s.A.value ∧ before.cells.lookup n.b = some s.B.value ∧
    before.cells.lookup n.flagA = some (.bool s.approvedA) ∧
    before.cells.lookup n.flagB = some (.bool s.approvedB)

def FirstState (n : Names) (contract : Contract) : Prop :=
  ∀ ctor, contract.constructor = some ctor → ∀ (H : CodeHash) (A B : Bytes32),
    let result := ctor.run (context H) [(n.hashA, A.value), (n.hashB, B.value)] contract.state
    (A = B → ∃ reason, result = .error reason) ∧
    (A ≠ B → ∃ made, result = .ok made ∧ Stores n made (start A B))

def SourceAccepts (n : Names) (entry : Entrypoint) : Prop :=
  ∀ H s before args, Stores n before s → s.A ≠ s.B →
    ((∃ result, entry.run (context H) args before = .ok result) ↔
      ∃ code who, args = arguments n code ∧ eligible s (H code) who)

def SourceSuccess (n : Names) (entry : Entrypoint) : Prop :=
  ∀ H s before args outputs after, Stores n before s → s.A ≠ s.B →
    entry.run (context H) args before = .ok (outputs, after) →
    ∃ code t answer, args = arguments n code ∧ Approves s (H code) t answer ∧
      outputs.map Prod.snd = [.bool answer] ∧ Stores n after t

def settled (entry : Entrypoint) (H : CodeHash) (args : Noctium.EvalEnv) (before : LedgerState) :
    LedgerState :=
  match entry.run (context H) args before with
  | .ok (_, after) => after
  | .error _ => before

def SourceRefusal (n : Names) (entry : Entrypoint) : Prop :=
  ∀ H s before args, Stores n before s → s.A ≠ s.B →
    (∀ code who, args = arguments n code → ¬ eligible s (H code) who) →
    settled entry H args before = before

structure SourceRules (n : Names) (contract : Contract) : Prop where
  interface : Interface n contract
  firstState : FirstState n contract
  accepts : ∀ entry ∈ contract.entrypoints, SourceAccepts n entry
  success : ∀ entry ∈ contract.entrypoints, SourceSuccess n entry
  refusal : ∀ entry ∈ contract.entrypoints, SourceRefusal n entry

def machine (s : State) : Machine :=
  ⟨[(true, .array [bytesCell s.A, bytesCell s.B, flagCell s.approvedA, flagCell s.approvedB])],
    [], 0⟩

def Runs (circuit : ArtifactBytes.Bytes) (H : CodeHash) (hash : Hash) (s : State)
    (run : Run) : Prop :=
  ∃ rows w, unsharedRows circuit = .ok rows ∧ (∀ row ∈ rows, Holds (context H) hash w row) ∧
    run.secrets = consumed w.native (inputNames .private rows) ∧
    execute (published w rows) (machine s) = some run.final ∧
    run.returned = (returnRow rows).map (·.read w.native) ∧ run.view = viewOf rows w

abbrev Behaviour := CodeHash → Hash → State → Run → Prop

def Exact (runs : Behaviour) : Prop :=
  ∀ H, ∃ view : State → Owner → View, ∀ hash s run, s.A ≠ s.B →
    (runs H hash s run ↔ ∃ code who, eligible s (H code) who ∧
      run = ⟨secretTape code, machine (mark s who), [bit (released (mark s who))], view s who⟩)

inductive Series (H : CodeHash) (A B : Bytes32) : List (Bytes32 × Bool) → State → Prop where
  | initial {s} : Installs A B s → Series H A B [] s
  | refused {prior s} (code : Bytes32) : Series H A B prior s →
      (∀ who, ¬ eligible s (H code) who) → Series H A B ((code, false) :: prior) s
  | accepted {prior s t answer} (code : Bytes32) : Series H A B prior s →
      Approves s (H code) t answer → Series H A B ((code, true) :: prior) t

def HistoryRule : Prop :=
  ∀ {H A B history s}, Series H A B history s →
    (released s = true ↔ ∃ a b, a ≠ b ∧ (a, true) ∈ history ∧ (b, true) ∈ history ∧
      H a = A ∧ H b = B)

structure Rules (contract : Contract) (circuit : ArtifactBytes.Bytes) : Prop where
  source : ∃ n, SourceRules n contract
  circuitRules : Exact (Runs circuit)
  historyRule : HistoryRule

end TwoPersonRules
