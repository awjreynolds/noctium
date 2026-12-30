import proofs.EffectCallExact

namespace EitherKeyRules

open Noctium (Contract Entrypoint EvalContext EvalEnv LedgerState Value)
open Noctium.Verification
open Noctium.Verification.NativeRelation (Hash Operand Scalar bit one scalar zero)
open Noctium.EffectCall (Accepted Called Cell Machine Node digest_inj encodeState execute impactRow
  published returnRow unsharedRows)
open OpenZeppelinPort.ConfidentialTokenNative (consumed inputNames)
open Noctium.Zkir (Constraint)
open Noctium.Zkir.Constraint (Holds)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

/-- 32 bytes: a code, or the fingerprint of a code. -/
@[ext] structure Bytes32 where
  bytes : List Nat
  length : bytes.length = 32
  small : ∀ byte ∈ bytes, byte < 256

/-- A way to make a fingerprint. The rules hold for each one. -/
abbrev CodeHash := Bytes32 → Bytes32

/-- What the contract stores: two fingerprints, and whether it is stopped. -/
structure Switch where
  A : Bytes32
  B : Bytes32
  stopped : Bool

/-- The first state: the two fingerprints, still running. -/
def Switch.first (A B : Bytes32) : Switch := ⟨A, B, false⟩

/-- The state after a stop: the same fingerprints, stopped. -/
def Switch.stop (s : Switch) : Switch := {s with stopped := true}

/-- The contract is still running, and the code has fingerprint A or B. -/
def Opens (H : CodeHash) (s : Switch) (code : Bytes32) : Prop :=
  s.stopped = false ∧ (H code = s.A ∨ H code = s.B)

/-- The 32 bytes as a value of the contract source. -/
def Bytes32.value (b : Bytes32) : Value := .bytes 32 b.bytes

/-- Three declared cells, this constructor, and one action: stop, with one secret code. -/
structure Interface (contract : Contract) : Prop where
  state : contract.state.map (fun d => (d.name, d.kind, d.sealed)) =
    [("A", .cell (.bytes 32), true), ("B", .cell (.bytes 32), true),
      ("stopped", .cell .bool, false)]
  constructor : contract.constructor.map (fun c => (c.parameters.map fun p => (p.name, p.type),
    c.witness.isSome)) = some ([("hashA", .scalar (.bytes 32)), ("hashB", .scalar (.bytes 32))],
      false)
  exports : contract.entrypoints.map (·.name) = ["stop"]
  inputs : ∀ entry ∈ contract.entrypoints,
    entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("code", .bytes 32, .private)]
  promoted : ∀ entry ∈ contract.entrypoints, entry.callInputs = [] ∧
    entry.callInputViews.length = 0
  returns : ∀ entry ∈ contract.entrypoints, entry.returns.map (·.ty) = [.bool] ∧
    entry.returnViews.length = 0 ∧ entry.circuit.outputs.length = 0 ∧
    entry.continuations.length = 0

/-- The setting of a circuit run: Midnight's field and this hash, and nothing else. -/
def context (H : CodeHash) : EvalContext where
  modulus := Noctium.Field.modulus
  poseidon2 := fun _ _ _ => .error "the rules name one hash"
  persistentHash32 := fun bytes =>
    if canonical : bytes.length = 32 ∧ ∀ byte ∈ bytes, byte < 256 then
      .ok (H ⟨bytes, canonical.1, canonical.2⟩).bytes
    else .error "the hash takes 32 bytes"

/-- Any setting with this hash. The sender, the time and the balances are free. -/
def within (H : CodeHash) (around : EvalContext) : EvalContext :=
  {around with modulus := (context H).modulus, persistentHash32 := (context H).persistentHash32}

/-- The stored cells hold these fingerprints and this stop flag. -/
def Stores (state : LedgerState) (s : Switch) : Prop :=
  state.cells.lookup "A" = some s.A.value ∧ state.cells.lookup "B" = some s.B.value ∧
    state.cells.lookup "stopped" = some (.bool s.stopped)

/-- The input of a stop: the code. -/
def arguments (code : Bytes32) : EvalEnv := [("code", code.value)]

/-- The constructor stores the two given fingerprints and not-stopped, and nothing else. -/
def FirstState (contract : Contract) : Prop :=
  ∀ ctor, contract.constructor = some ctor → ∀ H around (A B : Bytes32),
    ctor.run (within H around) [("hashA", A.value), ("hashB", B.value)] contract.state =
      .ok {cells := [("stopped", .bool false), ("B", B.value), ("A", A.value)]}

/-- In every setting a stop succeeds exactly when its input is one code that opens the contract. -/
def SourceAccepts (entry : Entrypoint) : Prop :=
  ∀ H around s before args, Stores before s →
    ((∃ result, entry.run (within H around) args before = .ok result) ↔
      ∃ code, args = arguments code ∧ Opens H s code)

/-- In every setting a successful stop answers true, sets the stop flag and changes nothing else. -/
def SourceSuccess (entry : Entrypoint) : Prop :=
  ∀ H around s before args outputs after, Stores before s →
    entry.run (within H around) args before = .ok (outputs, after) →
      outputs.map Prod.snd = [.bool true] ∧ Stores after s.stop ∧
        (∀ name, name ≠ "stopped" → after.cells.lookup name = before.cells.lookup name) ∧
        after = {before.resetCallEffects with cells := after.cells}

/-- The state that stays after a call: the new one after a success, the old one after a refusal. -/
def settled (entry : Entrypoint) (H : CodeHash) (around : EvalContext) (args : EvalEnv)
    (before : LedgerState) : LedgerState :=
  match entry.run (within H around) args before with
  | .ok (_, after) => after
  | .error _ => before

/-- In every setting a call without an opening code leaves the state as it was. -/
def SourceRefusal (entry : Entrypoint) : Prop :=
  ∀ H around s before args, Stores before s → (∀ code, args = arguments code → ¬ Opens H s code) →
    settled entry H around args before = before

/-- The 32 bytes as one cell of the ledger. -/
def bytesCell (b : Bytes32) : Node :=
  .cell ⟨[scalar 32], [scalar (high b.bytes), scalar (low b.bytes)]⟩

/-- The stop flag as one cell of the ledger. -/
def flagCell (b : Bool) : Node := .cell ⟨[scalar 1], [bit b]⟩

/-- The ledger machine that holds this state, before or after a call. -/
def machine (s : Switch) : Machine :=
  ⟨[(true, .array [bytesCell s.A, bytesCell s.B, flagCell s.stopped])], [], 0⟩

/-- The code as the secret input of the circuit. -/
def secretTape (code : Bytes32) : List Scalar := code.bytes.map scalar

/-- What the contract reads and writes in public during a stop. -/
structure View where
  reads : List Scalar
  fields : List Scalar
  deriving DecidableEq, Repr

/-- The public fields of one ledger instruction. A skipped instruction gives zeros. -/
def padded (w : Witness) (row : Operand × List Operand) : List Scalar :=
  if row.1.read w.native = one then row.2.map (·.read w.native)
  else List.replicate row.2.length zero

/-- The public reads and instruction fields of one circuit run. -/
def viewOf (rows : List Constraint) (w : Witness) : View where
  reads := consumed w.native (inputNames .public rows)
  fields := (rows.filterMap impactRow).flatMap (padded w)

/-- One circuit run: its secrets, the end state, the answer, and what is public. -/
structure Run where
  secrets : List Scalar
  final : Machine
  returned : List Scalar
  view : View

/-- The circuit accepts this run from this state, and the ledger executes its instructions. -/
def Runs (circuit : ArtifactBytes.Bytes) (H : CodeHash) (hash : Hash) (s : Switch)
    (run : Run) : Prop :=
  ∃ rows w, unsharedRows circuit = .ok rows ∧ (∀ row ∈ rows, Holds (context H) hash w row) ∧
    run.secrets = consumed w.native (inputNames .private rows) ∧
    execute (published w rows) (machine s) = some run.final ∧
    run.returned = (returnRow rows).map (·.read w.native) ∧ run.view = viewOf rows w

/-- Circuit rule a: each accepted run used a code that opens the contract. -/
def EveryRunHasOpeningCode (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ H hash s run, Runs circuit H hash s run →
    ∃ code, run.secrets = secretTape code ∧ Opens H s code

/-- Circuit rule b: each code that opens the contract has an accepted run. -/
def EveryOpeningCodeRuns (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ H hash s code, Opens H s code → ∃ run, Runs circuit H hash s run ∧
    run.secrets = secretTape code

/-- Circuit rule c: each accepted run stops the contract, answers true and changes nothing else. -/
def EveryRunOnlyStops (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ H hash s run, Runs circuit H hash s run → run.final = machine s.stop ∧ run.returned = [one]

/-- Circuit rule d: for each hash, what is public depends on the state and not on the code. -/
def ViewDependsOnStateForEachHash (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ H, ∃ view : Switch → View, ∀ hash s run, Runs circuit H hash s run → run.view = view s

/-- The stricter form of rule d: one view for all hashes. -/
def ViewDependsOnStateAlone (circuit : ArtifactBytes.Bytes) : Prop :=
  ∃ view : Switch → View, ∀ H hash s run, Runs circuit H hash s run → run.view = view s

/-- The four rules of the circuit file. -/
structure CircuitRules (circuit : ArtifactBytes.Bytes) : Prop where
  a : EveryRunHasOpeningCode circuit
  b : EveryOpeningCodeRuns circuit
  c : EveryRunOnlyStops circuit
  d : ViewDependsOnStateForEachHash circuit

/-- The rules of the contract as written. -/
structure SourceRules (contract : Contract) : Prop where
  interface : Interface contract
  firstState : FirstState contract
  accepts : ∀ entry ∈ contract.entrypoints, SourceAccepts entry
  success : ∀ entry ∈ contract.entrypoints, SourceSuccess entry
  refusal : ∀ entry ∈ contract.entrypoints, SourceRefusal entry

/-- The circuit is this contract's own: the same calls, secrets, public reads, end state and answer. -/
def Same (contract : Contract) (circuit : ArtifactBytes.Bytes) : Prop :=
  ∀ entry ∈ contract.entrypoints, ∀ H hash before cells outcome,
    encodeState contract.state before = some cells →
      (Accepted circuit (context H) hash cells before.events outcome ↔
        Called contract.state entry (context H) before outcome)

/-- The accepted rules, for a contract and the circuit file of that same contract. -/
structure Rules (contract : Contract) (circuit : ArtifactBytes.Bytes) : Prop where
  source : SourceRules contract
  same : Same contract circuit
  circuit : CircuitRules circuit

/-- The states that successful stops can reach. -/
inductive Reaches (circuit : ArtifactBytes.Bytes) (H : CodeHash) (hash : Hash) :
    Switch → Switch → Prop where
  | refl (s : Switch) : Reaches circuit H hash s s
  | call {s t u : Switch} {run : Run} : Reaches circuit H hash s t → Runs circuit H hash t run →
      run.final = machine u → Reaches circuit H hash s u

variable {circuit : ArtifactBytes.Bytes} {H H' : CodeHash} {hash hash' : Hash} {s t u : Switch}
  {left right run : Run}

theorem same_view (rule : ViewDependsOnStateAlone circuit) (one_ : Runs circuit H hash s left)
    (other : Runs circuit H' hash' s right) : left.view = right.view :=
  let ⟨_, fixed⟩ := rule
  (fixed _ _ _ _ one_).trans (fixed _ _ _ _ other).symm

theorem earlier_form_suffices (rule : ViewDependsOnStateAlone circuit) :
    ViewDependsOnStateForEachHash circuit :=
  let ⟨view, fixed⟩ := rule
  fun H => ⟨view, fixed H⟩

theorem exact_with (rules : CircuitRules circuit) {view : Switch → View}
    (fixed : ∀ hash s run, Runs circuit H hash s run → run.view = view s) :
    ∀ hash s run, Runs circuit H hash s run ↔ ∃ code, Opens H s code ∧
      run = ⟨secretTape code, machine s.stop, [one], view s⟩ := by
  have shape {hash s run} (ran : Runs circuit H hash s run) :
      run = ⟨run.secrets, machine s.stop, [one], view s⟩ := by
    obtain ⟨final, returned⟩ := rules.c _ _ _ _ ran
    rw [← final, ← returned, ← fixed _ _ _ ran]
  refine fun hash s run => ⟨fun ran => ?_, ?_⟩
  · obtain ⟨code, secrets, opens⟩ := rules.a _ _ _ _ ran
    exact ⟨code, opens, secrets ▸ shape ran⟩
  · rintro ⟨code, opens, rfl⟩
    obtain ⟨run, ran, secrets⟩ := rules.b H hash s code opens
    rw [← secrets, ← shape ran]
    exact ran

theorem exact (rules : CircuitRules circuit) (H : CodeHash) : ∃ view : Switch → View,
    ∀ hash s run, Runs circuit H hash s run ↔ ∃ code, Opens H s code ∧
      run = ⟨secretTape code, machine s.stop, [one], view s⟩ :=
  let ⟨view, fixed⟩ := rules.d H
  ⟨view, exact_with rules fixed⟩

theorem no_run_when_stopped (rules : CircuitRules circuit) (stopped : s.stopped = true) :
    ¬ Runs circuit H hash s run := fun ran => by
  obtain ⟨_, _, running, _⟩ := rules.a _ _ _ _ ran
  rw [stopped] at running
  cases running

theorem machine_inj (same : machine s = machine t) : s = t := by
  obtain ⟨⟨a, la, sa⟩, ⟨b, lb, sb⟩, p⟩ := s
  obtain ⟨⟨a', la', sa'⟩, ⟨b', lb', sb'⟩, p'⟩ := t
  simp only [machine, bytesCell, flagCell, Machine.mk.injEq, List.cons.injEq, Prod.mk.injEq,
    Node.array.injEq, Node.cell.injEq, Cell.mk.injEq, and_true, true_and] at same
  obtain ⟨⟨hiA, loA⟩, ⟨hiB, loB⟩, flag⟩ := same
  cases digest_inj ⟨la, sa⟩ ⟨la', sa'⟩ hiA loA
  cases digest_inj ⟨lb, sb⟩ ⟨lb', sb'⟩ hiB loB
  cases p <;> cases p' <;> first | rfl | exact absurd flag (by decide)

theorem stops_once_for_good (rules : CircuitRules circuit) (reached : Reaches circuit H hash s t) :
    t = s ∨ s.stopped = false ∧ t = s.stop := by
  induction reached with
  | refl => exact .inl rfl
  | call _ ran final before =>
    obtain ⟨_, _, running, _⟩ := rules.a _ _ _ _ ran
    cases machine_inj (final.symm.trans (rules.c _ _ _ _ ran).1)
    rcases before with rfl | ⟨_, rfl⟩
    · exact .inr ⟨running, rfl⟩
    · cases running

end EitherKeyRules
