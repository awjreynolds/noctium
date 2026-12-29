import Noctium.Witness
import Noctium.Semantics

namespace Noctium.Witness.Semantics
open Helpers
universe u

inductive RuntimeValue where
  | unit
  | scalar (value : Noctium.Value)
  | aggregate (type : Types.CompositeType) (fingerprint : String) (leaves : List Nat)
  deriving Repr, BEq

inductive WitnessReply where
  | value (value : RuntimeValue)
  | failure (message : String)
  deriving Repr, BEq

structure WitnessInvocation where
  ordinal : Nat
  site : String
  name : String
  path : List DeclarationId
  operation : String
  capability : String
  privateKey : Option String
  resultType : ResultType
  arguments : List RuntimeValue
  reply : WitnessReply
  deriving Repr, BEq

structure ProviderRequest where
  name : String
  operation : String
  capability : String
  privateKey : Option String
  stagedState : List (String × RuntimeValue)
  arguments : List RuntimeValue
  deriving Repr

/-- A provider is an explicit pure host oracle. Replay code stores no provider
authority and consumes only the result recorded by source execution. -/
abbrev Provider := ProviderRequest → WitnessReply

structure ProviderGrant where
  name : String
  operation : String
  capability : String
  privateKey : Option String
  deriving Repr, BEq

structure HostGrants where
  providers : List ProviderGrant := []
  stateWrites : List (String × String) := []
  deriving Repr, BEq

inductive MachineMode where
  | record
  | replay
  deriving Repr, BEq

inductive HostBoundaryRejection where
  | providerCallback
  | stageCast
  | stageWrite
  deriving Repr, BEq

structure MachineState where
  mode : MachineMode := .record
  stagedState : List (String × RuntimeValue) := []
  journal : List (String × RuntimeValue) := []
  tape : List WitnessInvocation := []
  cursor : Nat := 0
  path : List DeclarationId := []
  /-- Append-only source evidence for rejected host-only boundaries. -/
  boundaryRejections : List HostBoundaryRejection := []
  deriving Repr

/-- The source-only rejection log stays outside machine-visible execution data. -/
private structure MachineStateObservable where
  mode : MachineMode
  stagedState : List (String × RuntimeValue)
  journal : List (String × RuntimeValue)
  tape : List WitnessInvocation
  cursor : Nat
  path : List DeclarationId
  deriving Repr, BEq

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers
universe u

def machineStateObservable (state : MachineState) : MachineStateObservable := {
  mode := state.mode, stagedState := state.stagedState, journal := state.journal,
  tape := state.tape, cursor := state.cursor, path := state.path}

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal
universe u

/-- Relates a source recorder prefix to a replay cursor over a frozen tape.
Private stores and journals intentionally remain independent. -/
def ReplayStateRelation (frozen : List WitnessInvocation)
    (source replay : MachineState) : Prop :=
  source.mode = .record ∧ replay.mode = .replay ∧
    source.cursor = source.tape.length ∧ replay.cursor = source.cursor ∧
    replay.path = source.path ∧ replay.tape = frozen ∧
    ∃ suffix, frozen = source.tape ++ suffix

/- State-preserving error monad. Failed assertions and providers keep their
consumed witness cursor and source-side journal for audit and replay. -/
abbrev MachineM (α : Type u) := MachineState → (Except String α × MachineState)

instance machineMMonad : Monad MachineM where
  pure value := fun state => (.ok value, state)
  bind computation next := fun state =>
    let (result, state') := computation state
    match result with
    | .ok value => next value state'
    | .error message => (.error message, state')

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers
universe u

def fail {α} (message : String) : MachineM α := fun state => (.error message, state)

def rejectBoundary {α} (kind : HostBoundaryRejection) (message : String) : MachineM α :=
  fun state => (.error message, {state with boundaryRejections := state.boundaryRejections ++ [kind]})

def liftResult {α} (result : Except String α) : MachineM α := fun state => (result, state)

def get : MachineM MachineState := fun state => (.ok state, state)

def modify (update : MachineState → MachineState) : MachineM Unit :=
  fun state => (.ok (), update state)

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal
universe u

inductive ExecutionResult where
  | success (value : RuntimeValue)
  | failure (message : String)
  deriving Repr, BEq

structure ExecutionObservation where
  result : ExecutionResult
  cursor : Nat
  tape : List WitnessInvocation
  journal : List (String × RuntimeValue)
  stagedState : List (String × RuntimeValue)
  deriving Repr

structure RecordedInvocation where
  source : Program
  entryName : String
  originalInputs : List (String × RuntimeValue)
  initialState : List (String × RuntimeValue)
  grants : HostGrants
  observation : ExecutionObservation
  deriving Repr

structure BoundInput where
  name : String
  type : Ty
  visibility : Visibility
  value : RuntimeValue
  deriving Repr, BEq

deriving instance ReflBEq, LawfulBEq for Foreign.Curve, Foreign.Kind, Foreign.Point
deriving instance ReflBEq, LawfulBEq for Ty, Noctium.Value, Helpers.DeclarationId, Helpers.ResultType, RuntimeValue
deriving instance ReflBEq, LawfulBEq for WitnessReply, WitnessInvocation, ExecutionResult

structure ReplayReport where
  execution : ExecutionObservation
  completeInputs : List BoundInput
  recorded : ExecutionObservation
  sameResult : execution.result = recorded.result
  sameCursor : execution.cursor = recorded.cursor
  sameTape : execution.tape = recorded.tape
  deriving Repr

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers
universe u

def recordEvent (event : WitnessInvocation) : MachineM Unit := do
  modify fun state => {state with tape := state.tape ++ [event], cursor := state.cursor + 1}

private theorem rejectBoundary_observable (kind : HostBoundaryRejection) (message : String)
    (state : MachineState) :
    (rejectBoundary (α := RuntimeValue) kind message state).1 = .error message ∧
      machineStateObservable (rejectBoundary (α := RuntimeValue) kind message state).2 = machineStateObservable state := by
  simp [rejectBoundary, machineStateObservable]

def withCallPath {α : Type u} (path : List DeclarationId)
    (computation : MachineM α) : MachineM α := fun state =>
  let (result, finalState) := computation {state with path}
  (result, {finalState with path := state.path})

structure RawReplay where
  execution : ExecutionObservation
  completeInputs : List BoundInput
  deriving Repr

end Noctium.Witness.Semantics.Internal
