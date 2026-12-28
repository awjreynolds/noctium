import Noctium.Witness.Semantics.RuntimeValues

namespace Noctium.Witness.Semantics.Internal
open Helpers

def authorizedProvider (grants : HostGrants) (signature : WitnessSignature) : Bool :=
  grants.providers.any fun grant =>
    grant.name == signature.name && grant.operation == signature.operation &&
      grant.capability == signature.capability && grant.privateKey == signature.privateKey

def authorizedWrite (grants : HostGrants) (capability key : String) : Bool :=
  grants.stateWrites.contains (capability, key)

/-- A typed host read of a staged key is accepted only when the provider
returns the exact staged value. This pure model records a mismatched response
as failure; it does not model the native runtime's pending retry lifecycle. -/
def providerReply (provider : Provider) (signature : WitnessSignature)
    (request : ProviderRequest) : Except String WitnessReply := do
  if signature.operation == "private_state.read.v1" then
    match signature.privateKey with
    | some key =>
        let reply := provider request
        match request.stagedState.lookup key, reply with
        | some expected, .value actual =>
            if actual == expected then pure reply
            else throw "private state provider result does not match staged state"
        | _, _ => pure reply
    | none => pure (provider request)
  else pure (provider request)

def authorizeSignature (grants : HostGrants) (signature : WitnessSignature) :
    MachineM Unit := do
  unless authorizedProvider grants signature do
    fail "host provider capability was not granted"

def validateWitnessArguments (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (arguments : List RuntimeValue) : Bool := Id.run do
  if arguments.length != signature.parameters.length then return false
  for (argument, parameter) in arguments.zip signature.parameters do
    if !runtimeMatches program context parameter.type argument then return false
  return true

def normalizedReply (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) : WitnessReply :=
  match reply with
  | .failure _ => reply
  | .value value =>
      if runtimeMatches program context signature.result value then reply
      else .failure "host provider returned a value outside its declared type"

def providerReplyState (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) (state : MachineState) : MachineState :=
  match reply with
  | .failure _ => state
  | .value value =>
      if runtimeMatches program context signature.result value then state
      else {state with boundaryRejections := state.boundaryRejections ++ [.providerCallback]}

def sourceProviderReply (program : Program) (context : EvalContext)
    (provider : Provider) (signature : WitnessSignature)
    (request : ProviderRequest) : MachineM WitnessReply := fun state =>
  match providerReply provider signature request with
  | .error message =>
      (.error message,
        {state with boundaryRejections := state.boundaryRejections ++ [.providerCallback]})
  | .ok reply => (.ok reply, providerReplyState program context signature reply state)

private theorem providerReplyState_observable (program : Program) (context : EvalContext)
    (signature : WitnessSignature) (reply : WitnessReply) (state : MachineState) :
    machineStateObservable (providerReplyState program context signature reply state) =
      machineStateObservable state := by
  cases reply with
  | failure message => rfl
  | value value => by_cases valid : runtimeMatches program context signature.result value = true <;>
      simp [providerReplyState, valid, machineStateObservable]

private theorem sourceProviderReply_projection (program : Program) (context : EvalContext)
    (provider : Provider) (signature : WitnessSignature) (request : ProviderRequest)
    (state : MachineState) :
    (sourceProviderReply program context provider signature request state).1 =
        providerReply provider signature request ∧
      machineStateObservable (sourceProviderReply program context provider signature request state).2 =
        machineStateObservable state := by
  cases reply : providerReply provider signature request with
  | error message => simp [sourceProviderReply, reply, machineStateObservable]
  | ok value =>
      simp [sourceProviderReply, reply, providerReplyState_observable]

def sameInvocation (cursor : Nat) (path : List DeclarationId)
    (site : String) (signature : WitnessSignature) (arguments : List RuntimeValue)
    (event : WitnessInvocation) : Bool :=
  event.ordinal == cursor && event.path == path && event.site == site &&
    event.name == signature.name && event.operation == signature.operation &&
    event.capability == signature.capability && event.privateKey == signature.privateKey &&
    event.resultType == signature.result && sameRuntimeValues event.arguments arguments

def witnessValue (program : Program) (context : EvalContext) (signature : WitnessSignature)
    (reply : WitnessReply) : MachineM RuntimeValue := do
  match normalizedReply program context signature reply with
  | .failure message => fail message
  | .value value => pure value

def recordWitnessCall (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) (state : MachineState) : MachineM RuntimeValue := do
  let request : ProviderRequest := {
    name := signature.name, operation := signature.operation, capability := signature.capability,
    privateKey := signature.privateKey, stagedState := state.stagedState, arguments}
  let reply ← sourceProviderReply program context provider signature request
  let reply := normalizedReply program context signature reply
  let event : WitnessInvocation := {
    ordinal := state.cursor, site, name, path := state.path, operation := signature.operation,
    capability := signature.capability, privateKey := signature.privateKey,
    resultType := signature.result, arguments, reply}
  recordEvent event
  witnessValue program context signature reply

def replayWitnessCall (program : Program) (context : EvalContext) (site : String)
    (signature : WitnessSignature) (arguments : List RuntimeValue)
    (state : MachineState) : MachineM RuntimeValue := do
  match state.tape[state.cursor]? with
  | none => fail "typed witness replay exhausted its recorded invocation tape"
  | some event =>
      unless sameInvocation state.cursor state.path site signature arguments event do
        fail "typed witness replay invocation did not match its recorded binding"
      modify fun current => {current with cursor := current.cursor + 1}
      witnessValue program context signature event.reply

def executeWitnessCallMode (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) : MachineM RuntimeValue := do
  let state ← get
  match state.mode with
  | .record => recordWitnessCall program context provider site name signature arguments state
  | .replay => replayWitnessCall program context site signature arguments state

def executeWitnessCall (program : Program) (context : EvalContext) (grants : HostGrants)
    (provider : Provider) (site name : String) (arguments : List RuntimeValue) : MachineM RuntimeValue := do
  let signature ← liftResult ((Helpers.witnessSignature program name).mapError (·.message))
  authorizeSignature grants signature
  let arguments ← liftResult (coerceArguments program context signature.parameters arguments)
  unless validateWitnessArguments program context signature arguments do
    fail "typed witness argument binding mismatch"
  executeWitnessCallMode program context provider site name signature arguments

def stageContinue (grants : HostGrants) (capability key : String)
    (value : RuntimeValue) (state : MachineState) (continuation : MachineM RuntimeValue) :
    MachineM RuntimeValue := do
  match state.mode with
  | .record =>
      unless authorizedWrite grants capability key do
        rejectBoundary .stageWrite "host private-state write capability was not granted"
      modify fun current => {current with
        stagedState := writeState current.stagedState key value,
        journal := current.journal ++ [(key, value)]}
  | .replay => fail "un-erased private-state stage reached circuit replay"
  continuation

def stageConversion (program : Program) (context : EvalContext)
    (type : ResultType) (value : RuntimeValue) : Except String RuntimeValue :=
  match type with
  | .unit => .error "native witness execution cannot stage Unit"
  | .scalar ty => castRuntime context ty value
  | .composite _ => coerceRuntime program context type value

def stageCast (program : Program) (context : EvalContext) (type : ResultType)
    (value : RuntimeValue) : MachineM RuntimeValue :=
  match stageConversion program context type value with
  | .ok result => pure result
  | .error message => rejectBoundary .stageCast message

private theorem stageCast_projection (program : Program) (context : EvalContext)
    (type : ResultType)
    (value : RuntimeValue) (state : MachineState) :
    (stageCast program context type value state).1 = stageConversion program context type value ∧
      machineStateObservable (stageCast program context type value state).2 = machineStateObservable state := by
  cases cast : stageConversion program context type value with
  | error message => simp [stageCast, cast, rejectBoundary, machineStateObservable]
  | ok result => simp [stageCast, cast, Pure.pure, machineStateObservable]

private theorem sourceProviderReply_marksPreRecordFailure
    (program : Program) (context : EvalContext) (provider : Provider)
    (signature : WitnessSignature) (request : ProviderRequest) (state : MachineState)
    (message : String)
    (rejected : providerReply provider signature request = .error message) :
    sourceProviderReply program context provider signature request state =
      (.error message, {state with boundaryRejections := state.boundaryRejections ++ [.providerCallback]}) := by
  simp [sourceProviderReply, rejected]

private theorem sourceProviderReply_marksMalformedValue
    (program : Program) (context : EvalContext) (provider : Provider)
    (signature : WitnessSignature) (request : ProviderRequest) (state : MachineState)
    (value : RuntimeValue)
    (received : providerReply provider signature request = .ok (.value value))
    (invalid : runtimeMatches program context signature.result value = false) :
    sourceProviderReply program context provider signature request state =
      (.ok (.value value), {state with boundaryRejections := state.boundaryRejections ++ [.providerCallback]}) := by
  simp [sourceProviderReply, providerReplyState, received, invalid]

private theorem stageCast_marksRejectedCast
    (program : Program) (context : EvalContext) (type : ResultType)
    (value : RuntimeValue) (state : MachineState)
    (message : String) (rejected : stageConversion program context type value = .error message) :
    stageCast program context type value state =
      (.error message, {state with boundaryRejections := state.boundaryRejections ++ [.stageCast]}) := by
  simp [stageCast, rejected, rejectBoundary]

private theorem stageContinue_marksDeniedWrite
    (grants : HostGrants) (capability key : String) (value : RuntimeValue)
    (continuation : MachineM RuntimeValue) (state : MachineState)
    (recording : state.mode = .record)
    (denied : authorizedWrite grants capability key = false) :
    stageContinue grants capability key value state continuation state =
      (.error "host private-state write capability was not granted",
        {state with boundaryRejections := state.boundaryRejections ++ [.stageWrite]}) := by
  simp [stageContinue, recording, denied, rejectBoundary, Bind.bind]

end Noctium.Witness.Semantics.Internal
