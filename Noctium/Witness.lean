import Noctium.Control
import Noctium.Helpers
import Noctium.Witness.Ledger
import Noctium.NativeExpression
import Noctium.Target

namespace Noctium.Witness
open Lean Helpers

private def fail (span : SourceSpan) (message : String) : Except Diagnostic α :=
  .error {span, message}

/-- Private stages remain in the host plan. Their computations remain in the
constraint program, without claiming the private write is circuit-proved. -/
def eraseStages : List Statement → List Statement
  | [] => []
  | .stage _ _ _ value :: rest => .evaluate value :: eraseStages rest
  | .branch condition yes no :: rest =>
    .branch condition (eraseStages yes) (eraseStages no) :: eraseStages rest
  | .forRange index start stop body :: rest =>
    .forRange index start stop (eraseStages body) :: eraseStages rest
  | statement :: rest => statement :: eraseStages rest
termination_by body => sizeOf body

def eraseProgram (program : Program) : Program :=
  Helpers.mapDeclarationBodies eraseStages program

private def scalarName : Ty → String
  | .native => "Native"
  | .bool => "Bool"
  | .uint maximum => s!"UIntRange<{maximum + 1}>"
  | .bytes 32 => "Bytes<32>"
  | .bytes length => s!"Bytes<{length}>"
  | .opaqueBytes => "OpaqueBytes"
  | .opaqueString => "OpaqueString"
  | .jubjubScalar => "JubjubScalar"
  | .jubjubPoint => "JubjubPoint"
  | .foreign kind => kind.sourceName

private def idName (id : DeclarationId) : String := s!"s{id.scope}d{id.ordinal}"

private def setField (json : Json) (name : String) (value : Json) : Except Diagnostic Json := do
  let object ← (json.getObj?).mapError fun _ => {span := {}, message := "invalid witness artifact object"}
  pure (Json.mkObj ((object.toList.filter (·.1 != name)) ++ [(name, value)]))

private def arrayField (json : Json) (name : String) : Except Diagnostic (Array Json) :=
  ((json.getObjVal? name).bind Json.getArr?).mapError fun _ =>
    {span := {}, message := "missing typed control metadata"}

private def resultToken (program : Program) (plan : Json) (span : SourceSpan)
    (type : ResultType) : Except Diagnostic String := do
  match type with
  | .unit => pure "Unit"
  | .scalar type => pure (scalarName type)
  | .composite type =>
    let compiled ← (Types.compileType program.composites type).mapError fun diagnostic =>
      {span, message := diagnostic.message}
    for entry in (← arrayField plan "types") do
      if ((entry.getObjVal? "schema").bind (·.getObjValAs? String "typeFingerprint")).toOption == some compiled.fingerprint then
        match entry.getObjValAs? String "id" with
        | .ok id => return "Aggregate:" ++ id
        | .error _ => fail span "invalid typed control schema identity"
    fail span "typed witness result schema is absent from control plan"

private def inputBindings (program : Program) (plan : Json) (entry : Export) : Except Diagnostic Json := do
  let some declaration := program.declarations.find? (·.id == entry.target)
    | fail entry.span "missing witness entry declaration"
  let mut scalarInputs := entry.inputs
  let mut aggregateInputs := entry.compositeInputs
  let mut bindings := []
  for parameter in declaration.parameters do
    let (name, type, names) ← match declaration.parameterType parameter with
      | .scalar _ => do
        let some input := scalarInputs.head? | fail entry.span "witness source input mismatch"
        scalarInputs := scalarInputs.drop 1
        pure (input.name, ResultType.scalar input.ty, [input.name])
      | .composite _ => do
        let some input := aggregateInputs.head? | fail entry.span "witness source input mismatch"
        aggregateInputs := aggregateInputs.drop 1
        let compiled ← (Types.compileType program.composites input.type).mapError fun diagnostic =>
          {span := input.span, message := diagnostic.message}
        let names := (Helpers.sourceLeafPaths compiled.checked.value "").map fun path => input.name ++ path
        pure (input.name, ResultType.composite input.type, names)
      | .unit => do
        let some input := aggregateInputs.head? | fail entry.span "witness source input mismatch"
        aggregateInputs := aggregateInputs.drop 1
        unless input.type == .unit do fail input.span "witness Unit input type mismatch"
        pure (input.name, .unit, [])
    bindings := bindings ++ [Json.mkObj [("name", toJson name),
      ("type", toJson (← resultToken program plan entry.span type)), ("inputs", toJson names)]]
  pure (toJson bindings)

structure Prepared where
  sourceChecks : List Helpers.SourceCheck := []
  circuit : Circuit
  plan : Json
  binding : Json
  calls : List Helpers.WitnessCallBinding := []
  rules : List (Nat × String × SourceSpan) := []

structure Compiled where
  circuit : Circuit
  plan : Json
  binding : Json
  calls : List Helpers.WitnessCallBinding := []
  rules : List (Nat × String × SourceSpan) := []

private def boundedNativePlan (plan binding : Json) : Except Diagnostic Json := do
  let text := binding.compress ++ "\n"
  if text.utf8ByteSize > 524288 then fail {} "witness binding exceeds byte limit"
  HostLimits.requireNesting {} "the witness binding" binding
  let plan ← setField plan "mode" (toJson ("native" : String))
  let plan ← setField plan "binding" (toJson text)
  if plan.compress.utf8ByteSize > 1048576 then fail {} "bound witness plan exceeds byte limit"
  pure plan

protected def bind (prepared : Prepared) (relation : Json) : Except Diagnostic Compiled := do
  let binding ← setField prepared.binding "nativeRelation" relation
  let plan ← boundedNativePlan prepared.plan binding
  pure {circuit := prepared.circuit, plan, binding, calls := prepared.calls, rules := prepared.rules}

def nameCircuit (compiled : Compiled) (name : String) : Except Diagnostic Compiled := do
  let binding ← setField compiled.binding "circuitName" (toJson name)
  let plan ← boundedNativePlan compiled.plan binding
  return {compiled with circuit := {compiled.circuit with name}, plan, binding}

private def describeHosted (program : Program) (entry : Export) (entryName : String)
    (plan : Json) (circuit : Circuit) (calls : List Helpers.WitnessCallBinding)
    (bindingOutputs : List Output) (forceGuards : Bool := false) (ledgerSites : List String := []) :
    Except Diagnostic Prepared := do
  HostLimits.requireRunnable entry.span ledgerSites plan
  let guardedCalls := forceGuards || calls.any (·.guarded)
  let mut callRows := []
  for call in calls do
    let fields := [("ordinal", toJson (toString call.ordinal)), ("site", toJson call.site),
      ("name", toJson call.name), ("path", toJson (call.path.map idName)),
      ("resultType", toJson (← resultToken program plan entry.span call.result)),
      ("inputs", toJson call.inputs)]
    let fields := if guardedCalls then fields ++
      [("guard", Noctium.NativeExpression.toJson call.guard)] else fields
    callRows := callRows ++ [Json.mkObj fields]
  let binding := Json.mkObj [("schemaVersion", toJson ((if guardedCalls then 2 else 1) : Nat)),
    ("kind", toJson ("typed-witness-bindings" : String)), ("circuitName", toJson circuit.name),
    ("sourceExport", toJson entryName), ("target", Json.mkObj [("kind", toJson ("standalone" : String))]),
    ("types", toJson (← arrayField plan "types")), ("signatures", toJson (← arrayField plan "witnesses")),
    ("inputBindings", ← inputBindings program plan entry),
    ("circuitInputs", toJson (circuit.inputs.map fun input => Json.mkObj [("name", toJson input.name),
      ("type", toJson (scalarName input.ty)), ("visibility", toJson (if input.visibility == .public then "public" else "private"))])),
    ("circuitOutputs", toJson (bindingOutputs.map fun output => Json.mkObj [("name", toJson output.name),
      ("type", toJson (scalarName output.ty))])),
    ("calls", toJson callRows)]
  pure {circuit, binding, calls, plan}

/-- The native workflow requires declared providers and an exact ordered map
from executed calls to actual fresh private inputs. Host-only control is separate. -/
def prepareWithLimits (limits : Helpers.Limits) (program : Program) (entryName : String)
    (circuitName : String := "") (outputName : String := "") : Except Diagnostic Prepared := do
  let program ← Helpers.prepareProgramWithLimits limits program
  let plan ← Control.compileTypedWithLimits limits program entryName 1048576
  let some entry := program.exports.find? (·.name == entryName) | fail {} "unknown witness entrypoint"
  let lowered ← Helpers.compileHostedWitnessWithLimits limits (eraseProgram program) entryName
  let mut circuit := if circuitName.isEmpty then lowered.circuit else {lowered.circuit with name := circuitName}
  unless outputName.isEmpty do
    let some declaration := program.declarations.find? (·.id == entry.target)
      | fail entry.span "missing witness entry declaration"
    unless (match declaration.result with | .scalar _ => true | _ => false) do
      fail entry.span "named witness outputs require one scalar result"
    let [output] := circuit.outputs | fail entry.span "named witness outputs require one scalar result"
    if circuit.inputs.any (·.name == outputName) then
      fail entry.span "witness output name collides with an input"
    circuit := {circuit with outputs := [{output with name := outputName}]}
  let prepared ← describeHosted program entry entryName plan circuit lowered.calls circuit.outputs
  return {prepared with sourceChecks := lowered.sourceChecks, rules := lowered.rules}

def prepare (program : Program) (entryName : String) (circuitName : String := "")
    (outputName : String := "") : Except Diagnostic Prepared :=
  prepareWithLimits {} program entryName circuitName outputName

/-- Bind the same source invocation to the actual ledger call relation, rather
than substituting the standalone relation's public-return convention. -/
def bindEntrypoint (compiled : Compiled) (relation : Json) (contractName entrypoint nativeCircuitFile targetProfile : String)
    (ledgerInputs : List (String × Ty) := []) (callInputs : List String := []) :
    Except Diagnostic Compiled := do
  let mut binding ← setField compiled.binding "nativeRelation" relation
  unless ledgerInputs.isEmpty do
    for (_, ty) in ledgerInputs do
      (ty.validate Capabilities.crypto).mapError fun message => {span := {}, message}
    binding ← setField binding "ledgerInputs" (toJson (ledgerInputs.map fun (name, ty) =>
      Json.mkObj [("name", toJson name), ("type", toJson (scalarName ty)),
        ("visibility", toJson ("public" : String))]))
  unless callInputs.isEmpty do
    binding ← setField binding "callInputs" (toJson callInputs)
  binding ← setField binding "target" (Json.mkObj [("kind", toJson ("entrypoint" : String)),
    ("contractName", toJson contractName), ("entrypoint", toJson entrypoint),
    ("nativeCircuitFile", toJson nativeCircuitFile), ("targetProfile", toJson targetProfile)])
  pure {compiled with binding, plan := ← boundedNativePlan compiled.plan binding}

structure LedgerCall where
  ordinal : Nat
  effect : Nat
  read : Option String

structure PreparedEntrypoint where
  entrypoint : Entrypoint
  witness : Prepared
  ledgerCalls : List LedgerCall
  span : SourceSpan

/-- Host execution is needed for provider calls and invocation-local private stages. -/
def needsLedgerHost (program : Program) : Except Diagnostic Bool := do
  let summaries ← Helpers.analyzeWithLimits {} program
  pure (summaries.any fun summary => summary.effects.any fun effect =>
    effect == .witness || effect == .privateState)

def exportNeedsHost (program : Program) (exportName : String) : Except Diagnostic Bool := do
  let some selected := program.exports.find? (·.name == exportName)
    | fail {} s!"missing source export '{exportName}'"
  needsLedgerHost {program with exports := [selected]}

def prepareLedger (program : Program) (entryName : String) (ledger : List StateDecl)
    (circuitName : String := "") : Except Diagnostic PreparedEntrypoint := do
  let transformed ← Ledger.transform program
  let plan ← Control.compileTypedWithLimits {} transformed.host entryName
  let some entry := transformed.host.exports.find? (·.name == entryName)
    | fail {} "unknown ledger witness entrypoint"
  let lowered ← Helpers.compileHostedEntrypointForWithLimits {}
    (eraseProgram transformed.native) entryName ledger
  let compiledEntry := if circuitName.isEmpty then lowered.entrypoint else
    {lowered.entrypoint with circuit := {lowered.entrypoint.circuit with name := circuitName}}
  let mut ledgerCalls := []
  for call in lowered.calls do
    if let some descriptor := transformed.calls.find? (·.site == call.site) then
      let preceding := compiledEntry.effects.take call.effectCount
      let some (effect, index) := (preceding.zipIdx.reverse.find? fun (effect, _) =>
        match effect with | .require _ => false | _ => true)
        | fail entry.span "ledger callback has no preceding state effect"
      let read ← match effect with
        | .readCell state destination ty => do
          unless descriptor.kind == "readCell" && descriptor.state == state && descriptor.valueTy == ty do
            fail entry.span "ledger callback cell read mismatch"
          pure (some destination)
        | .readMap state destination keyTy valueTy _ => do
          unless descriptor.kind == "readMap" && descriptor.state == state &&
              descriptor.keyTy == some keyTy && descriptor.valueTy == valueTy do
            fail entry.span "ledger callback map read mismatch"
          pure (some destination)
        | .readMember state destination keyTy valueTy _ => do
          unless descriptor.kind == "readMember" && descriptor.state == state &&
              descriptor.keyTy == some keyTy && descriptor.valueTy == valueTy do
            fail entry.span "ledger callback membership read mismatch"
          pure (some destination)
        | .writeCell state ty _ => do
          unless descriptor.kind == "writeCell" && descriptor.state == state && descriptor.valueTy == ty do
            fail entry.span "ledger callback cell write mismatch"
          pure none
        | .writeMap state keyTy valueTy _ _ => do
          unless descriptor.kind == "writeMap" && descriptor.state == state &&
              descriptor.keyTy == some keyTy && descriptor.valueTy == valueTy do
            fail entry.span "ledger callback map write mismatch"
          pure none
        | _ => fail entry.span "ledger callback must follow a typed cell or map effect"
      ledgerCalls := ledgerCalls ++ [{ordinal := call.ordinal, effect := index, read}]
  let witness ← describeHosted transformed.host entry entryName plan compiledEntry.circuit
    lowered.calls compiledEntry.returns true (transformed.calls.map (·.site))
  pure {entrypoint := compiledEntry, witness, ledgerCalls, span := entry.span}

def bindLedger (prepared : PreparedEntrypoint) (relation : Json) (operations : Nat)
    (boundaries : List Nat) : Except Diagnostic Compiled := do
  let mut rows := []
  for call in prepared.ledgerCalls do
    let some operationEnd := boundaries[call.effect]?
      | fail prepared.span "ledger callback operation boundary is absent"
    unless operationEnd > 0 && operationEnd ≤ operations do
      fail prepared.span "ledger callback operation boundary is invalid"
    rows := rows ++ [Json.mkObj [("ordinal", toJson (toString call.ordinal)),
      ("operationEnd", toJson operationEnd), ("read", toJson call.read)]]
  let binding ← setField prepared.witness.binding "ledgerCalls" (toJson rows)
  Witness.bind {prepared.witness with binding} relation

/-- Existing state-only bodies retain their native-only path. -/
def prepareStateEntrypoint (program : Program) (entryName : String) (ledger : List StateDecl)
    (circuitName : String := "") : Except Diagnostic (Entrypoint × Option PreparedEntrypoint) := do
  let program ← Helpers.bindLedgerEntrypoint {} program entryName ledger
  if ← needsLedgerHost program then
    let prepared ← prepareLedger program entryName ledger circuitName
    return (prepared.entrypoint, some prepared)
  let entry ← Helpers.compileEntrypointFor program entryName ledger
  return (entry, none)

def compileStateEntrypoint (program : Program) (entryName : String) (ledger : List StateDecl) :
    Except Diagnostic Entrypoint := do
  return (← prepareStateEntrypoint program entryName ledger).1

end Noctium.Witness
