import proofs.EffectCallKernel

namespace Noctium.EffectCall
open Verification
open OpenZeppelinPort.ConfidentialTokenNative
open Noctium.Zkir (Constraint)

def stepName (number : Nat) : Effect → String
  | .readCell name .. => s!"step {number}, the read of '{name}'"
  | .writeCell name .. => s!"step {number}, the write of '{name}'"
  | .require _ => s!"step {number}, an assert or the range check of a value"
  | .readMap name .. | .readMember name .. | .writeMap name .. =>
    s!"step {number}, on the map '{name}'"
  | .counterRead name .. | .counterAdjust name .. => s!"step {number}, on the counter '{name}'"
  | _ => s!"step {number}"

def inputFailure (steps : List Constraint) (input : Input) : Option String :=
  if (compileInputs steps [input]).isSome then none else
    some <| s!"the {if input.visibility = .«private» then "private" else "public"} input " ++
      s!"'{input.name}': " ++ match input.ty, input.visibility with
      | .bytes 32, .«private» => "the circuit never joins its 32 bytes. An entry that does not " ++
          "use a Bytes32 input is not covered"
      | _, _ => "the circuit does not hold it to its type"

def effectFailure (steps : List Constraint) (decls : List StateDecl) :
    Nat → Nat → Symbols → List Conditional → Option String
  | _, _, _, [] => none
  | number, count, Γ, item :: rest => match compileNext steps decls Γ count item with
    | none => some s!"{stepName number item.1}: the circuit has no rows for it"
    | some slice =>
      effectFailure steps decls (number + 1) (count + reads item.1) (slice.binds ++ Γ) rest

def partFailure (steps : List Constraint) (decls : List StateDecl) (call : Entrypoint) : String :=
  let found := do
    if let some reason := call.circuit.inputs.findSome? (inputFailure steps) then return reason
    let inputs ← compileInputs steps call.circuit.inputs
    let some outputs := compileOutputs steps inputs.binds call.circuit.outputs |
      return "a circuit output: the circuit has no rows for it"
    let start := outputs.binds ++ inputs.binds
    if let some reason := effectFailure steps decls 1 (opening call) start (conditional call) then
      return reason
    let (final, _) ← compileItems steps decls (opening call) start (conditional call)
    if (compileOutputs steps final call.returns).isNone then
      return "the returned value: the circuit has no rows for it"
    none
  found.getD "compileParts: missing or unsupported part"

def checkFailure (decls : List StateDecl) (call : Entrypoint) (bytes : ArtifactBytes.Bytes) :
    Option String := Id.run do
  let .ok steps := circuitRows bytes | return some "circuitRows: decoding failed"
  let limit := Backend.Impact.rootSegmentLength
  if decls.length > limit then
    return some s!"the state: {decls.length} fields, and at most {limit} are covered"
  let some p := compileParts steps decls call | return some (partFailure steps decls call)
  unless accounts steps call p do
    unless ((p.outputs.binds ++ p.inputs.binds).map Prod.fst).Nodup do
      return some "accounts: duplicate binding"
    unless tied steps p.items (steps.filterMap impactRow) do return some "accounts: Impact rows"
    unless returnWires p.returns.binds = some (returnRow steps) do return some "accounts: return"
    unless ordered [] steps do return some "accounts: wire order"
    if let some row := steps.find? (fun row => !(covered steps p.rows p.bits row)) then
      let detail := match row with
        | .select _ _ _ dst => s!"cond_select producing {dst}"
        | _ => reprStr row
      return some s!"a circuit constraint the proof does not cover: {detail}"
    unless inputNames .public steps =
        tapeNames .public call.circuit.inputs ++ p.slices.flatMap Slice.names do
      return some "accounts: public inputs"
    unless inputNames .private steps = tapeNames .private call.circuit.inputs do
      return some "accounts: private inputs"
    unless (suppliedNames call p.slices).Nodup do return some "accounts: duplicate input"
    return some "accounts: output overwrites input"
  unless observable call do return some "observable"
  unless validates call do return some "validates"
  unless uniqueNames (call.circuit.inputs.map (·.name)) do return some "uniqueNames: inputs"
  unless (decls.map (·.name)).Nodup do return some "duplicate state name"
  unless applicable decls call.circuit.inputs do return some "applicable: state or input encoding"
  if let .error reason := checkSizes call then return some s!"checkSizes: {reason}"
  unless grounded call do return some "grounded: reads query context"
  return none

end Noctium.EffectCall

namespace CellTrace
open Lean Elab Command

def runUntilError (commands : Array Syntax) : CommandElabM Unit := do
  for command in commands do
    elabCommand command
    if (← get).messages.hasErrors then return

def checkAxioms (roots : List Lean.Name) : CommandElabM Unit := do
  for root in roots do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end CellTrace

macro "diagnose_call " contract:ident entry:term:max " against " bytes:ident : command => do
  let file := Lean.Syntax.mkStrLit (toString bytes.getId)
  `(command| run_cmd do
    if let some failed := Noctium.EffectCall.checkFailure
        (Noctium.Contract.state $contract) $entry $bytes then
      throwError "circuit check failed, entry {(Noctium.Entrypoint.name $entry)} against \
        {($file : String)}, at {failed}.\n\
        Run write-circuit-bytes.py with --check. If the bytes match, the proof does not cover this circuit.")

macro "kernel_call " name:ident " for " contract:ident entry:term:max " against " bytes:ident :
    command => `(command|
  theorem $name : Noctium.EffectCall.check (Noctium.Contract.state $contract) $entry $bytes =
      true := by
    rw [Noctium.EffectCall.fast.Noctium.EffectCall.check.equal]
    decide +kernel)

elab "check_call " name:ident " for " contract:ident entry:term:max " against " bytes:ident :
    command => do
  CellTrace.runUntilError #[← `(command| diagnose_call $contract $entry against $bytes),
    ← `(command| kernel_call $name for $contract $entry against $bytes)]
