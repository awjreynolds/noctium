import Noctium.Frontend.RuleSites
import Noctium.EntryPointHash
import Noctium.Semantics
import Noctium.Testing.Texts

namespace Noctium.Testing

structure Call where
  «entry» : Entrypoint
  inputs : EvalEnv

def Call.publicAction (call : Call) : String := Id.run do
  let .ok origins := Disclosure.inputEnvironment call.entry.circuit | return call.entry.name ++ "()"
  let mut args := #[]
  for input in call.entry.circuit.inputs do
    let some [] := origins.lookup input.name | continue
    let some value := call.inputs.lookup input.name | continue
    match input.ty, value with
    | .uint bound, .uint actual n =>
      if bound == actual && n <= bound then args := args.push s!"{input.name}={n}"
    | .native, .native n => args := args.push s!"{input.name}={n}"
    | .bool, .bool b => args := args.push s!"{input.name}={b}"
    | .opaqueString, .opaqueString text => args := args.push s!"{input.name}={quoteText text}"
    | _, _ => continue
  return call.entry.name ++ "(" ++ String.intercalate ", " args.toList ++ ")"

structure FailedRule where
  message : String
  span : SourceSpan
  condition : Expr .bool

def Call.failedRule (call : Call) (ctx : EvalContext) (sites : List RuleLocation) :
    Option FailedRule := do
  for (condition, i) in call.entry.circuit.constraints.zipIdx do
    unless ← (condition.eval ctx call.inputs).toOption do
      let [(_, message, file, line, column)] := sites.filter (·.1 == i) | return ← none
      return ⟨message, ⟨file, line, column⟩, condition⟩
  none

inductive FailureCode where
  | guardFailed | constraint | expressionAssertion | duplicateKey | emptyList | counterUnderflow | missingKey
  | wrongCaller | missingTime | unsupported | unavailable (operation : String)
  | subtraction | castRange | missingInput (name : String)
  | invalidPoint
  | missingMap | mapType | mapValue | evaluation
  deriving BEq

structure EvaluationFailure where
  code : FailureCode
  detail : String

private inductive SourceOperation where
  | jubjub_pointValid
  | jubjubFromCoordinates
  | jubjubMulGenerator
  | jubjubMul
  | jubjubAdd
  | jubjubNeg
  | hashToCurve
  | foreign_pointAdd
  | curveMul
  | curveMulGenerator
  | foreign_pointToBytes
  | foreign_pointFromBytes
  | transientHash
  | opaqueBytesCompress
  | sha512
  | keccak256
  | jubjubToBytes32
  | jubjubFromBytes32
  | poseidon2
  deriving Lean.ToJson, Lean.FromJson

private def SourceOperation.label : SourceOperation → String
  | .jubjub_pointValid => "jubjub.pointValid"
  | .jubjubFromCoordinates => "jubjubFromCoordinates"
  | .jubjubMulGenerator => "jubjubMulGenerator"
  | .jubjubMul => "jubjubMul"
  | .jubjubAdd => "jubjubAdd"
  | .jubjubNeg => "jubjubNeg"
  | .hashToCurve => "hashToCurve"
  | .foreign_pointAdd => "foreign.pointAdd"
  | .curveMul => "curveMul"
  | .curveMulGenerator => "curveMulGenerator"
  | .foreign_pointToBytes => "foreign.pointToBytes"
  | .foreign_pointFromBytes => "foreign.pointFromBytes"
  | .transientHash => "transientHash"
  | .opaqueBytesCompress => "opaqueBytesCompress"
  | .sha512 => "sha512"
  | .keccak256 => "keccak256"
  | .jubjubToBytes32 => "jubjubToBytes32"
  | .jubjubFromBytes32 => "jubjubFromBytes32"
  | .poseidon2 => "poseidon2"

private def unavailable (op : SourceOperation) : Except String α :=
  .error ("noctium.unavailable:" ++ (Lean.toJson op).compress)

private def unavailableFunction (raw : String) : Option String := do
  let json ← raw.dropPrefix? "noctium.unavailable:"
  let value ← (Lean.Json.parse json.toString).toOption
  let op : SourceOperation ← (Lean.fromJson? value).toOption
  return op.label

def encodeIssue (issue : EvaluationIssue) : String :=
  "noctium.issue:" ++ (Lean.toJson issue).compress

private def decodeIssue (raw : String) : Option EvaluationIssue := do
  let json ← raw.dropPrefix? "noctium.issue:"
  let value ← (Lean.Json.parse json.toString).toOption
  (Lean.fromJson? value).toOption

def classify (raw : String) : EvaluationFailure := Id.run do
  if let some issue := decodeIssue raw then
    let code : FailureCode := match issue with
      | .unsupportedKey | .unsupportedField => .unsupported
      | .guardFailed => .guardFailed
      | .constraint => .constraint
      | .expressionAssertion => .expressionAssertion
      | .duplicateKey => .duplicateKey
      | .emptyList => .emptyList
      | .counterUnderflow => .counterUnderflow
      | .missingTime => .missingTime
      | .claim => .unavailable "claimContractCall"
      | .address => .unavailable "readSelf"
      | .missingInput name => .missingInput name
      | .missingKey _ => .missingKey
      | .missingMap _ => .missingMap
      | .mapType _ => .mapType
      | .mapValue _ => .mapValue
    return ⟨code, issue.message⟩
  let code : FailureCode := match raw with
    | "no such point" => .invalidPoint
    | "required contract caller mismatch" => .wrongCaller
    | "unsigned subtraction underflow" => .subtraction
    | "scalar conversion exceeds unsigned bound" => .castRange
    | _ => (unavailableFunction raw).map FailureCode.unavailable |>.getD .evaluation
  return ⟨code, raw⟩

def callerRefusal := "wrongCaller"

def FailureCode.preparation : FailureCode → Option String
  | .wrongCaller => some callerRefusal
  | .duplicateKey => some "duplicateKey"
  | .emptyList => some "emptyList"
  | .counterUnderflow => some "counterUnderflow"
  | .missingKey => some "missingKey"
  | _ => none

def FailureCode.isRefusal (code : FailureCode) : _root_.Bool :=
  code == .invalidPoint || code == .guardFailed || code == .constraint || code.preparation.isSome

def FailureCode.changed : FailureCode → Lean.Json
  | .unsupported | .missingTime | .unavailable _ => .null
  | _ => .bool Bool.true

def FailureCode.advice : FailureCode → Option String
  | .expressionAssertion => some "An assertion inside an expression refused this call. Move the assertion to its own line to test it by name."
  | .castRange => some "A cast, sum or product exceeds its type’s range. Assert the limit before it."
  | .subtraction => some "Subtraction below zero. Assert b <= a before a - b."
  | .counterUnderflow => some "Counter subtraction below zero. Check the balance before decrementing."
  | .emptyList => some "Cannot read the head of an empty list. Check the length before reading."
  | _ => none

def Call.privateFailure (call : Call) (span : SourceSpan) (code : FailureCode) : String := Id.run do
  match code with
  | .guardFailed => return EvaluationIssue.guardFailed.message
  | .constraint => return EvaluationIssue.constraint.message
  | .missingInput name =>
    if call.entry.circuit.inputs.any (·.name == name) then return (EvaluationIssue.missingInput name).message
    return "Missing private input. Supply all declared arguments."
  | .subtraction =>
    return "Subtraction below zero. Assert b <= a and guard the write with 'when b <= a' for a - b."
  | .castRange =>
    if let some (_, .writeMap name ..) := (call.entry.effectSpans.zip call.entry.effects).find? (·.1 == span) then
      return s!"private call failed writing map '{name}'.\nhelp: Check the cast range. Assert the bound and guard the write with the same condition."
    return code.advice.getD ""
  | _ => if let some advice := code.advice then return advice
  let some (_, effect) := (call.entry.effectSpans.zip call.entry.effects).find? (·.1 == span)
    | return if span == call.entry.circuit.span then
        "Private input or circuit evaluation failed. Check the declared argument types and circuit expressions."
      else "Private entry evaluation failed. Check the entry arguments and starting state."
  match code, effect with
  | _, .readMap name .. =>
    let help := match code with
      | .missingKey => "Key absent. Check membership with 'member' and guard the read with 'when'. A skipped read gives zero. If a missing entry must fail, assert membership before the read."
      | .missingMap => "Map absent. Initialize the map before this call."
      | .mapType => "Stored value has the wrong type. Match the declared map value type."
      | .mapValue => "Invalid stored value. Check the declared range and test setup."
      | _ => "Check the read condition and key expression against the map declaration."
    return s!"private call failed reading map '{name}'.\nhelp: {help}"
  | _, _ => return "Private state operation failed. Check the expression types and starting state."

def context : EvalContext := {
  modulus := Field.modulus
  persistentHash32 := fun bytes =>
    pure ((EntryPointHash.sha256Bytes ⟨(bytes.map UInt8.ofNat).toArray⟩).map UInt8.toNat)
  poseidon2 := fun _ _ _ => unavailable .poseidon2
  jubjub := {
    pointValid := fun _ => unavailable .jubjub_pointValid
    fromCoordinates := fun _ _ => unavailable .jubjubFromCoordinates
    mulGenerator := fun _ => unavailable .jubjubMulGenerator
    mul := fun _ _ => unavailable .jubjubMul
    add := fun _ _ => unavailable .jubjubAdd
    neg := fun _ => unavailable .jubjubNeg
    hashToCurve := fun _ => unavailable .hashToCurve
  }
  foreign := {
    pointAdd := fun _ _ _ => unavailable .foreign_pointAdd
    pointMul := fun _ _ _ => unavailable .curveMul
    mulGenerator := fun _ _ => unavailable .curveMulGenerator
    pointToBytes := fun _ _ => unavailable .foreign_pointToBytes
    pointFromBytes := fun _ _ => unavailable .foreign_pointFromBytes
  }
  transientHash := fun _ => unavailable .transientHash
  opaqueBytesCompress := fun _ => unavailable .opaqueBytesCompress
  sha512 := fun _ => unavailable .sha512
  keccak256 := fun _ => unavailable .keccak256
  jubjubToBytes32 := fun _ => unavailable .jubjubToBytes32
  jubjubFromBytes32 := fun _ => unavailable .jubjubFromBytes32
}

def constructorFailure (contract : Contract) (args : EvalEnv) (sites : List RuleLocation) (ctx : EvalContext) : String := Id.run do
  let ctor := contract.constructor.getD {}
  let run := fun count =>
    ({ ctor with actions := ctor.actions.take count, mapInserts := [], setInserts := [] } : Constructor).run
      ctx args contract.state encodeIssue
  for (index, message, file, line, column) in sites do
    if let some (.step (.require _) _) := ctor.actions[index]? then
      if (run index).isOk then
        if let .error reason := run (index + 1) then
          if (classify reason).code == .guardFailed then return s!"Deployment refused: {message} at {file}:{line}:{column}"
  return "Deployment refused, but cannot tell which rule. Check the constructor assertions."

end Noctium.Testing
