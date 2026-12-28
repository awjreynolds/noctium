import Noctium.Helpers.Program

namespace Noctium.Helpers

def Internal.fail (span : SourceSpan) (message : String) : Except Diagnostic α :=
  .error {span, message}

def Internal.liftError (span : SourceSpan) (value : Except String α) : Except Diagnostic α :=
  match value with
  | .ok result => .ok result
  | .error message => fail span message

/-- Local compiler resource policy, independent of Compact language limits.
Expanded nodes are a conservative preflight bound, not an emitted-node count. -/
structure Limits where
  maxDeclarations : Nat := 256
  maxScopes : Nat := 256
  maxExports : Nat := 256
  maxParameters : Nat := 64
  maxSourceNodes : Nat := 16384
  maxSourceDepth : Nat := 128
  maxCallDepth : Nat := 64
  maxAnalysisSteps : Nat := 65536
  maxExpandedNodes : Nat := 65536
  maxExpandedDepth : Nat := 256
  maxExecutionSteps : Nat := 131072
  deriving Repr

def Internal.byteArgumentLimit (limits : Limits) : BytesOp → Nat
  | .jubjubSchnorrChallenge => maxSchnorrMessageFields + 2
  | _ => limits.maxParameters

def Internal.curveArgumentLimit (limits : Limits) : CurveOp → Nat
  | .hashToCurve _ => Types.maxCryptoOperands
  | _ => limits.maxParameters

def Internal.resource (span : SourceSpan) (kind : String) : Except Diagnostic α :=
  fail span s!"helper resource limit exceeded: {kind}"

private def maxForRangeEndpoint : Nat := 2 ^ 248 - 1

def Internal.validateCurveArity (span : SourceSpan) (operation : CurveOp) (arguments : List Term) :
    Except Diagnostic Unit := do
  if let .hashToCurve arity := operation then
    if arity > Types.maxCryptoOperands then resource span "hashToCurve field count"
    unless arity == arguments.length do fail span "hashToCurve argument count mismatch"
  if let .foreignEncodedField kind index := operation then
    unless index < kind.encodedFieldCount do
      fail span "foreign encoded field index is out of range"

def Internal.validateLimits (limits : Limits) : Except Diagnostic Unit := do
  let hard : Limits := {}
  let fields := [
    ("declarations", limits.maxDeclarations, hard.maxDeclarations),
    ("scopes", limits.maxScopes, hard.maxScopes),
    ("exports", limits.maxExports, hard.maxExports),
    ("parameters", limits.maxParameters, hard.maxParameters),
    ("source nodes", limits.maxSourceNodes, hard.maxSourceNodes),
    ("source depth", limits.maxSourceDepth, hard.maxSourceDepth),
    ("call depth", limits.maxCallDepth, hard.maxCallDepth),
    ("call analysis steps", limits.maxAnalysisSteps, hard.maxAnalysisSteps),
    ("expanded nodes", limits.maxExpandedNodes, hard.maxExpandedNodes),
    ("expanded depth", limits.maxExpandedDepth, hard.maxExpandedDepth),
    ("execution steps", limits.maxExecutionSteps, hard.maxExecutionSteps)]
  for (name, actual, maximum) in fields do
    if actual > maximum then resource {} s!"requested {name} exceeds hard policy"

def Internal.textMetadata (text : String) : Except Diagnostic Unit := do
  if text.utf8ByteSize > 1024 then resource {} "metadata text"

def Internal.validateRangeBounds (span : SourceSpan) (index : String) (start stop : Nat) :
    Except Diagnostic Nat := do
  textMetadata index
  if start > maxForRangeEndpoint || stop > maxForRangeEndpoint then
    resource span "finite range endpoint"
  if start > stop then fail span "finite range start exceeds its stop"
  let count := stop - start
  if count > Types.maxSequenceLength then resource span "finite range length"
  pure count

def validWitnessIdentifier (name : String) : Bool :=
  !name.isEmpty && name.utf8ByteSize ≤ 128 && name.toList.all (fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || "_-.:".contains c)

def Internal.spanMetadata (span : SourceSpan) : Except Diagnostic Unit := do
  if span.file.utf8ByteSize > 1024 || span.line > 1000000000 || span.column > 1000000000 then
    resource {} "source-span metadata"

end Noctium.Helpers
