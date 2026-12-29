import Noctium.Witness

namespace Noctium.Witness.Semantics
open Helpers

/- The bounded execution model below accepts this AST fragment only. Control
branches, loops, event and claim effects, new curve/byte terms,
short-circuit terms, old untyped witnesses, and effect fixtures need separate
host semantics and never enter the native replay gate. -/
inductive EligibilityNode where
  | term (value : Term)
  | statement (value : Statement)

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private def eligibilityChildren : EligibilityNode → Option (List EligibilityNode)
  | .statement statement => match statement with
    | .bind _ _ value | .evaluate value | .assert value _ | .stage _ _ _ value =>
        some [.term value]
    | .readCell .. | .writeCell .. | .readMap .. | .readMember .. | .writeMap .. => none
    | .return none => some []
    | .return (some value) => some [.term value]
    | .branch condition yes no =>
        -- A scoped arm must fall through. Each nested branch checks its own arms.
        let arms := yes ++ no
        if arms.any (fun s => match s with | .return _ => true | _ => false) then none
        else some (.term condition :: arms.map EligibilityNode.statement)
    | .forRange .. | .emitEvent .. | .claimShielded ..
    | .claimContractCall .. => none
  | .term term => match term with
    | .unit | .native _ | .bool _ | .uint _ _ | .ref _ => some []
    | .binary _ left right | .ult left right | .eq left right | .poseidon2 _ left right | .index left right =>
        some [.term left, .term right]
    | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .at _ value
    | .project value _ => some [.term value]
    | .select condition yes no => some [.term condition, .term yes, .term no]
    | .witnessCall _ _ arguments | .call _ arguments | .composite _ arguments =>
        some (arguments.map EligibilityNode.term)
    | .boolAnd .. | .boolOr .. | .boolXor .. | .curve .. | .bytes ..
    | .bytes32Literal .. | .opaqueBytesEmpty | .opaqueStringEmpty
    | .foreignConstant .. | .ite .. | .andThen ..
    | .orElse .. | .witness .. | .effect .. | .bytesAt .. => none

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

def nativeEligibleNodes : Nat → List EligibilityNode → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | fuel + 1, node :: rest =>
      match eligibilityChildren node with
      | none => false
      | some children => nativeEligibleNodes fuel (children ++ rest)

def nativeEligibleBody (fuel : Nat) (body : List Statement) : Bool :=
  nativeEligibleNodes fuel (body.map EligibilityNode.statement)

def nativeEligibleProgram (program : Program) : Bool :=
  program.declarations.all (nativeEligibleBody 16384 ∘ Declaration.body)

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

def externalInputSchema (program : Program) (entryName : String) :
    Except String (List Input) := do
  let some entry := program.exports.find? (·.name == entryName)
    | .error s!"unknown helper entrypoint '{entryName}'"
  let mut inputs := entry.inputs
  for aggregate in entry.compositeInputs do
    let compiled ← (Types.compileType program.composites aggregate.type).mapError (·.message)
    inputs := inputs ++ (Helpers.sourceLeafPaths compiled.checked.value "").map fun path => {
      name := aggregate.name ++ path, ty := .native, visibility := aggregate.visibility,
      span := aggregate.span : Input}
  unless uniqueNames (inputs.map (·.name)) do .error "duplicate source input name"
  pure inputs

private def sameInput (left right : Input) : Bool :=
  left.name == right.name && left.ty == right.ty && left.visibility == right.visibility

private def sameInputs (left right : List Input) : Bool :=
  left.length == right.length && (left.zip right).all fun (a, b) => sameInput a b

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

structure NativeAdmission where
  host : Helpers.HostedCircuit
  externalInputs : List Input
  deriving Repr

/-- The gate invokes source control checks, then the real helper compiler on the
exact `Witness.eraseProgram` output consumed by Witness.compile. It binds fresh
leaf names to the compiler-produced call list and rejects unsupported syntax. -/
def admitNativeReplay (limits : Helpers.Limits) (program : Program) (entryName : String) :
    Except String NativeAdmission := do
  unless nativeEligibleProgram program do
    .error "source program is outside the bounded native replay subset"
  discard ((Control.compileTypedWithLimits limits program entryName).mapError (·.message))
  let externalInputs ← externalInputSchema program entryName
  let host ← (Helpers.compileHostedWitnessWithLimits limits (Noctium.Witness.eraseProgram program)
    entryName).mapError (·.message)
  unless sameInputs (host.circuit.inputs.take externalInputs.length) externalInputs do
    .error "native compiler changed the ordered external input schema"
  let freshInputs := host.circuit.inputs.drop externalInputs.length
  let freshNames := host.calls.flatMap (·.inputs)
  unless freshInputs.map (·.name) == freshNames do
    .error "native witness call outputs do not match the compiler input suffix"
  unless freshInputs.all (·.visibility == .private) do
    .error "native witness result leaves must be private inputs"
  unless uniqueNames freshNames do
    .error "native witness compiler reused a fresh result leaf"
  for (call, ordinal) in host.calls.zipIdx do
    unless call.ordinal == ordinal do .error "native witness binding ordinal is noncanonical"
  pure {host, externalInputs}

end Noctium.Witness.Semantics
