import Noctium.Witness.Semantics.Machine

namespace Noctium.Witness.Semantics.Internal
open Helpers

def runtimeTy : RuntimeValue → Option Ty
  | .unit => none
  | .scalar (.record _) => none
  | .scalar (.native _) => some .native
  | .scalar (.bool _) => some .bool
  | .scalar (.uint maximum _) => some (.uint maximum)
  | .scalar (.bytes length _) => some (.bytes length)
  | .scalar (.opaqueBytes _) => some .opaqueBytes
  | .scalar (.opaqueString _) => some .opaqueString
  | .scalar (.jubjubScalar _) => some .jubjubScalar
  | .scalar (.jubjubPoint _ _) => some .jubjubPoint
  | .scalar (.foreignBase curve _) => some (.foreign (.base curve))
  | .scalar (.foreignScalar curve _) => some (.foreign (.scalar curve))
  | .scalar (.foreignPoint curve _) => some (.foreign (.point curve))
  | .aggregate .. => none

def resultTypeOfRuntime : RuntimeValue → ResultType
  | .unit => .unit
  | .scalar (.record _) => .composite .unit
  | .scalar (.native _) => .scalar .native
  | .scalar (.bool _) => .scalar .bool
  | .scalar (.uint maximum _) => .scalar (.uint maximum)
  | .scalar (.bytes length _) => .scalar (.bytes length)
  | .scalar (.opaqueBytes _) => .scalar .opaqueBytes
  | .scalar (.opaqueString _) => .scalar .opaqueString
  | .scalar (.jubjubScalar _) => .scalar .jubjubScalar
  | .scalar (.jubjubPoint _ _) => .scalar .jubjubPoint
  | .scalar (.foreignBase curve _) => .scalar (.foreign (.base curve))
  | .scalar (.foreignScalar curve _) => .scalar (.foreign (.scalar curve))
  | .scalar (.foreignPoint curve _) => .scalar (.foreign (.point curve))
  | .aggregate type _ _ => .composite type

def canonicalScalar (context : EvalContext) (value : Noctium.Value) : Bool :=
  match value with
  | .native number => number < context.modulus
  | .bool _ => true
  | .uint maximum number =>
      maximum ≤ ScalarPolicy.maxUint && number ≤ maximum && number < context.modulus
  | .bytes .. | .opaqueBytes .. | .opaqueString .. | .jubjubScalar .. | .jubjubPoint ..
  | .foreignBase .. | .foreignScalar .. | .foreignPoint .. | .record _ => false

def runtimeMatches (program : Program) (context : EvalContext)
    (expected : ResultType) (value : RuntimeValue) : Bool := Id.run do
  match expected, value with
  | .unit, .unit => return true
  | .scalar ty, .scalar scalar =>
      return runtimeTy (.scalar scalar) == some ty && canonicalScalar context scalar
  | .composite type, .aggregate actual fingerprint leaves =>
      if !(actual == type) then return false
      match Types.compileType program.composites type with
      | .error _ => return false
      | .ok compiled =>
        return compiled.fingerprint == fingerprint &&
          (Types.unflattenChecked compiled leaves).isOk
  | _, _ => return false

def runtimeScalar (value : RuntimeValue) : Except String Noctium.Value :=
  match value with
  | .scalar scalar => pure scalar
  | _ => .error "native witness execution expected a scalar"

def scalarPolicyValue (value : Noctium.Value) : Except String ScalarPolicy.Value :=
  match value with
  | .native number => pure ⟨.native, number⟩
  | .bool boolean => pure ⟨.bool, if boolean then 1 else 0⟩
  | .uint maximum number => pure ⟨.uint maximum, number⟩
  | .bytes .. | .opaqueBytes .. | .opaqueString .. | .jubjubScalar .. | .jubjubPoint ..
  | .foreignBase .. | .foreignScalar .. | .foreignPoint .. | .record _ =>
      .error "native witness arithmetic requires a Native, Bool or UInt scalar"

def runtimeScalarOfPolicy (value : ScalarPolicy.Value) : RuntimeValue :=
  match value.kind with
  | .native => .scalar (.native value.number)
  | .bool => .scalar (.bool (value.number != 0))
  | .uint maximum => .scalar (.uint maximum value.number)
  | .bytes _ | .opaqueBytes | .jubjubScalar | .jubjubPoint | .foreign _ => .unit

def castRuntime (context : EvalContext) (target : Ty) (value : RuntimeValue) :
    Except String RuntimeValue := do
  let scalar ← runtimeScalar value
  let policy ← scalarPolicyValue scalar
  let result ← ScalarPolicy.cast policy target.scalarKind
  let result := runtimeScalarOfPolicy result
  let .scalar resultValue := result | throw "native witness execution expected a scalar"
  unless canonicalScalar context resultValue do throw "noncanonical scalar conversion"
  pure result

def writeState (state : List (String × RuntimeValue)) (key : String)
    (value : RuntimeValue) : List (String × RuntimeValue) :=
  (key, value) :: state.filter (·.1 != key)

def sameRuntimeValues (left right : List RuntimeValue) : Bool :=
  left.length == right.length && (left.zip right).all fun (a, b) => a == b

def scalarNumber : Noctium.Value → Except String Nat
  | .native number | .uint _ number => pure number
  | .bool value => pure (if value then 1 else 0)
  | .bytes .. | .opaqueBytes .. | .opaqueString .. | .jubjubScalar .. | .jubjubPoint ..
  | .foreignBase .. | .foreignScalar .. | .foreignPoint .. | .record _ =>
      .error "native witness index or composite leaf is not numeric"

def commonScalarType (left right : Ty) : Except String Ty := do
  if Helpers.subtype (.scalar left) (.scalar right) then pure right
  else if Helpers.subtype (.scalar right) (.scalar left) then pure left
  else .error "native witness execution found incompatible scalar types"

private def runtimeEquality (composites : Types.CompositeEnv) (context : EvalContext)
    (left right : RuntimeValue) : Except String Bool := do
  match left, right with
  | .aggregate leftType _ leftLeaves, .aggregate rightType _ rightLeaves => do
      let program : Program := {composites}
      discard ((Helpers.checkedAggregateEquality program {} leftType rightType).mapError
        (·.message))
      unless runtimeMatches program context (.composite leftType) left do
        throw "native witness equality found an invalid left aggregate operand"
      unless runtimeMatches program context (.composite rightType) right do
        throw "native witness equality found an invalid right aggregate operand"
      pure (leftLeaves == rightLeaves)
  | _, _ => do
      let left ← runtimeScalar left
      let right ← runtimeScalar right
      let leftTy := (runtimeTy (.scalar left)).getD .native
      let rightTy := (runtimeTy (.scalar right)).getD .native
      let ty ← commonScalarType leftTy rightTy
      let left ← castRuntime context ty (.scalar left)
      let right ← castRuntime context ty (.scalar right)
      pure (left == right)

def unsignedOrder : List RuntimeValue → Except String RuntimeValue
  | [.scalar (.uint _ a), .scalar (.uint _ b)] => pure (.scalar (.bool (decide (a < b))))
  | _ => throw "order comparison requires UInt operands"

def equalityPost (composites : Types.CompositeEnv) (context : EvalContext)
    (values : List RuntimeValue) : MachineM RuntimeValue := do
  let some left := values[0]? | fail "equality left operand missing"
  let some right := values[1]? | fail "equality right operand missing"
  let equal ← liftResult (runtimeEquality composites context left right)
  pure (.scalar (.bool equal))

def makeAggregateRuntime (program : Program) (type : Types.CompositeType)
    (leaves : List Nat) : Except String RuntimeValue := do
  let compiled ← (Types.compileType program.composites type).mapError (·.message)
  let checked ← (Types.unflattenChecked compiled leaves).mapError id
  pure (.aggregate type compiled.fingerprint checked.leaves)

def fromSomeTypedValue (value : Types.SomeTypedValue) : RuntimeValue := Id.run do
  let compiled := value.1
  let typed := value.2
  match compiled.type with
  | .unit => return .aggregate .unit compiled.fingerprint typed.leaves
  | .scalar .native => return .scalar (.native (typed.leaves.headD 0))
  | .scalar .bool => return .scalar (.bool (typed.leaves.headD 0 != 0))
  | .scalar (.uint maximum) => return .scalar (.uint maximum (typed.leaves.headD 0))
  | type => return .aggregate type compiled.fingerprint typed.leaves

def aggregateLeaves (program : Program) (type : Types.CompositeType)
    (value : RuntimeValue) : Except String (Types.CompiledType × Types.AggregateValue) := do
  let .aggregate actual fingerprint leaves := value
    | .error "native witness execution expected a checked aggregate"
  unless actual == type do .error "aggregate logical type identity mismatch"
  let compiled ← (Types.compileType program.composites type).mapError (·.message)
  unless compiled.fingerprint == fingerprint do .error "aggregate fingerprint identity mismatch"
  let typed ← (Types.unflattenChecked compiled leaves).mapError id
  pure (compiled, typed.value)

def coerceRuntime (program : Program) (context : EvalContext)
    (expected : ResultType) (value : RuntimeValue) : Except String RuntimeValue := do
  unless Helpers.subtype (resultTypeOfRuntime value) expected do
    .error "native witness execution type mismatch"
  match expected, value with
  | .unit, .unit => pure .unit
  | .scalar ty, .scalar _ => castRuntime context ty value
  | .composite type, .aggregate _ _ leaves => makeAggregateRuntime program type leaves
  | _, _ => .error "native witness execution type mismatch"

def coerceArguments (program : Program) (context : EvalContext)
    (parameters : List WitnessParameter) (arguments : List RuntimeValue) :
    Except String (List RuntimeValue) := do
  unless parameters.length == arguments.length do .error "typed witness argument arity mismatch"
  (parameters.zip arguments).mapM fun (parameter, argument) =>
    coerceRuntime program context parameter.type argument

def compositeInputRuntime (program : Program) (type : Types.CompositeType)
    (inputName : String) (inputs : List (String × RuntimeValue)) :
    Except String RuntimeValue := do
  let compiled ← (Types.compileType program.composites type).mapError (·.message)
  let names := (Helpers.sourceLeafPaths compiled.checked.value "").map (inputName ++ ·)
  let values ← names.mapM fun name => do
    let some (.scalar (.native value)) := inputs.lookup name
      | .error s!"missing or mistyped aggregate input '{name}'"
    pure value
  let typed ← (Types.unflattenChecked compiled values).mapError id
  pure (.aggregate type compiled.fingerprint typed.leaves)

end Noctium.Witness.Semantics.Internal
