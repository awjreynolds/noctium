import Noctium.Witness.Semantics.HostBoundary

namespace Noctium.Witness.Semantics.Internal
open Helpers

def entrypoint (program : Program) (entryName : String) :
    Except String (Export × Declaration) := do
  let some foundEntry := program.exports.find? (·.name == entryName)
    | .error s!"unknown witness entrypoint '{entryName}'"
  let some declaration := program.declarations.find? (·.id == foundEntry.target)
    | .error "witness entrypoint declaration is missing"
  pure (foundEntry, declaration)

def entryEnvironment (program : Program) (context : EvalContext)
    (entryName : String) (inputs : List (String × RuntimeValue)) :
    Except String (List (String × RuntimeValue)) := do
  let (foundEntry, declaration) ← entrypoint program entryName
  let mut scalarInputs := foundEntry.inputs
  let mut aggregateInputs := foundEntry.compositeInputs
  let mut environment := []
  for parameter in declaration.parameters do
    match declaration.parameterType parameter with
    | .scalar target =>
        let some input := scalarInputs.head? | .error "witness scalar input signature mismatch"
        scalarInputs := scalarInputs.drop 1
        let some value := inputs.lookup input.name | .error s!"missing input '{input.name}'"
        let value ← castRuntime context target value
        environment := environment ++ [(parameter.name, value)]
    | .composite type =>
        let some input := aggregateInputs.head? | .error "witness aggregate input signature mismatch"
        aggregateInputs := aggregateInputs.drop 1
        unless input.type == type do .error "witness aggregate input identity mismatch"
        let value ← compositeInputRuntime program type input.name inputs
        environment := environment ++ [(parameter.name, value)]
    | .unit => .error "witness entry parameters cannot be Unit"
  unless scalarInputs.isEmpty && aggregateInputs.isEmpty do
    .error "witness entry input signature has unused parameters"
  pure environment

def helperEnvironment (program : Program) (context : EvalContext)
    (target : Declaration) (arguments : List RuntimeValue) :
    Except String (List (String × RuntimeValue)) := do
  unless arguments.length == target.parameters.length do .error "helper call arity mismatch"
  let mut environment := []
  for (parameter, argument) in target.parameters.zip arguments do
    let value ← coerceRuntime program context (target.parameterType parameter) argument
    environment := environment ++ [(parameter.name, value)]
  pure environment

private def branchChoice : RuntimeValue → Except String Bool
  | .scalar (.bool selected) => .ok selected
  | _ => .error "helper branch requires Bool"

mutual
  def evalTerm : Nat → Program → EvalContext → HostGrants → Provider → Nat →
      List (String × RuntimeValue) → Term → MachineM RuntimeValue
    | 0, _, _, _, _, _, _, _ => fail "native witness execution fuel exhausted"
    | fuel + 1, program, context, grants, provider, scope, environment, term => do
      match term with
      | .unit => pure .unit
      | .native number =>
          if number < context.modulus then pure (.scalar (.native number))
          else fail "noncanonical native constant"
      | .bool value => pure (.scalar (.bool value))
      | .uint maximum number =>
          if canonicalScalar context (.uint maximum number) then pure (.scalar (.uint maximum number))
          else fail "noncanonical bounded unsigned constant"
      | .ref name =>
          match environment.lookup name with
          | some value => pure value
          | none => fail s!"unbound source value '{name}'"
      | .binary operation left right => do
          let values ← evalTerms fuel program context grants provider scope environment [left, right]
          let some left := values[0]? | fail "binary left operand missing"
          let some right := values[1]? | fail "binary right operand missing"
          let left ← liftResult (runtimeScalar left)
          let right ← liftResult (runtimeScalar right)
          let left ← liftResult (scalarPolicyValue left)
          let right ← liftResult (scalarPolicyValue right)
          let result ← liftResult (ScalarPolicy.evaluate operation left right)
          let value := runtimeScalarOfPolicy result
          match value with
          | .scalar scalar =>
              if canonicalScalar context scalar then pure value else fail "noncanonical arithmetic result"
          | _ => fail "invalid arithmetic result"
      | .ult left right => do
          let values ← evalTerms fuel program context grants provider scope environment [left, right]
          liftResult (unsignedOrder values)
      | .eq left right => do
          let values ← evalTerms fuel program context grants provider scope environment [left, right]
          equalityPost program.composites context values
      | .cast target value => do
          let value ← evalTerm fuel program context grants provider scope environment value
          liftResult (castRuntime context target value)
      | .castNominalUInt target value => do
          let value ← evalTerm fuel program context grants provider scope environment value
          liftResult (castRuntime context (.uint target.maximum) value)
      | .castNominalField _ value => do
          let value ← evalTerm fuel program context grants provider scope environment value
          liftResult (castRuntime context .native value)
      | .disclose _ value | .at _ value =>
          evalTerm fuel program context grants provider scope environment value
      | .select condition yes no => do
          let values ← evalTerms fuel program context grants provider scope environment [condition, yes, no]
          let some condition := values[0]? | fail "selection condition missing"
          let some yes := values[1]? | fail "selection true value missing"
          let some no := values[2]? | fail "selection false value missing"
          let condition ← liftResult (runtimeScalar condition)
          let .bool selected := condition | fail "selection condition is not Bool"
          let yesType := (runtimeTy yes).getD .native
          let noType := (runtimeTy no).getD .native
          let resultType ← liftResult (commonScalarType yesType noType)
          let yes ← liftResult (castRuntime context resultType yes)
          let no ← liftResult (castRuntime context resultType no)
          pure (if selected then yes else no)
      | .witnessCall site name arguments => do
          let arguments ← evalTerms fuel program context grants provider scope environment arguments
          executeWitnessCall program context grants provider site name arguments
      | .call name arguments => do
          let arguments ← evalTerms fuel program context grants provider scope environment arguments
          let types := arguments.map resultTypeOfRuntime
          let target ← liftResult ((Helpers.resolve program scope name types).mapError (·.message))
          let helperEnv ← liftResult (helperEnvironment program context target arguments)
          let state ← get
          withCallPath (state.path ++ [target.id])
            (evalBody fuel program context grants provider target helperEnv target.body)
      | .poseidon2 domain left right => do
          let values ← evalTerms fuel program context grants provider scope environment [left, right]
          let some left := values[0]? | fail "Poseidon left operand missing"
          let some right := values[1]? | fail "Poseidon right operand missing"
          let left ← liftResult (castRuntime context .native left)
          let right ← liftResult (castRuntime context .native right)
          let left ← liftResult (runtimeScalar left)
          let right ← liftResult (runtimeScalar right)
          let .native left := left | fail "Poseidon left operand is not Native"
          let .native right := right | fail "Poseidon right operand is not Native"
          if domain >= context.modulus then fail "noncanonical Poseidon domain"
          else
            match context.poseidon2 domain left right with
            | .error message => fail message
            | .ok result =>
                if result < context.modulus then pure (.scalar (.native result))
                else fail "Poseidon oracle returned noncanonical output"
      | .composite type leaves => do
          let compiled ← liftResult ((Types.compileType program.composites type).mapError (·.message))
          let values ← evalTerms fuel program context grants provider scope environment leaves
          let expected := Helpers.sourceLeafTypes compiled.checked.value
          unless values.length == expected.length do fail "composite source leaf count mismatch"
          let mut numbers := []
          for (expectedTy, value) in expected.zip values do
            let value ← liftResult (castRuntime context expectedTy value)
            let value ← liftResult (runtimeScalar value)
            let number ← liftResult (scalarNumber value)
            numbers := numbers ++ [number]
          liftResult (makeAggregateRuntime program type numbers)
      | .project value projection => do
          let value ← evalTerm fuel program context grants provider scope environment value
          let .aggregate type _ leaves := value | fail "aggregate projection requires a checked value"
          let (compiled, _) ← liftResult (aggregateLeaves program type value)
          let typed ← liftResult ((Types.unflattenChecked compiled leaves).mapError id)
          let selected ← liftResult ((Types.project compiled typed projection).mapError id)
          pure (fromSomeTypedValue selected)
      | .index value index => do
          let values ← evalTerms fuel program context grants provider scope environment [value, index]
          let some parent := values[0]? | fail "aggregate index base missing"
          let some selectedIndex := values[1]? | fail "aggregate index expression missing"
          let .aggregate type _ leaves := parent | fail "dynamic index base is not an aggregate"
          let .vector length _ := type | fail "dynamic index base is not a fixed vector"
          let index ← liftResult (runtimeScalar selectedIndex)
          let position ← liftResult (scalarNumber index)
          if position >= length then fail "aggregate vector index out of bounds"
          else
            let (compiled, _) ← liftResult (aggregateLeaves program type parent)
            let typed ← liftResult ((Types.unflattenChecked compiled leaves).mapError id)
            let selected ← liftResult ((Types.project compiled typed (.vectorIndex position)).mapError id)
            pure (fromSomeTypedValue selected)
      | .boolAnd .. | .boolOr .. | .boolXor .. | .curve .. | .bytes ..
      | .bytes32Literal .. | .opaqueBytesEmpty | .opaqueStringEmpty
      | .foreignConstant .. | .witness _ _ | .ite ..
      | .andThen .. | .orElse .. | .effect .. | .bytesAt .. =>
          fail "source term is outside the bounded native replay semantics"
  termination_by fuel _ _ _ _ _ _ _ => fuel
  decreasing_by all_goals omega

  def evalTerms : Nat → Program → EvalContext → HostGrants → Provider → Nat →
      List (String × RuntimeValue) → List Term → MachineM (List RuntimeValue)
    | 0, _, _, _, _, _, _, [] => pure []
    | 0, _, _, _, _, _, _, _ :: _ => fail "native witness execution fuel exhausted"
    | _fuel + 1, _program, _context, _grants, _provider, _scope, _environment, [] => pure []
    | fuel + 1, program, context, grants, provider, scope, environment, term :: rest => do
        let value ← evalTerm fuel program context grants provider scope environment term
        let values ← evalTerms fuel program context grants provider scope environment rest
        pure (value :: values)
  termination_by fuel _ _ _ _ _ _ _ => fuel
  decreasing_by all_goals omega

  def evalBody : Nat → Program → EvalContext → HostGrants → Provider → Declaration →
      List (String × RuntimeValue) → List Statement → MachineM RuntimeValue
    | 0, _, _, _, _, _, _, [] => pure .unit
    | 0, _, _, _, _, _, _, _ :: _ => fail "native witness execution fuel exhausted"
    | _fuel + 1, _, _, _, _, _, _, [] => pure .unit
    | fuel + 1, program, context, grants, provider, declaration, environment, statement :: rest =>
          match statement with
          | .return none => liftResult (coerceRuntime program context declaration.result .unit)
          | .return (some term) => do
              let value ← evalTerm fuel program context grants provider declaration.id.scope environment term
              liftResult (coerceRuntime program context declaration.result value)
          | .bind name ty term => do
              let value ← evalTerm fuel program context grants provider declaration.id.scope environment term
              let value ← liftResult (coerceRuntime program context ty value)
              evalBody fuel program context grants provider declaration ((name, value) :: environment) rest
          | .evaluate term => do
              discard (evalTerm fuel program context grants provider declaration.id.scope environment term)
              evalBody fuel program context grants provider declaration environment rest
          | .assert term _ => do
              let value ← evalTerm fuel program context grants provider declaration.id.scope environment term
              let value ← liftResult (runtimeScalar value)
              match value with
              | .bool true => evalBody fuel program context grants provider declaration environment rest
              | .bool false => fail "helper assertion failed"
              | _ => fail "helper assertion requires Bool"
          | .stage capability key ty term => do
              let value ← evalTerm fuel program context grants provider declaration.id.scope environment term
              let value ← stageCast program context ty value
              let state ← get
              stageContinue grants capability key value state
                (evalBody fuel program context grants provider declaration environment rest)
          | .readCell .. | .writeCell .. =>
              fail "ledger state statements are outside the bounded native replay semantics"
          | .readMap .. | .readMember .. | .writeMap .. =>
              fail "ledger state statements are outside the bounded native replay semantics"
          | .branch condition yes no => do
              let value ← evalTerm fuel program context grants provider declaration.id.scope environment condition
              let selected ← liftResult (branchChoice value)
              -- Only the selected arm changes the tape and private journal.
              -- Its local bindings do not escape to the continuation.
              evalBody fuel program context grants provider declaration environment
                (if selected then yes else no) >>= fun _ =>
                  evalBody fuel program context grants provider declaration environment rest
          | .forRange .. =>
              fail "structured control is outside the bounded native replay semantics"
          | .emitEvent .. =>
              fail "event statements are outside the bounded native replay semantics"
          | .claimShielded .. =>
              fail "shielded claim statements are outside the bounded native replay semantics"
          | .claimContractCall .. =>
              fail "contract-call claim statements are outside the bounded native replay semantics"
  termination_by fuel _ _ _ _ _ _ _ => fuel
  decreasing_by all_goals omega
end

end Noctium.Witness.Semantics.Internal
