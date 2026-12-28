import Noctium.Helpers.Specialization.AggregateCasts
import Noctium.Helpers.Specialization.TypeInstances

namespace Noctium.Helpers.Specialization

open Noctium
open Noctium.Helpers.Specialization.Internal

attribute [local instance] instInhabitedDiagnostic

namespace Internal

mutual
  private partial def specializeDeclaration (limits : Limits) (span : SourceSpan)
      (declaration : Declaration) (arguments : List Argument)
      (types : TypeEnvironment) (naturals : NaturalEnvironment) : SpecializeM Instance := do
    let (keyArguments, typeEnv, naturalEnv) ← bindArguments limits span
      declaration.parameters arguments types naturals
    specializeInstance limits span declaration keyArguments typeEnv naturalEnv

  partial def specializeInstance (limits : Limits) (span : SourceSpan)
      (declaration : Declaration) (arguments : List SpecializationArgument)
      (types : TypeEnvironment) (naturals : NaturalEnvironment) : SpecializeM Instance := do
    let key : Key := ⟨declaration.id, arguments⟩
    let state ← get
    if state.activeDeclarations.contains declaration.id then
      liftM (fail span s!"Noctium specialization cycle at declaration {declaration.id.scope}:{declaration.id.ordinal}")
    if let some cached := state.instances.find? (·.key == key) then return cached
    -- Count pending instances as reservations. A parent clone remains active
    -- while its body specializes children, so completed-only counts would let
    -- a deeply nested graph exceed the configured limit before unwinding.
    if state.declarations.length + state.activeDeclarations.length >= limits.maxSpecializations then
      liftM (resource span "specialization count")
    if state.activeDeclarations.length >= limits.maxSpecializationDepth then
      liftM (resource span "specialization call depth")
    let cloneCost := state.declarationCosts.lookup declaration.id |>.getD 1
    chargeExpanded limits span cloneCost
    spendStep span
    let state ← get
    let (target, generatedName) ← allocateHelper declaration.id.scope declaration.span
    let specialized : Instance := {key, target, name := generatedName}
    let callerGeneratedNames := state.activeGeneratedNames
    modify fun state => {state with
      activeDeclarations := declaration.id :: state.activeDeclarations
      activeGeneratedNames := generatedName :: state.activeGeneratedNames}
    let mut parameters := []
    let mut compositeParameters := []
    let mut valueEnvironment : List (String × Helpers.ResultType) := []
    for (name, type) in declaration.values do
      let concrete ← normalizeType limits declaration.span types naturals type
      valueEnvironment := (name, resultType concrete) :: valueEnvironment
      let (parameter, composite?) ← helperParameter declaration.span name concrete
      parameters := parameters ++ [parameter]
      if let some value := composite? then compositeParameters := compositeParameters ++ [value]
    let result ← resultType <$> normalizeType limits declaration.span types naturals declaration.result
    let body ← convertBody limits declaration types naturals valueEnvironment declaration.body
    let generated : Helpers.Declaration := {
      id := target
      name := generatedName
      parameters
      compositeParameters
      result
      body
      declaredPure := declaration.declaredPure
      span := declaration.span}
    modify fun state => {state with
      activeDeclarations := state.activeDeclarations.filter (· != declaration.id)
      activeGeneratedNames := callerGeneratedNames
      declarations := generated :: state.declarations
      instances := specialized :: state.instances}
    pure specialized

  private partial def convertBody (limits : Limits) (declaration : Declaration)
      (types : TypeEnvironment) (naturals : NaturalEnvironment)
      (outerValues : List (String × Helpers.ResultType))
      (body : List Statement) : SpecializeM (List Helpers.Statement) := do
    let mut values := outerValues
    let mut result : Array Helpers.Statement := #[]
    for statement in body do
      spendStep declaration.span
      match statement with
      | .bind name type value => do
        let type ← resultType <$> normalizeType limits declaration.span types naturals type
        let value ← convertTerm limits declaration types naturals values value
        if values.any (·.1 == name) then
          liftM (fail declaration.span s!"duplicate generic helper value '{name}'")
        values := (name, type) :: values
        result := result.push (.bind name type value)
      | .evaluate value => do
        result := result.push (.evaluate (← convertTerm limits declaration types naturals values value))
      | .assert condition => do
        result := result.push (.assert (← convertTerm limits declaration types naturals values condition))
      | .return value => do
        let value ← value.mapM (convertTerm limits declaration types naturals values)
        result := result.push (.return value)
      | .branch condition yes no => do
        let condition ← convertTerm limits declaration types naturals values condition
        let yes ← convertBody limits declaration types naturals values yes
        let no ← convertBody limits declaration types naturals values no
        result := result.push (.branch condition yes no)
      | .forRange index start stop body => do
        let start ← evalNatural limits declaration.span naturals start
        let stop ← evalNatural limits declaration.span naturals stop
        let body ← convertBody limits declaration types naturals
          ((index, .scalar .native) :: values) body
        result := result.push (.forRange index start stop body)
      | .stage capability key type value => do
        let concrete ← normalizeType limits declaration.span types naturals type
        let value ← convertTerm limits declaration types naturals values value
        result := result.push (.stage capability key (resultTypeOfComposite concrete) value)
      | .emitEvent kind payload => do
        let payload ← convertTerm limits declaration types naturals values payload
        result := result.push (.emitEvent kind payload)
      | .claimShielded kind digest => do
        let digest ← convertTerm limits declaration types naturals values digest
        result := result.push (.claimShielded kind digest)
      | .claimContractCall address entryPointHash commitment => do
        let address ← convertTerm limits declaration types naturals values address
        let entryPointHash ← convertTerm limits declaration types naturals values entryPointHash
        let commitment ← convertTerm limits declaration types naturals values commitment
        result := result.push (.claimContractCall address entryPointHash commitment)
    pure result.toList

  private partial def convertTerm (limits : Limits) (declaration : Declaration)
      (types : TypeEnvironment) (naturals : NaturalEnvironment)
      (values : List (String × Helpers.ResultType)) (term : Term) : SpecializeM Helpers.Term := do
    spendStep declaration.span
    match term with
    | .unit => pure .unit
    | .native value => pure (.native value)
    | .bool value => pure (.bool value)
    | .uint maximum value => do
      let maximum ← evalNatural limits declaration.span naturals maximum
      pure (.uint maximum value)
    | .ref name => pure (.ref name)
    | .binary op left right =>
      .binary op <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .boolAnd left right =>
      .boolAnd <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .boolOr left right =>
      .boolOr <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .boolXor left right =>
      .boolXor <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .foreignConstant kind encoding => pure (.foreignConstant kind encoding)
    | .curve operation arguments =>
      .curve operation <$> arguments.mapM (convertTerm limits declaration types naturals values)
    | .bytes operation arguments =>
      .bytes operation <$> arguments.mapM (convertTerm limits declaration types naturals values)
    | .ult left right =>
      .ult <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .eq left right =>
      .eq <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .cast target value => do
      let target ← normalizeType limits declaration.span types naturals target
      let value ← convertTerm limits declaration types naturals values value
      match target with
      | .scalar ty => pure (.cast ty value)
      | _ => aggregateCast limits declaration values target value
    | .disclose span value => .disclose span <$> convertTerm limits declaration types naturals values value
    | .select condition yes no =>
      .select <$> convertTerm limits declaration types naturals values condition <*>
        convertTerm limits declaration types naturals values yes <*>
        convertTerm limits declaration types naturals values no
    | .ite condition yes no =>
      .ite <$> convertTerm limits declaration types naturals values condition <*>
        convertTerm limits declaration types naturals values yes <*>
        convertTerm limits declaration types naturals values no
    | .andThen left right =>
      .andThen <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .orElse left right =>
      .orElse <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .witness name type => do
      let type ← normalizeType limits declaration.span types naturals type
      let .scalar type := type | liftM (fail declaration.span "generic witness signature requires a scalar type")
      pure (.witness name type)
    | .witnessCall sourceSite name arguments => do
      let state ← get
      let some generatedName := state.activeGeneratedNames.head?
        | liftM (fail declaration.span "typed witness call has no active specialization instance")
      let site := generatedName ++ "." ++ sourceSite
      if site.utf8ByteSize > 128 then
        liftM (resource declaration.span "typed witness site identity")
      unless Helpers.validWitnessIdentifier site do
        liftM (fail declaration.span "invalid specialized typed witness site identity")
      let arguments ← arguments.mapM (convertTerm limits declaration types naturals values)
      pure (.witnessCall site name arguments)
    | .poseidon2 domain left right =>
      .poseidon2 domain <$> convertTerm limits declaration types naturals values left <*>
        convertTerm limits declaration types naturals values right
    | .call target arguments callValues => do
      let values ← callValues.mapM (convertTerm limits declaration types naturals values)
      let some targetDeclaration := findDeclaration (← get).source target
        | liftM (fail declaration.span s!"unknown generic helper identity {target.scope}:{target.ordinal}")
      let specialized ← specializeDeclaration limits declaration.span targetDeclaration arguments types naturals
      pure (.call specialized.name values)
    | .composite type leaves => do
      let type ← normalizeType limits declaration.span types naturals type
      let state ← get
      if !state.source.nominalAliases.isEmpty &&
          (state.compositeEnv.reachable type).structures.any (fun item =>
            (state.aliasValue? (.structure item.id)).isSome) then
        liftM (fail declaration.span "nominal aggregate construction requires an explicit cast")
      let leaves ← leaves.mapM (convertTerm limits declaration types naturals values)
      pure (.composite type leaves)
    | .project value projection => do
      let value ← convertTerm limits declaration types naturals values value
      pure (.project (← primitiveOperand declaration values value) projection)
    | .index value index => do
      let value ← convertTerm limits declaration types naturals values value
      let parent ← primitiveOperand declaration values value
      pure (.index parent (← convertTerm limits declaration types naturals values index))
    | .effect kind label value =>
      .effect kind label <$> convertTerm limits declaration types naturals values value
    | .at span value => .at span <$> convertTerm limits declaration types naturals values value
end

end Internal

end Noctium.Helpers.Specialization
