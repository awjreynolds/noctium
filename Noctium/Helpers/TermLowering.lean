import Noctium.Helpers.NameResolution
import Noctium.Helpers.ScalarOutputs
import Noctium.Types.ValueExpressions

namespace Noctium.Helpers

open Noctium.Helpers.Internal

namespace Internal

mutual
  private partial def lowerProjectionData (program : Program) (scope : Nat)
      (env : LowerEnv) (span : SourceSpan) (value : Term)
      (projection : Types.Projection) : LowerM ProjectionLowering := do
    let parent ← lowerTerm program scope env span value
    let .composite parentType := parent.ty
      | liftD (fail span "aggregate projection requires a composite value")
    let selectedType ← liftD (projectedType program.composites span parentType projection)
    let parentLayout := (← liftD (checkedComposite program span parentType)).checked.value
    let childType ← liftD (checkedComposite program span selectedType)
    let (offset, count) ← liftD
      ((projectionSlice parentLayout projection).mapError fun message => {span, message})
    let values := (components parent).drop offset |>.take count
    unless values.length == childType.checked.expandedLeaves do
      liftD (fail span "aggregate projection leaf count mismatch")
    let projectionConstraints ← if let .enumField variant _ := projection then
      match parentLayout with
      | .enumeration _ _ _ _ _ variants => do
        let some variantIndex := variants.findIdx? (·.1 == variant)
          | liftD (fail span "unknown aggregate enum variant")
        let some tag := (components parent).head?
          | liftD (fail span "aggregate enum projection has no tag")
        pure [Expr.eq (← liftD (nativeOfScalar span tag)) (.native variantIndex)]
      | _ => liftD (fail span "enum projection requires an enum layout")
    else pure []
    pure {
      selectedType,
      values,
      parentConstraints := parent.constraints,
      projectionConstraints
    }

  /-- Reuse the already-checked physical fields when a curve projection flows
  directly into composite construction. General projections still decode the
  logical curve and retain Wire's exact round-trip assertion. -/
  private partial def lowerCurveProjectionFields (program : Program) (scope : Nat)
      (env : LowerEnv) (span : SourceSpan) (expectedType : Ty) (term : Term) :
      LowerM (Option (List (Expr .native) × List (Expr .bool))) := do
    unless expectedType.isJubjub || expectedType.isForeign do return none
    if (← get).ledgerMode then return none
    let .project parentTerm projection := term | return none
    spendLower span
    let projected ← lowerProjectionData program scope env span parentTerm projection
    unless projected.selectedType == .scalar expectedType do
      liftD (fail span "aggregate source leaf type mismatch")
    unless projected.values.length == expectedType.nativeCallFieldCount do
      liftD (fail span "qualified curve ABI field count mismatch")
    let nativeFields ← projected.values.mapM fun field => liftD (nativeOfScalar span field)
    pure (some (nativeFields,
      projected.parentConstraints ++ projected.projectionConstraints))

  private partial def lowerTerm (program : Program) (scope : Nat) (env : LowerEnv)
      (span : SourceSpan) (term : Term) : LowerM Lowered := do
    let value ← lowerTermCore program scope env span term
    if (← get).ledgerMode then
      evaluateLedgerTerm span value
      pure {value with constraints := []}
    else
      match term with
      | .binary .sub .. | .cast .. | .castNominalUInt .. =>
        recordCheck span (.letE "$arithmetic" value.scalar.value (.bool true)) false
      | _ => pure ()
      pure value

  private partial def lowerTermCore (program : Program) (scope : Nat) (env : LowerEnv)
      (span : SourceSpan) (term : Term) : LowerM Lowered := do
    spendLower span
    match term with
    | .unit => pure unitValue
    | .native n => pure (scalarValue (.native n))
    | .bool b => pure (scalarValue (.bool b))
    | .uint m n => pure (scalarValue (.uint m n))
    | .opaqueBytesEmpty => pure (scalarValue .opaqueBytesEmpty)
    | .opaqueStringEmpty => pure (scalarValue .opaqueStringEmpty)
    | .ref name =>
      let some value := env.lookup name | liftD (fail span s!"unbound helper value '{name}'")
      pure value
    | .binary op left right =>
      let left ← lowerTerm program scope env span left
      let right ← lowerTerm program scope env span right
      let result ← match left.scalar, right.scalar with
      | ⟨.uint _, a⟩, ⟨.uint _, b⟩ =>
        match op with
        | .add => pure (scalarValue (.uadd a b))
        | .sub => pure (scalarValue (.usub a b))
        | .mul => pure (scalarValue (.umul a b))
      | _, _ =>
        let left ← liftD (nativeExpr span left)
        let right ← liftD (nativeExpr span right)
        let value := match op with | .add => Expr.add left right | .sub => .sub left right | .mul => .mul left right
        pure (scalarValue value)
      pure {result with constraints := left.constraints ++ right.constraints ++ result.constraints}
    | .boolAnd left right | .boolOr left right | .boolXor left right => do
      let leftValue ← lowerTerm program scope env span left
      let rightValue ← lowerTerm program scope env span right
      let constraints := leftValue.constraints ++ rightValue.constraints
      let leftExpr ← liftD (typedExpr span .bool leftValue)
      let rightExpr ← liftD (typedExpr span .bool rightValue)
      let result ← match term with
        | .boolAnd .. => pure (Expr.boolAnd leftExpr rightExpr)
        | .boolOr .. => pure (Expr.boolOr leftExpr rightExpr)
        | .boolXor .. => pure (Expr.boolXor leftExpr rightExpr)
        | _ => liftD (fail span "invalid eager Boolean term")
      pure {scalarValue result with constraints}
    | .ult left right =>
      let left ← lowerTerm program scope env span left
      let right ← lowerTerm program scope env span right
      match left.scalar, right.scalar with
      | ⟨.uint _, a⟩, ⟨.uint _, b⟩ =>
        pure {scalarValue (.ult a b) with constraints := left.constraints ++ right.constraints}
      | _, _ => liftD (fail span "order comparison requires UInt operands")
    | .eq left right =>
      let left ← lowerTerm program scope env span left
      let right ← lowerTerm program scope env span right
      let constraints := left.constraints ++ right.constraints
      match left.ty, right.ty with
      | .composite leftType, .composite rightType => do
        let compiled ← liftD (checkedAggregateEquality program span leftType rightType)
        let leftValues := components left
        let rightValues := components right
        let leaves := compiled.checked.expandedLeaves
        unless leftValues.length == leaves && rightValues.length == leaves do
          liftD (fail span "aggregate equality leaf count mismatch")
        let equalities ← leftValues.zip rightValues |>.mapM fun (left, right) => do
          let left ← liftD (nativeOfScalar span left)
          let right ← liftD (nativeOfScalar span right)
          scalarEquality left right
        let value := match equalities with
          | [] => .bool true
          | first :: rest => rest.foldl Expr.boolAnd first
        pure {scalarValue value with constraints}
      | .scalar _, .scalar _ => do
        let ty ← liftD (common span left.scalar.ty right.scalar.ty)
        let left ← liftD (typedExpr span ty left)
        let right ← liftD (typedExpr span ty right)
        let value ← scalarEquality left right
        pure {scalarValue value with constraints}
      | _, _ => liftD (fail span "helper equality requires scalar operands or matching aggregates")
    | .cast target value =>
      let value ← lowerTerm program scope env span value
      pure {scalarValue (.cast target value.scalar.value) with constraints := value.constraints}
    | .castNominalUInt target value =>
      let value ← lowerTerm program scope env span value
      pure {scalarValue (.cast (.uint target.maximum) value.scalar.value) with constraints := value.constraints}
    | .castNominalField _ value => do
      let value ← lowerTerm program scope env span value
      unless value.scalar.ty == .native do liftD (fail span "nominal Field cast requires Native")
      pure {scalarValue (.cast .native value.scalar.value) with constraints := value.constraints}
    | .disclose release value =>
      let value ← lowerTerm program scope env span value
      match value.ty with
      | .unit => pure value
      | .scalar _ => pure {value with scalar := ⟨value.scalar.ty, .disclose release value.scalar.value⟩}
      | .composite _ => pure {value with components := value.components.map fun item =>
          ⟨item.ty, .disclose release item.value⟩}
    | .select condition yes no =>
      let condition ← lowerTerm program scope env span condition
      let yes ← lowerTerm program scope env span yes
      let no ← lowerTerm program scope env span no
      let constraints := condition.constraints ++ yes.constraints ++ no.constraints
      let ty ← liftD (common span yes.scalar.ty no.scalar.ty)
      let result := scalarValue (.select (← liftD (boolExpr span condition))
        (← liftD (typedExpr span ty yes)) (← liftD (typedExpr span ty no)))
      pure {result with constraints}
    | .ite condition yes no => do
      let condition ← lowerTerm program scope env span condition
      let conditionExpr ← liftD (boolExpr span condition)
      let entryState ← get
      let safeCondition := GuardedExpression.totalize entryState.guard conditionExpr
      modify fun state => {state with
        guard := guardedBranch entryState.guard safeCondition true, guardActive := true}
      let yes ← lowerTerm program scope env span yes
      modify fun state => {state with
        guard := guardedBranch entryState.guard safeCondition false, guardActive := true,
        localBindings := entryState.localBindings}
      let no ← lowerTerm program scope env span no
      let noState ← get
      set {noState with
        guard := entryState.guard, guardActive := entryState.guardActive,
        localBindings := entryState.localBindings}
      let some ty := commonType yes.ty no.ty
        | liftD (fail span "conditional branches require a common type")
      let yes ← liftD (coerce span yes ty)
      let no ← liftD (coerce span no ty)
      let name ← freshTyped .bool
      let conditionRef : Expr .bool := .ref name
      let selected ← liftD (selectLowered span conditionRef yes no)
      let selected := bindCondition name conditionExpr selected
      pure {selected with constraints := condition.constraints ++ selected.constraints}
    | .andThen left right | .orElse left right => do
      let left ← lowerTerm program scope env span left
      let leftExpr ← liftD (boolExpr span left)
      let entryState ← get
      let safeLeft := GuardedExpression.totalize entryState.guard leftExpr
      modify fun state => {state with
        guard := guardedBranch entryState.guard safeLeft
          (match term with | .andThen .. => true | _ => false), guardActive := true}
      let right ← lowerTerm program scope env span right
      let rightExpr ← liftD (boolExpr span right)
      let rightState ← get
      set {rightState with
        guard := entryState.guard, guardActive := entryState.guardActive,
        localBindings := entryState.localBindings}
      let name ← freshTyped .bool
      let leftRef : Expr .bool := .ref name
      let active := match term with
        | .andThen .. => leftRef
        | .orElse .. => .eq leftRef (.bool false)
        | _ => .bool false
      let result := match term with
        | .andThen .. => Expr.select leftRef (GuardedExpression.totalize leftRef rightExpr) (.bool false)
        | .orElse .. => Expr.select leftRef (.bool true)
            (GuardedExpression.totalize active rightExpr)
        | _ => Expr.bool false
      let result : Lowered := {
        scalarValue result with
        constraints := left.constraints ++ right.constraints.map (guardConstraint leftRef
          (match term with | .andThen .. => true | _ => false))}
      let result := bindCondition name leftExpr result
      pure result
    | .witness _ ty => do
      let state ← get
      if state.allowGuardedWitnesses && state.guardActive then
        liftD (fail span "guarded native witnesses require a typed provider binding")
      let inputName ← freshTyped ty
      modify fun state => {state with
        witnessInputs := state.witnessInputs ++ [{name := inputName, ty, visibility := .private, span}]
        privateOrigins := state.privateOrigins ++ [(inputName, .provider)]}
      pure (scalarValue (ty := ty) (Expr.ref inputName))
    | .witnessCall site name arguments => do
      let signature ← liftD (witnessSignature program name span)
      let entryState ← get
      let callGuard := closeGuard entryState.types entryState.guard entryState.localBindings
      let arguments ← arguments.mapM (lowerTerm program scope env span)
      let mut bindings := []
      let mut constraints := arguments.flatMap (·.constraints)
      for (argument, parameter) in arguments.zip signature.parameters do
        let argument ← liftD (coerce span argument parameter.type)
        if parameter.type != .unit then
          let argumentComponents := components argument
          if argumentComponents.isEmpty then
            let binding ← freshTyped argument.scalar.ty
            recordLocal binding argument.scalar
            bindings := bindings ++ [(binding, argument.scalar)]
          else
            for component in argumentComponents do
              let binding ← freshTyped component.ty
              recordLocal binding component
              bindings := bindings ++ [(binding, component)]
      let leafTypes ← match signature.result with
        | .unit => pure []
        | .scalar type => pure [type]
        | .composite type => do
          let compiled ← liftD (checkedComposite program span type)
          pure (List.replicate compiled.checked.expandedLeaves Ty.native)
      let mut inputs := []
      let mut leaves := []
      for type in leafTypes do
        let inputName ← freshTyped type
        inputs := inputs ++ [inputName]
        leaves := leaves ++ [⟨type, Expr.ref inputName⟩]
        modify fun state => {state with
          witnessInputs := state.witnessInputs ++ [{name := inputName, ty := type, visibility := .private, span}]
          privateOrigins := state.privateOrigins ++ [(inputName,
            if signature.operation == "private_state.read.v1" then .privateState else .provider)]}
      if let .composite type := signature.result then
        let compiled ← liftD (checkedComposite program span type)
        let state ← get
        let nativeLeaves ← liftD (leaves.mapM (nativeOfScalar span))
        let checked ← liftD ((Types.checkNativeExpression compiled state.types
          nativeLeaves).mapError fun message => {span, message})
        -- Canonical input bounds apply even when the witness call is inactive.
        modify fun state => {state with witnessConstraints := state.witnessConstraints ++ checked.constraints}
      let state ← get
      if state.guardActive then
        for (inputName, type) in inputs.zip leafTypes do
          if let .bytes length := type then
            unless length ≤ maxByteLiteralLength do
              liftD (fail span "byte default exceeds the materialization budget")
          let zero := GuardedExpression.zeroValue type
          let equal ← scalarEquality (.ref inputName) zero
          modify fun state => {state with witnessConstraints := state.witnessConstraints ++
            [Expr.select callGuard (.bool true) equal]}
      let value ← match signature.result with
        | .unit => pure unitValue
        | .scalar _ => pure {ty := signature.result, scalar := leaves.headD ⟨.bool, .bool true⟩}
        | .composite type => pure (aggregateValue type leaves)
      modify fun state => {state with witnessCalls := state.witnessCalls ++ [{
        ordinal := state.witnessCalls.length, site, name, path := state.callPath,
        result := signature.result, inputs, effectCount := state.ledgerEffects.length,
        guard := callGuard, guarded := state.guardActive}]}
      let types := (← get).types
      pure (bindings.foldr (fun (binding, component) body =>
        sequence types binding {ty := .scalar component.ty, scalar := component} body)
          {value with constraints})
    | .poseidon2 domain left right =>
      let left ← lowerTerm program scope env span left
      let right ← lowerTerm program scope env span right
      let result := scalarValue (.poseidon2 domain
        (← liftD (nativeExpr span left)) (← liftD (nativeExpr span right)))
      pure {result with constraints := left.constraints ++ right.constraints}
    | .curve operation arguments => do
      liftD (validateCurveArity span operation arguments)
      if arguments.length > curveArgumentLimit ({} : Limits) operation then
        liftD (resource span "curve arguments")
      let (expectedTypes, _) := operation.signature
      unless arguments.length == expectedTypes.length do
        liftD (fail span s!"{operation.operationName} argument count mismatch")
      let values ← arguments.mapM (lowerTerm program scope env span)
      for (value, expectedType) in values.zip expectedTypes do
        unless value.ty == .scalar expectedType do
          liftD (fail span s!"{operation.operationName} argument type mismatch")
      let result ← match operation, values with
        | .scalarFromNative, [value] => do
          let value ← liftD (typedExpr span .native value)
          pure (scalarValue (.jubjubScalarFromNative value))
        | .scalarToNative, [value] => do
          let value ← liftD (typedExpr span .jubjubScalar value)
          pure (scalarValue (.jubjubScalarToNative value))
        | .mulGenerator, [value] => do
          let value ← liftD (typedExpr span .jubjubScalar value)
          pure (scalarValue (.jubjubMulGenerator value))
        | .mul, [point, scalar] => do
          let point ← liftD (typedExpr span .jubjubPoint point)
          let scalar ← liftD (typedExpr span .jubjubScalar scalar)
          pure (scalarValue (.jubjubMul point scalar))
        | .add, [left, right] => do
          let left ← liftD (typedExpr span .jubjubPoint left)
          let right ← liftD (typedExpr span .jubjubPoint right)
          pure (scalarValue (.jubjubAdd left right))
        | .neg, [point] => do
          let point ← liftD (typedExpr span .jubjubPoint point)
          pure (scalarValue (.jubjubNeg point))
        | .x, [point] => do
          let point ← liftD (typedExpr span .jubjubPoint point)
          pure (scalarValue (.jubjubCoordinate point 0))
        | .y, [point] => do
          let point ← liftD (typedExpr span .jubjubPoint point)
          pure (scalarValue (.jubjubCoordinate point 1))
        | .fromCoordinates, [x, y] => do
          let x ← liftD (typedExpr span .native x)
          let y ← liftD (typedExpr span .native y)
          pure (scalarValue (.jubjubFromCoordinates x y))
        | .hashToCurve _, values => do
          let values ← values.mapM fun value => liftD (typedExpr span .native value)
          pure (scalarValue (.hashToCurve values))
        | .foreignUnary foreignOp, [value] => do
          let value ← liftD (typedExpr span (.foreign foreignOp.inputKind) value)
          pure (scalarValue (Expr.foreignUnary foreignOp value))
        | .foreignBinary foreignOp, [left, right] => do
          let left ← liftD (typedExpr span (.foreign foreignOp.leftKind) left)
          let right ← liftD (typedExpr span (.foreign foreignOp.rightKind) right)
          pure (scalarValue (Expr.foreignBinary foreignOp left right))
        | .foreignEncodedField kind index, [value] => do
          let value ← liftD (typedExpr span (.foreign kind) value)
          pure (scalarValue (Expr.foreignEncodedField value index))
        | _, _ => liftD (fail span "invalid checked curve operation shape")
      pure {result with constraints := values.flatMap (·.constraints) ++ result.constraints}
    | .bytes32Literal bytes => pure (scalarValue (Expr.bytes32Literal bytes))
    | .foreignConstant kind encoding => do
      let decoded ← liftD (Foreign.decodeValue kind encoding |>.mapError fun message => {span, message})
      pure (scalarValue (foreignConstantExpr kind decoded))
    | .bytesAt value index => do
      let value ← lowerTerm program scope env span value
      let .scalar (.bytes length) := value.ty
        | liftD (fail span "byteAt requires a fixed byte-string value")
      unless index < length do
        liftD (fail span "byteAt index is outside the byte string")
      let bytes ← liftD (typedExpr span (.bytes length) value)
      pure {scalarValue (Expr.bytesAt bytes index) with constraints := value.constraints}
    | .bytes operation arguments => do
      let (expectedTypes, _) ← liftD ((operation.signature arguments.length).mapError fun message =>
        {span, message})
      let values ← arguments.mapM (lowerTerm program scope env span)
      for (value, expectedType) in values.zip expectedTypes do
        unless value.ty == .scalar expectedType || operation.acceptsAggregateBytes expectedType value.ty do
          liftD (fail span s!"{operation.operationName} argument type mismatch")
      let result ← match operation, values with
        | .bytesLiteral length bytes, [] => do
          pure (scalarValue (Expr.bytesLiteral length bytes))
        | .persistentHash32, [value] => do
          let value ← liftD (typedExpr span (.bytes 32) value)
          pure (scalarValue (Expr.persistentHash32 value))
        | .persistentHashVector32, values => do
          let values ← values.mapM fun value => liftD (typedExpr span (.bytes 32) value)
          pure (scalarValue (Expr.persistentHashVector32 values))
        | .persistentHashNative, [value] => do
          let value ← liftD (typedExpr span .native value)
          pure (scalarValue (Expr.persistentHashNative value))
        | .persistentHashNativeVector, values => do
          let values ← values.mapM fun value => liftD (typedExpr span .native value)
          pure (scalarValue (Expr.persistentHashNativeVector values))
        | .jubjubSchnorrChallenge, announcement :: key :: message => do
          let announcement ← liftD (typedExpr span .jubjubPoint announcement)
          let key ← liftD (typedExpr span .jubjubPoint key)
          let message ← message.mapM fun value => liftD (typedExpr span .native value)
          pure (scalarValue (Expr.jubjubSchnorrChallenge announcement key message))
        | .transientHashNativeVector, values => do
          let values ← values.mapM fun value => liftD (typedExpr span .native value)
          pure (scalarValue (Expr.transientHash values))
        | .persistentHashPoint, [value] => do
          let point ← liftD (typedExpr span .jubjubPoint value)
          pure (scalarValue (Expr.persistentHashNativeVector [
            Expr.jubjubCoordinate point 0, Expr.jubjubCoordinate point 1]))
        | .sha256 length, [value] => do
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (Expr.sha256 value))
        | .sha512 length, [value] => do
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (Expr.sha512 value))
        | .keccak256 length, [value] => do
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (Expr.keccak256 value))
        | .keccak256Secp256k1Point, [value] => do
          let value ← liftD (typedExpr span (.foreign (.point .secp256k1)) value)
          pure (scalarValue (Expr.keccak256Secp256k1Point value))
        | .fabDigest algorithm type parameters, values => do
          let operands ← (parameters.zip values).mapM fun (ty, value) => do
            pure (Sigma.mk ty (← liftD (typedExprWithByteProjection span ty value)))
          let checkedLayout := validateFabHashLayout program.composites type operands
          discard (liftD (liftError span checkedLayout))
          match algorithm with
          | .persistentHash => pure (scalarValue (Expr.persistentHashFab program.composites type operands))
          | .sha512 => pure (scalarValue (Expr.sha512Fab program.composites type operands))
          | .keccak256 => pure (scalarValue (Expr.keccak256Fab program.composites type operands))
        | .fabHashToCurve type parameters, values => do
          let operands ← (parameters.zip values).mapM fun (ty, value) => do
            pure (Sigma.mk ty (← liftD (typedExprWithByteProjection span ty value)))
          let checkedLayout := validateFabHashLayout program.composites type operands
          discard (liftD (liftError span checkedLayout))
          pure (scalarValue (Expr.hashToCurveFab program.composites type operands))
        | .reverseBytes32, [value] => do
          let value ← liftD (typedExpr span (.bytes 32) value)
          pure (scalarValue (Expr.reverseBytes32 value))
        | .reverseBytes length, [value] => do
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (Expr.reverseBytes value))
        | .sliceBytes length start stop, [value] => do
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (Expr.sliceBytes value start stop))
        | .concatBytes leftLength rightLength, [left, right] => do
          let left ← liftD (typedExpr span (.bytes leftLength) left)
          let right ← liftD (typedExpr span (.bytes rightLength) right)
          pure (scalarValue (Expr.concatBytes left right))
        | .toBytes32 source, [value] => do
          let value ← liftD (typedExpr span source value)
          pure (scalarValue (Expr.toBytes32 value))
        | .foreignToBytes kind, [value] => do
          let value ← liftD (typedExpr span (.foreign kind) value)
          pure (scalarValue (Expr.foreignToBytes value))
        | .encode type length, [value] => do
          let some codec := Wire.scalarCodec type | liftD (fail span "unsupported encoding type")
          let value ← liftD (typedExpr span type value)
          if fits : codec.width ≤ length then
            pure (scalarValue (codec.encodeFrame value length fits))
          else liftD (fail span "encoding result is too short")
        | .decode type length, [value] => do
          let some codec := Wire.scalarCodec type | liftD (fail span "unsupported decoding type")
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (codec.decode value))
        | .serialize type length, [value] => do
          let some codec := Wire.scalarCodec type | liftD (fail span "unsupported serialization type")
          let value ← liftD (typedExpr span type value)
          if fits : Wire.versionWidth + codec.width ≤ length then
            pure (scalarValue (codec.serialize value length fits))
          else liftD (fail span "serialization result is too short")
        | .deserialize type length, [value] => do
          let some codec := Wire.scalarCodec type | liftD (fail span "unsupported deserialization type")
          let value ← liftD (typedExpr span (.bytes length) value)
          pure (scalarValue (codec.deserialize value))
        | .fromBytes target length, [value] => do
          let decode ← liftD ((Wire.canonicalDecoder target length).mapError ({span, message := ·}))
          pure (scalarValue (decode (← liftD (typedExpr span (.bytes length) value))))
        | .reduceBytes target length, [value] => do
          let decode ← liftD ((Wire.reducingDecoder target length).mapError ({span, message := ·}))
          pure (scalarValue (decode (← liftD (typedExpr span (.bytes length) value))))
        | .degradeToNative, [value] => do
          let value ← liftD (typedExpr span (.bytes 32) value)
          pure (scalarValue (Expr.bytesField value 1))
        | _, _ => liftD (fail span "invalid checked byte operation shape")
      pure {result with constraints := values.flatMap (·.constraints) ++ result.constraints}
    | .call name arguments =>
      let values ← arguments.mapM (lowerTerm program scope env span)
      let declaration ← liftD (resolveUnchecked program scope name (values.map (·.ty)) span)
      lowerCall program declaration values span
    | .composite type leaves => do
      let compiled ← liftD (checkedComposite program span type)
      let expected := sourceLeafTypes compiled.checked.value
      unless leaves.length == expected.length do liftD (fail span "aggregate source leaf count mismatch")
      let mut components := []
      let mut sourceConstraints := []
      for (expectedType, leaf) in expected.zip leaves do
        if let some (projectedFields, constraints) ←
            lowerCurveProjectionFields program scope env span expectedType leaf then
          components := components ++ projectedFields.map (fun field => ⟨.native, field⟩)
          sourceConstraints := sourceConstraints ++ constraints
        else
          let value ← lowerTerm program scope env span leaf
          if expectedType == .opaqueBytes || expectedType == .opaqueString then
            unless value.scalar.ty == expectedType do
              liftD (fail span "aggregate opaque leaf type mismatch")
            components := components ++ [value.scalar]
          else
            let fields ← liftD (lowerSourceLeaves span [expectedType] [value.scalar])
            components := components ++ fields.map (fun field => ⟨.native, field⟩)
          sourceConstraints := sourceConstraints ++ value.constraints
      let state ← get
      let nativeLeaves ← liftD (components.mapM (nativeAggregateField span))
      let checked ← liftD ((Types.checkNativeExpression compiled state.types nativeLeaves).mapError
        fun message => {span, message})
      pure (aggregateValue type components (sourceConstraints ++ checked.constraints))
    | .project value projection => do
      let projected ← lowerProjectionData program scope env span value projection
      let constraints := projected.parentConstraints ++ projected.projectionConstraints
      match resultTypeOfComposite projected.selectedType with
      | .unit => pure {unitValue with constraints}
      | .scalar ty =>
        let scalar ← liftD (restoreLayoutScalar span ty projected.values)
        pure {scalarValue scalar with constraints}
      | .composite type => pure (aggregateValue type projected.values constraints)
    | .index value index => do
      let parent ← lowerTerm program scope env span value
      let indexValue ← lowerTerm program scope env span index
      let .composite (.vector length element) := parent.ty
        | liftD (fail span "dynamic aggregate index requires a vector value")
      unless length > 0 do liftD (fail span "cannot dynamically index an empty aggregate vector")
      let _ ← liftD (checkedComposite program span (.vector length element))
      let childType ← liftD (checkedComposite program span element)
      let indexExpr ← liftD (nativeExpr span indexValue)
      let bounded := Expr.cast (.uint (length - 1)) indexExpr
      let boundCheck := Expr.eq bounded bounded
      let width := childType.checked.expandedLeaves
      let parentLeaves := (← liftD ((components parent).mapM (nativeOfScalar span))).toArray
      let last := length - 1
      -- The range constraint makes the last element the only valid fallback.
      let selected := (List.range width).map fun leafOffset =>
        ((List.range last).foldr (fun position rest =>
          .select (.eq indexExpr (.native position))
            ((parentLeaves[position * width + leafOffset]?).getD (.native 0)) rest)
          ((parentLeaves[last * width + leafOffset]?).getD (.native 0)))
      let constraints := parent.constraints ++ indexValue.constraints ++ [boundCheck]
      match resultTypeOfComposite element with
      | .unit => pure {unitValue with constraints}
      | .scalar ty =>
        let selected := selected.map fun field => ⟨.native, field⟩
        pure {scalarValue (← liftD (restoreLayoutScalar span ty selected)) with constraints}
      | .composite type => pure (aggregateValue type (selected.map fun leaf => ⟨.native, leaf⟩) constraints)
    | .effect kind label _ => liftD (fail span s!"native helper capability unavailable: {repr kind} ({label})")
    | .at span value => lowerTerm program scope env span value

  partial def lowerCall (program : Program) (declaration : Declaration)
      (values : List Lowered) (span : SourceSpan)
      (returns : List (String × String × Ty) := []) : LowerM Lowered := do
    spendLower span
    let initial ← get
    let callerPath := initial.callPath
    modify fun state => {state with callPath := callerPath ++ [declaration.id]}
    let mut env := []
    let mut bindings := []
    for (parameter, actual) in declaration.parameters.zip values do
      spendLower span
      let parameterType := declaration.parameterType parameter
      let actual ← liftD (coerce span actual parameterType)
      let mut references : List Scalar := []
      let actualComponents := components actual
      if actualComponents.isEmpty then
        let name ← freshTyped actual.scalar.ty
        recordLocal name actual.scalar
        bindings := bindings ++ [(name, actual.scalar)]
      else
        for component in actualComponents do
          let name ← freshTyped component.ty
          recordLocal name component
          bindings := bindings ++ [(name, component)]
          references := references ++ [⟨component.ty, .ref name⟩]
      let reference := match parameterType with
        | .composite type => aggregateValue type references
        | .scalar _ => {actual with scalar := references.headD actual.scalar}
        | .unit => unitValue
      env := (parameter.name, reference) :: env
    let argumentConstraints := values.flatMap (·.constraints)
    if (← get).ledgerMode then appendLedgerConstraints span argumentConstraints
    let body ← if returns.isEmpty then lowerBody program declaration env declaration.body
      else lowerBodyWith program declaration env declaration.body.dropLast (scalarReturns span declaration.result returns)
    modify fun state => {state with
      callPath := callerPath
      guard := initial.guard
      guardActive := initial.guardActive
      localBindings := initial.localBindings}
    let body := {body with constraints :=
      (if initial.ledgerMode then [] else argumentConstraints ++ body.constraints)}
    let types := (← get).types
    pure (bindings.foldr (fun (name, value) body =>
      sequence types name {ty := .scalar value.ty, scalar := value} body) body)

  private partial def lowerBody (program : Program) (declaration : Declaration)
      (env : LowerEnv) (body : List Statement) : LowerM Lowered :=
    lowerBodyWith program declaration env body (fun _ => pure unitValue)

  private partial def lowerBodyWith (program : Program) (declaration : Declaration)
      (env : LowerEnv) (body : List Statement)
      (continuation : LowerEnv → LowerM Lowered) : LowerM Lowered := do
    spendLower declaration.span
    let (flatCalls, suffix) := flatWitnessCallPrefix program body
    if !flatCalls.isEmpty then do
      let entryState ← get
      let mut reversedConstraints : List (Expr .bool) := []
      for ((site, name, value), iteration) in flatCalls.zipIdx do
        -- The entry step above covers the first evaluate; charge later statements too.
        if iteration > 0 then spendLower declaration.span
        let result ← lowerTerm program declaration.id.scope env declaration.span
          (.witnessCall site name [.native value])
        if (← get).ledgerMode then
          appendLedgerConstraints declaration.span result.constraints
        else
          reversedConstraints := result.constraints.reverse ++ reversedConstraints
        let _ ← freshTyped .bool
        -- The literal argument cannot add bindings used by later guards.
        modify fun state => {state with localBindings := entryState.localBindings}
      let lowered ← lowerBodyWith program declaration env suffix continuation
      let finalState ← get
      modify fun _ => {finalState with
        guard := entryState.guard, guardActive := entryState.guardActive,
        localBindings := entryState.localBindings}
      if entryState.ledgerMode then
        pure {lowered with constraints := []}
      else
        pure {lowered with constraints := reversedConstraints.reverse ++ lowered.constraints}
    else if let (condition :: rest, suffix) := flatWitnessAssertionPrefix program body then do
      let entryBindings := (← get).localBindings
      let mut reversedConstraints : List (Expr .bool) := []
      for (term, iteration) in (condition :: rest).zipIdx do
        if iteration > 0 then spendLower declaration.span
        let condition ← lowerTerm program declaration.id.scope env declaration.span term
        let conditionExpr ← liftD (boolExpr declaration.span condition)
        -- The condition retains its own argument cast. Later guards and effects
        -- must not close over the generated argument binding from this iteration.
        modify fun state => {state with localBindings := entryBindings}
        if (← get).ledgerMode then
          appendLedgerConstraints declaration.span condition.constraints
          appendLedgerEffect declaration.span (.require conditionExpr)
        else
          reversedConstraints := conditionExpr :: (condition.constraints.reverse ++ reversedConstraints)
      let lowered ← lowerBodyWith program declaration env suffix continuation
      -- Keep assertions flat so a long range does not nest the exported result.
      pure {lowered with constraints := reversedConstraints.reverse ++ lowered.constraints}
    else if let (first :: rest, suffix) := body.span expandedRangeIterationBlock then do
      let entryState ← get
      let mut reversedConstraints : List (Expr .bool) := []
      for (statement, iteration) in (first :: rest).zipIdx do
        if iteration > 0 then spendLower declaration.span
        let .branch _ block _ := statement
          | liftD (fail declaration.span "invalid expanded range block")
        let result ← lowerBody program declaration env block
        modify fun state => {state with
          guard := entryState.guard, guardActive := entryState.guardActive,
          localBindings := entryState.localBindings}
        -- Close strict evaluations and assertions here, without wrapping later
        -- iterations or the return expression in this block's local bindings.
        if entryState.ledgerMode then
          evaluateLedgerTerm declaration.span result
        else
          reversedConstraints := result.constraints.reverse ++ reversedConstraints
          unless expressionIsTotal (← get).types result.scalar.value do
            let name ← fresh
            reversedConstraints := .letE name result.scalar.value (.bool true) :: reversedConstraints
      let lowered ← lowerBodyWith program declaration env suffix continuation
      pure {lowered with constraints := reversedConstraints.reverse ++ lowered.constraints}
    else match body with
    | [] => continuation env
    | .return value :: _ =>
      let value ← match value with
        | none => pure unitValue
        | some value => lowerTerm program declaration.id.scope env declaration.span value
      let value ← liftD (coerce declaration.span value declaration.result)
      if (← get).ledgerMode then appendLedgerConstraints declaration.span value.constraints
      pure {value with constraints := if (← get).ledgerMode then [] else value.constraints}
    | statement :: rest =>
      match statement with
      | .bind name ty value =>
        let value ← lowerTerm program declaration.id.scope env declaration.span value
        let value ← liftD (coerce declaration.span value ty)
        if value.constraints.isEmpty && expressionIsTotal (← get).types value.scalar.value then
          match value.scalar with
          | ⟨_, .bytesLiteral ..⟩ | ⟨_, .bytes32Literal ..⟩ =>
            if let .scalar (.bytes _) := ty then
              return ← lowerBodyWith program declaration ((name, value) :: env) rest continuation
          | _ => pure ()
        if (← get).ledgerMode then appendLedgerConstraints declaration.span value.constraints
        let mut references : List Scalar := []
        let mut bindings := []
        for component in components value do
          let localName ← freshTyped component.ty
          recordLocal localName component
          bindings := bindings ++ [(localName, component)]
          references := references ++ [⟨component.ty, .ref localName⟩]
        if bindings.isEmpty then
          let localName ← freshTyped value.scalar.ty
          recordLocal localName value.scalar
          bindings := [(localName, value.scalar)]
        let reference : Lowered := match ty with
          | .unit => unitValue
          | .scalar _ => {value with scalar := references.headD value.scalar}
          | .composite type => aggregateValue type references
        let body ← lowerBodyWith program declaration ((name, reference) :: env) rest continuation
        let body := {body with constraints := if (← get).ledgerMode then [] else value.constraints ++ body.constraints}
        let types := (← get).types
        let state ← get
        let outputBinding := state.callPath == [declaration.id] && state.scalarOutputs.contains name
        pure (bindings.foldr (fun (localName, component) body =>
          sequence types localName {ty := .scalar component.ty, scalar := component} body outputBinding) body)
      | .evaluate value =>
        let value ← lowerTerm program declaration.id.scope env declaration.span value
        if (← get).ledgerMode then appendLedgerConstraints declaration.span value.constraints
        let mut bindings := []
        for component in components value do
          let name ← freshTyped component.ty
          bindings := bindings ++ [(name, component)]
        if bindings.isEmpty then
          let name ← freshTyped value.scalar.ty
          bindings := [(name, value.scalar)]
        let body ← lowerBodyWith program declaration env rest continuation
        let body := {body with constraints := if (← get).ledgerMode then [] else value.constraints ++ body.constraints}
        let types := (← get).types
        pure (bindings.foldr (fun (name, component) body =>
          sequence types name {ty := .scalar component.ty, scalar := component} body) body)
      | .assert condition _ =>
        let site := match condition with
          | .at span _ => span
          | _ => declaration.span
        let condition ← lowerTerm program declaration.id.scope env declaration.span condition
        if (← get).ledgerMode then appendLedgerConstraints declaration.span condition.constraints
        let conditionExpr ← liftD (boolExpr declaration.span condition)
        recordCheck site conditionExpr
        if (← get).ledgerMode then do
          let body ← lowerBodyWith program declaration env rest continuation
          pure {body with constraints := []}
        else do
          let body ← lowerBodyWith program declaration env rest continuation
          if let .composite _ := body.ty then
            let state ← get
            let direct := state.callPath == [declaration.id] && !state.scalarOutputs.isEmpty
            let check := if direct then conditionExpr else Expr.eq conditionExpr (.bool true)
            pure {body with constraints := condition.constraints ++ [check] ++ body.constraints}
          else
            pure {body with
              scalar := ⟨body.scalar.ty, .assertE conditionExpr body.scalar.value⟩
              constraints := condition.constraints ++ body.constraints}
      | .branch (.bool conditionValue) yes no => do
        let entryState ← get
        let resume : LowerEnv → LowerM Lowered := fun _ => do
          let branchState ← get
          modify fun state => {state with
            guard := entryState.guard, guardActive := entryState.guardActive,
            localBindings := entryState.localBindings}
          let body ← lowerBodyWith program declaration env rest continuation
          let finalState ← get
          modify fun _state => {finalState with localBindings := branchState.localBindings}
          pure body
        let selected ← lowerBodyWith program declaration env
          (if conditionValue then yes else no) resume
        let finalState ← get
        modify fun _state => {finalState with
          guard := entryState.guard, guardActive := entryState.guardActive,
          localBindings := entryState.localBindings}
        pure selected
      | .branch condition yes no => do
        let condition ← lowerTerm program declaration.id.scope env declaration.span condition
        if (← get).ledgerMode then appendLedgerConstraints declaration.span condition.constraints
        let conditionExpr ← liftD (boolExpr declaration.span condition)
        let entryState ← get
        let name ← freshTyped .bool
        let conditionRef : Expr .bool := .ref name
        recordLocal name ⟨.bool, conditionExpr⟩
        let branchState ← get
        let resume : LowerEnv → LowerM Lowered := fun _ =>
          lowerBodyWith program declaration env rest continuation
        modify fun state => {state with
          guard := guardedBranch branchState.guard conditionRef true, guardActive := true}
        let yes ← lowerBodyWith program declaration env yes resume
        modify fun state => {state with
          guard := guardedBranch branchState.guard conditionRef false, guardActive := true,
          localBindings := branchState.localBindings}
        let no ← lowerBodyWith program declaration env no resume
        modify fun state => {state with
          guard := entryState.guard, guardActive := entryState.guardActive,
          localBindings := entryState.localBindings}
        let selected ← liftD (selectLowered declaration.span conditionRef yes no)
        let selected := bindCondition name conditionExpr selected
        pure {selected with constraints :=
          if (← get).ledgerMode then [] else condition.constraints ++ selected.constraints}
      | .readCell stateName destination ty => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: ledger read")
        let readName ← freshTyped ty
        appendLedgerEffect declaration.span (.readCell stateName readName ty)
        let reference : Lowered := scalarValue (ty := ty) (Expr.ref readName)
        lowerBodyWith program declaration ((destination, reference) :: env) rest continuation
      | .writeCell stateName ty value => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: ledger write")
        let value ← lowerTerm program declaration.id.scope env declaration.span value
        appendLedgerConstraints declaration.span value.constraints
        let value ← liftD (typedExpr declaration.span ty value)
        appendLedgerEffect declaration.span (.writeCell stateName ty value)
        lowerBodyWith program declaration env rest continuation
      | .readMap stateName destination keyTy valueTy key
      | .readMember stateName destination keyTy valueTy key => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: ledger read")
        let key ← lowerTerm program declaration.id.scope env declaration.span key
        let key ← liftD (typedExpr declaration.span keyTy key)
        let resultTy := match statement with
          | .readMember .. => Ty.bool
          | _ => valueTy
        let readName ← freshTyped resultTy
        let effect := match statement with
          | .readMember .. => Effect.readMember stateName readName keyTy valueTy key
          | _ => Effect.readMap stateName readName keyTy valueTy key
        appendLedgerEffect declaration.span effect
        let reference := scalarValue (ty := resultTy) (Expr.ref readName)
        lowerBodyWith program declaration ((destination, reference) :: env) rest continuation
      | .writeMap stateName keyTy valueTy key value => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: ledger write")
        let key ← lowerTerm program declaration.id.scope env declaration.span key
        let key ← liftD (typedExpr declaration.span keyTy key)
        let value ← lowerTerm program declaration.id.scope env declaration.span value
        let value ← liftD (typedExpr declaration.span valueTy value)
        appendLedgerEffect declaration.span (.writeMap stateName keyTy valueTy key value)
        lowerBodyWith program declaration env rest continuation
      | .emitEvent kind payload => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: ledger event")
        let payload ← lowerTerm program declaration.id.scope env declaration.span payload
        appendLedgerConstraints declaration.span payload.constraints
        let payload ← liftD (typedExpr declaration.span (.bytes kind.payloadSize) payload)
        appendLedgerEffect declaration.span (.emitEvent kind payload)
        lowerBodyWith program declaration env rest continuation
      | .claimContractCall address entryPointHash commitment => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: contract call claim")
        let address ← lowerTerm program declaration.id.scope env declaration.span address
        appendLedgerConstraints declaration.span address.constraints
        let address ← liftD (typedExprWithByteProjection declaration.span (.bytes 32) address)
        let entryPointHash ← lowerTerm program declaration.id.scope env declaration.span entryPointHash
        appendLedgerConstraints declaration.span entryPointHash.constraints
        let entryPointHash ← liftD
          (typedExprWithByteProjection declaration.span (.bytes 32) entryPointHash)
        let commitment ← lowerTerm program declaration.id.scope env declaration.span commitment
        appendLedgerConstraints declaration.span commitment.constraints
        let commitment ← liftD (typedExpr declaration.span .native commitment)
        appendLedgerEffect declaration.span
          (.claimContractCall address entryPointHash commitment)
        lowerBodyWith program declaration env rest continuation
      | .claimShielded kind digest => do
        unless (← get).ledgerMode do
          liftD (fail declaration.span "native helper capability unavailable: shielded claim")
        let digest ← lowerTerm program declaration.id.scope env declaration.span digest
        appendLedgerConstraints declaration.span digest.constraints
        let digest ← liftD (typedExprWithByteProjection declaration.span (.bytes 32) digest)
        appendLedgerEffect declaration.span (.claimShielded kind digest)
        lowerBodyWith program declaration env rest continuation
      | .forRange index start stop loopBody => do
        unless flatStaticAssertionSequence loopBody do
          liftD (fail declaration.span "unprepared finite range reached helper lowering")
        discard (liftD (validateRangeBounds declaration.span index start stop))
        let originalLocalBindings := (← get).localBindings
        let mut reversedIndexBindings : List (String × Lowered) := []
        let mut reversedConstraints : List (Expr .bool) := []
        for value in [start:stop] do
          -- Match the work charged by an expanded branch and its index binding.
          spendLower declaration.span
          spendLower declaration.span
          spendLower declaration.span
          let indexValue := scalarValue (Expr.native value)
          let localName ← freshTyped .native
          recordLocal localName indexValue.scalar
          reversedIndexBindings := (localName, indexValue) :: reversedIndexBindings
          let indexReference : Expr .native := .ref localName
          let indexValue : Lowered := scalarValue indexReference
          let loopEnv := (index, indexValue) :: env
          for loopStatement in loopBody do
            match loopStatement with
            | .assert condition _ => do
              spendLower declaration.span
              let site := match condition with
                | .at span _ => span
                | _ => declaration.span
              let condition ← lowerTerm program declaration.id.scope loopEnv declaration.span condition
              let conditionExpr ← liftD (boolExpr declaration.span condition)
              if (← get).ledgerMode then do
                appendLedgerConstraints declaration.span condition.constraints
              recordCheck site conditionExpr
              unless (← get).ledgerMode do
                for constraint in condition.constraints do
                  reversedConstraints := constraint :: reversedConstraints
                reversedConstraints := Expr.eq conditionExpr (.bool true) :: reversedConstraints
            | _ => liftD (fail declaration.span "unprepared finite range reached helper lowering")
          modify fun state => {state with localBindings := originalLocalBindings}
        let body ← lowerBodyWith program declaration env rest continuation
        if (← get).ledgerMode then
          pure {body with constraints := []}
        else do
          let body := {body with constraints := reversedConstraints.reverse ++ body.constraints}
          let types := (← get).types
          pure (reversedIndexBindings.foldl (fun body (localName, value) =>
            sequence types localName value body) body)
      | .stage .. => liftD (fail declaration.span "native helper capability unavailable: private state")
      | .return _ => liftD (fail declaration.span "invalid helper statement sequence")
end

end Internal

end Noctium.Helpers
