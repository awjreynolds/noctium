import Noctium.Backend.Native
import Noctium.Backend.NativeProducer.Facts

namespace Noctium.Backend.Native

open Lean

private def byteValueType (length : Nat) : NativeValueType :=
  if length == 32 then .bytes32 else .bytes length

private def foreignResult (kind : Foreign.Kind) (term : Term) (children : List Fact) : Except String Fact := do
  children.forM requireForeignValid
  let fact ← combine term 0 children
  pure {fact with valueType := .foreign kind, foreignValid := true}

private def nativeOperand (state : State) (text : String) : Except String Fact := do
  let fact ← operand state text
  requireNative fact
  pure fact

private def nativeArgument (state : State) (instruction : Json) (name : String) : Except String Fact := do
  nativeOperand state (← stringField instruction name)

/-- A successful native argument is also an ordinary argument with a checked
Native type. This exposes the exact fact selected by native-only opcodes. -/
theorem nativeArgument_parts {state : State} {instruction : Json}
    {name : String} {fact : Fact}
    (accepted : nativeArgument state instruction name = .ok fact) :
    argument state instruction name = .ok fact ∧
      (fact.valueType == .native) = true := by
  unfold nativeArgument nativeOperand at accepted
  rcases nBindOk.mp accepted with ⟨text, textParsed, accepted⟩
  rcases nBindOk.mp accepted with ⟨found, operandAccepted, accepted⟩
  rcases nBindOk.mp accepted with ⟨_, nativeAccepted, result⟩
  have sameFact : found = fact := by simpa using Except.ok.inj result
  subst fact
  constructor
  · unfold argument
    simp only [Bind.bind, Except.bind, textParsed]
    exact operandAccepted
  · have nativeCheck : (found.valueType == NativeValueType.native) = true := by
      cases h : found.valueType == NativeValueType.native with
      | false => simp [requireNative, ensure, h] at nativeAccepted
      | true => simp
    exact nativeCheck

/-- A native conditional selection keeps the native `combine` fact unchanged
when the producer applies its output type metadata. -/
theorem nativeSelectOutputFact_eq_combineFact (fact yes no : Fact)
    (yesNative : yes.valueType = .native)
    (factNative : fact.valueType = .native)
    (factNotForeign : fact.foreignValid = false) :
    ({fact with
      valueType := yes.valueType
      foreignValid := isForeignType yes.valueType && yes.foreignValid && no.foreignValid} : Fact) = fact := by
  rw [yesNative]
  cases fact with
  | mk term maximum valueType foreignValid foreignNonidentity nodes depth assertedLessThan =>
    simp_all [isForeignType]

private def nativeArguments (state : State) (instruction : Json) (name : String) : Except String (List Fact) := do
  let values ← arguments state instruction name
  values.forM requireNative
  pure values

private def bytes32Alignment : Json := Json.arr #[Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson (32 : Nat))])]]

private def bytes32Atom : Json := Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson (32 : Nat))])]

private def nativeFieldAlignment : Json := Json.arr #[Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("field" : String))])]]

private def nativeFieldAtom : Json := Json.mkObj [
  ("tag", toJson ("atom" : String)),
  ("value", Json.mkObj [("tag", toJson ("field" : String))])]

/-- Accept only the single fixed-byte source preimage, or the empty preimage.
Canonical comparison rejects mixed atoms, extra fields and alternate number forms. -/
private def fixedByteHashLength (alignment : Json) : Except String Nat := do
  let atoms ← alignment.getArr?
  if atoms.isEmpty then return 0
  ensure (atoms.size == 1) "byte hash requires exactly one byte alignment atom"
  let atom := atoms[0]!
  let value ← atom.getObjVal? "value"
  let length ← natField value "length"
  ensure (length ≤ Noctium.maxByteOperationLength)
    "byte hash preimage length is unsupported"
  let canonical := Json.arr #[Json.mkObj [
    ("tag", toJson ("atom" : String)),
    ("value", Json.mkObj [("tag", toJson ("bytes" : String)), ("length", toJson length)])]]
  ensure (alignment == canonical) "byte hash requires canonical fixed-byte alignment"
  pure length

private def checkedFixedByteHashTerm (opcode : String) (alignment : Json)
    (values : List Fact) : Except String Term := do
  let length ← fixedByteHashLength alignment
  ensure (values.length == bytesChunkCount length) "byte hash aligned field count mismatch"
  for (value, index) in values.reverse.zipIdx do
    ensure (value.maximum ≤ 2 ^ (8 * bytesChunkWidth length index) - 1)
      "byte hash operand lacks its exact chunk range bound"
  pure (fixedByteHashTerm opcode length (values.map (·.term)))

private def toBytes32Term (valueType : NativeValueType) (value : Term) : Except String Term := do
  match valueType with
  | .native => pure (.unary "to_bytes32_native" value)
  | .jubjubScalar => pure (.unary "to_bytes32_jubjub_scalar" value)
  | .jubjubPoint => pure (.unary "to_bytes32_jubjub_point" value)
  | _ => throw "to_bytes requires Native, JubjubScalar or JubjubPoint"

private def scalarFromBytesTerm (typeName : String) (length : Nat) (value : Term) :
    Except String (NativeValueType × Term × Nat) := do
  match typeName with
  | "Scalar<BLS12-381>" =>
    let (term, maximum) ← typedScalarFromBytesTerm .native length value
    pure (.native, term, maximum)
  | "Scalar<Jubjub>" =>
    let (term, maximum) ← typedScalarFromBytesTerm .jubjubScalar length value
    pure (.jubjubScalar, term, maximum)
  | _ => throw "from_bytes has an unsupported output type"

private def fromBytes32Term (typeName : String) (value : Term) : Except String (NativeValueType × Term × Nat) := do
  match typeName with
  | "Scalar<BLS12-381>" | "Scalar<Jubjub>" => scalarFromBytesTerm typeName 32 value
  | "Point<Jubjub>" =>
    pure (.jubjubPoint, .unary "from_bytes32_jubjub_point" value, Field.modulus - 1)
  | _ => throw "from_bytes has an unsupported output type"

private def alignedBytes32Pairs : List Fact → Except String (List (Term × Term))
  | [] => pure []
  | highByte :: low31 :: rest => do
    ensure (highByte.maximum ≤ 255 && low31.maximum ≤ 2 ^ (31 * 8) - 1)
      "Bytes32 persistent_hash operands lack byte-aligned range constraints"
    pure ((highByte.term, low31.term) :: (← alignedBytes32Pairs rest))
  | _ => throw "Bytes32 persistent_hash requires two fields per aligned value"

private def fabAlignmentDescriptor (atom : Json) : Except String String := do
  ensure ((← stringField atom "tag") == "atom") "mixed FAB alignment entry must be an atom"
  let value ← atom.getObjVal? "value"
  match ← stringField value "tag" with
  | "field" =>
    fields value ["tag"]
    pure "field"
  | "bytes" => do
    fields value ["tag", "length"]
    let length ← natField value "length"
    ensure (length ≤ Noctium.maxByteOperationLength)
      "mixed FAB byte atom width is unsupported"
    pure s!"bytes:{length}"
  | _ => throw "mixed FAB alignment has an unsupported atom"

private def checkedFabHashOperands (alignment : Json) (values : List Fact) :
    Except String (List String × List Term) := do
  let atoms ← alignment.getArr?
  let hasOpening := atoms.size == Types.defaultLimits.maxExpandedNodes + 1 &&
    atoms[0]? == some bytes32Atom
  ensure (atoms.size > 0 &&
    (atoms.size ≤ Types.defaultLimits.maxExpandedNodes || hasOpening))
    "mixed FAB alignment exceeds the checked layout-node budget"
  let descriptors ← atoms.toList.mapM fabAlignmentDescriptor
  let mut remaining := values
  let mut terms : Array Term := #[]
  for descriptor in descriptors do
    match descriptor with
    | "field" =>
      let some value := remaining.head? | throw "mixed FAB field atom lacks an operand"
      remaining := remaining.drop 1
      terms := terms.push value.term
    | descriptor =>
      let some width := (descriptor.drop 6).toNat? | throw "mixed FAB byte atom width is malformed"
      if width == 0 then
        pure ()
      else if width == 32 then
        let some highByte := remaining[0]? | throw "mixed FAB Bytes32 atom lacks its high byte"
        let some low31 := remaining[1]? | throw "mixed FAB Bytes32 atom lacks its low 31 bytes"
        ensure (highByte.maximum ≤ 255 && low31.maximum ≤ 2 ^ (31 * 8) - 1)
          "mixed FAB Bytes32 operands lack canonical byte ranges"
        remaining := remaining.drop 2
        terms := terms.push highByte.term
        terms := terms.push low31.term
      else do
        let count := bytesChunkCount width
        let chunks := remaining.take count
        ensure (chunks.length == count) "mixed FAB byte atom lacks aligned chunk operands"
        for (value, index) in chunks.zipIdx do
          let chunkWidth := bytesChunkWidth width (count - 1 - index)
          ensure (value.maximum ≤ 2 ^ (8 * chunkWidth) - 1)
            "mixed FAB byte operand lacks its exact chunk range"
        remaining := remaining.drop count
        for value in chunks do
          terms := terms.push value.term
  ensure remaining.isEmpty "mixed FAB alignment and operand counts differ"
  pure (descriptors, terms.toList)

private def equalityPairMatches (left right : Term) (pair : Term × Term) : Bool :=
  (left == pair.1 && right == pair.2) || (left == pair.2 && right == pair.1)

private def canonicalScalarInputMatches (expected : Expected) (left right : Term) : List String :=
  (expected.rawInputs ++ expected.inputs).filterMap fun input =>
    if !input.canonicalJubjubScalar then none else
    let raw := Term.input input.identifier
    let reduced := Term.unary "jubjub_scalar_from_native" raw
    let encoded := Term.unary "jubjub_scalar_to_native" reduced
    if (left == raw && right == encoded) || (left == encoded && right == raw) then
      some input.identifier else none

def validateInstruction (expected : Expected) (state : State) (instruction : Json) : Except String State := do
  let opcode ← stringField instruction "op"
  let descriptor ← requireInstruction opcode
  fields instruction ("op" :: descriptor.fields)
  match opcode with
  | "public_input" | "private_input" =>
    let some required := expected.inputs[state.inputCount]? | throw "unexpected native transcript input"
    let valueType ← match required.ty with
      | .foreign kind => do
        ensure ((← stringField instruction "type") == kind.nativeName) "foreign input type differs from source"
        pure (NativeValueType.foreign kind)
      | _ => do
        nativeType (← instruction.getObjVal? "type")
        pure NativeValueType.native
    match required.activityGuard with
    | none =>
      ensure (← instruction.getObjVal? "guard").isNull
        "unexpected native input activity guard"
    | some expectedGuard =>
      ensure (expected.mode == .ledgerCall && descriptor.privacy.guard == .sourceBoundPublicRead)
        "conditional inputs require a source-bound public ledger read"
      let guard ← nativeOperand state (← stringField instruction "guard")
      requireBoolean guard
      ensure (guard.term == expectedGuard) "native read activity guard mismatch"
    let output ← stringField instruction "output"
    ensure (output == required.identifier &&
      descriptor.privacy.inputVisibility == some required.visibility)
      "native transcript input schema/order mismatch"
    let foreignValid := isForeignType valueType
    let state ← define state output {
      term := .input output
      valueType
      foreignValid
      maximum := if foreignValid then 0 else Field.modulus - 1
    }
    pure {state with inputCount := state.inputCount + 1}
  | "copy" => do
    let value ← argument state instruction "val"
    defineResult state instruction {value with term := copyTerm value.term}
  | "mul" => do
    let left ← argument state instruction "a"
    let right ← argument state instruction "b"
    if let .foreign kind := left.valueType then do
      ensure (right.valueType == left.valueType && kind.modulus?.isSome)
        "foreign multiplication requires matching prime fields"
      defineResult state instruction (← foreignResult kind (foreignBinaryTerm "mul" kind left.term right.term) [left, right])
    else do
      requireNative left
      requireNative right
      let bound := left.maximum * right.maximum
      let maximum := if bound < Field.modulus then bound else Field.modulus - 1
      defineResult state instruction (← combine (.binary opcode left.term right.term) maximum [left, right])
  | "inv" => do
    let value ← operand state (← stringField instruction "a")
    if let .foreign kind := value.valueType then do
      ensure kind.modulus?.isSome "foreign inverse requires a prime field"
      ensure (state.establishedAssertions.contains (foreignNonzeroTerm kind value.term))
        "foreign inverse lacks its explicit nonzero assertion"
      defineResult state instruction (← foreignResult kind (foreignUnaryTerm "inv" kind value.term) [value])
    else do
      let (termOpcode, maximum) ← match value.valueType with
        | .native => pure ("inverse_native", Field.modulus - 1)
        | .jubjubScalar => pure ("inverse_jubjub_scalar", Jubjub.scalarOrder - 1)
        | _ => throw "inv supports only qualified prime-field operands"
      ensure (value.maximum ≤ maximum) "inv operand range precondition is not established"
      ensure (value.maximum > 0) "inv cannot invert an operand known to be zero"
      let fact ← combine (.unary termOpcode value.term) maximum [value]
      defineResult state instruction {fact with valueType := value.valueType}
  | "add" | "test_eq" => do
    let left ← argument state instruction "a"
    let right ← argument state instruction "b"
    ensure (left.valueType == right.valueType)
      "native equality/add operands have different typed values"
    if opcode == "test_eq" then do
      requireForeignValid left
      requireForeignValid right
      ensure ((byteLength? left.valueType).isNone) "typed byte equality is unsupported by this source surface"
      let fact ← combine (.binary "test_eq" left.term right.term) 1 [left, right]
      defineResult state instruction fact
    else if let .foreign kind := left.valueType then do
      defineResult state instruction (← foreignResult kind (foreignBinaryTerm "add" kind left.term right.term) [left, right])
    else if left.valueType == .jubjubPoint then do
      let fact ← combine (.binary "add_jubjub_point" left.term right.term)
        (Field.modulus - 1) [left, right]
      defineResult state instruction {fact with valueType := .jubjubPoint}
    else do
      requireNative left
      requireNative right
      let bound := left.maximum + right.maximum
      let maximum := if bound < Field.modulus then bound else Field.modulus - 1
      defineResult state instruction (← combine (.binary "add" left.term right.term) maximum [left, right])
  | "neg" | "not" => do
    let value ← argument state instruction "a"
    if opcode == "not" then do
      requireNative value
      requireBoolean value
      defineResult state instruction (← combine (.unary "not" value.term) 1 [value])
    else if let .foreign kind := value.valueType then do
      defineResult state instruction (← foreignResult kind (foreignUnaryTerm "neg" kind value.term) [value])
    else if value.valueType == .jubjubPoint then do
      let fact ← combine (.unary "neg_jubjub_point" value.term) (Field.modulus - 1) [value]
      defineResult state instruction {fact with valueType := .jubjubPoint}
    else do
      requireNative value
      let maximum := if value.maximum == 0 then 0 else Field.modulus - 1
      defineResult state instruction (← combine (.unary "neg" value.term) maximum [value])
  | "load_constant" => do
    let typeName ← stringField instruction "type"
    let encoding ← arrayField instruction "encoding"
    if typeName == "Bool" then do
      ensure (encoding.size == 1) "Bool constant requires exactly one encoded field"
      let value ← immediate (← encoding[0]!.getStr?)
      ensure (value ≤ 1) "Bool constant encoding must be zero or one"
      defineResult state instruction {term := typedBoolConstantTerm value, maximum := value, valueType := .bool}
    else do
      let some kind := Foreign.kinds.find? (·.nativeName == typeName)
        | throw "load_constant codec is not qualified"
      ensure (encoding.size == kind.encodedFieldCount) "foreign constant encoded field count mismatch"
      let values ← encoding.toList.mapM fun item => do immediate (← item.getStr?)
      match kind with
      | .base _ | .scalar _ => discard (Foreign.decodeField kind values)
      | .point curve => do
        let point ← Foreign.decodePoint curve values
        ensure ((← Foreign.encodePoint curve point) == values) "foreign point constant encoding is not canonical"
      defineResult state instruction {
        term := foreignConstantTerm kind values
        maximum := 0
        valueType := .foreign kind
        foreignValid := true
      }
  | "and" | "or" | "xor" => do
    let values ← arguments state instruction "inputs"
    ensure (!values.isEmpty) "typed Boolean gate requires at least one operand"
    for value in values do
      ensure (value.valueType == .bool) "typed Boolean gate requires Bool operands"
      requireBoolean value
    let fact ← combine (typedBoolGateTerm opcode (values.map (·.term))) 1 values
    defineResult state instruction {fact with valueType := .bool}
  | "cond_select" =>
    let condition ← nativeArgument state instruction "bit"
    requireBoolean condition
    let yes ← argument state instruction "a"
    let no ← argument state instruction "b"
    ensure (yes.valueType == no.valueType && (yes.valueType == .native || yes.valueType == .bool || isForeignType yes.valueType))
      "cond_select requires matched Native, Bool or qualified foreign arms"
    requireForeignValid yes
    requireForeignValid no
    if yes.valueType == .bool then do
      requireBoolean yes
      requireBoolean no
    let term := if yes.valueType == .bool && yes.term == typedBoolConstantTerm 1 &&
        no.term == typedBoolConstantTerm 0 then nativeToBoolTerm condition.term
      else selectTerm condition.term yes.term no.term
    let fact ← combine term (max yes.maximum no.maximum) [condition, yes, no]
    defineResult state instruction {fact with
      valueType := yes.valueType
      foreignValid := isForeignType yes.valueType && yes.foreignValid && no.foreignValid
    }
  | "constrain_to_boolean" => refine state (← stringField instruction "val") 1
  | "constrain_bits" =>
    refine state (← stringField instruction "val") (2 ^ (← width instruction) - 1)
  | "constrain_eq" =>
    let leftText ← stringField instruction "a"
    let rightText ← stringField instruction "b"
    let left ← operand state leftText
    let right ← operand state rightText
    ensure (left.valueType == right.valueType)
      "constrain_eq operands have different native types"
    if left.valueType == .native then do
      let maximum := min left.maximum right.maximum
      let state ← refine state leftText maximum
      let state ← refine state rightText maximum
      let canonical := canonicalScalarInputMatches expected left.term right.term
      let coordinatePairs := state.requiredCoordinateEqualities.filter fun pair =>
        equalityPairMatches left.term right.term pair
      pure {state with
        canonicalScalarInputs := (state.canonicalScalarInputs ++ canonical).eraseDups
        establishedCoordinateEqualities :=
          (state.establishedCoordinateEqualities ++ coordinatePairs).eraseDups}
    else
      ensure (left.valueType == .jubjubScalar || left.valueType == .jubjubPoint || isForeignType left.valueType)
        "constrain_eq supports only qualified typed values"
      requireForeignValid left
      requireForeignValid right
      pure state
  | "less_than" =>
    let leftText ← stringField instruction "a"
    let left ← nativeOperand state leftText
    let right ← nativeArgument state instruction "b"
    let bits ← width instruction
    ensure (left.maximum < 2 ^ bits && right.maximum < 2 ^ bits)
      "less_than operand range precondition is not established"
    let fact ← combine (.binary s!"less_than:{bits}" left.term right.term) 1 [left, right]
    let assumption := match literalNumber? right.term with
      | some bound => if leftText.startsWith "%" then some (leftText, bound) else none
      | none => none
    defineResult state instruction {fact with assertedLessThan := assumption}
  | "assert" =>
    let value ← nativeArgument state instruction "cond"
    requireBoolean value
    let state := if expected.assertions[state.assertionCount]? == some value.term then
      {state with assertionCount := state.assertionCount + 1} else state
    let state := {state with establishedAssertions := state.assertionsWith value.term}
    if let some (identifier, exclusive) := value.assertedLessThan then
      ensure (exclusive > 0) "asserted less_than has an impossible zero bound"
      refine state identifier (exclusive - 1)
    else pure state
  | "sha512" | "keccak256" => do
    let values ← nativeArguments state instruction "inputs"
    let alignment ← instruction.getObjVal? "alignment"
    let atoms ← alignment.getArr?
    ensure (atoms.size ≤ Types.defaultLimits.maxExpandedNodes)
      "FAB byte hash alignment exceeds the checked layout-node budget"
    let singleByteAtom := if atoms.size == 1 then
      match atoms[0]!.getObjVal? "value" with
      | .ok value => (stringField value "tag").toOption == some "bytes"
      | .error _ => false
      else false
    let term ← if atoms.isEmpty || singleByteAtom then
      checkedFixedByteHashTerm opcode alignment values
    else do
      let (descriptors, operands) ← checkedFabHashOperands alignment values
      pure (fabByteHashTerm opcode descriptors operands)
    let fact ← combine term 0 values
    defineResult state instruction {fact with valueType := byteValueType (if opcode == "sha512" then 64 else 32)}
  | "persistent_hash" => do
    let alignment ← instruction.getObjVal? "alignment"
    let values ← nativeArguments state instruction "inputs"
    let term ← if alignment == bytes32Alignment then do
        let pairs ← alignedBytes32Pairs values
        match pairs with
        | [pair] => pure (persistentHashVector32Term [pair])
        | _ => throw "Bytes32 persistent_hash requires exactly two aligned field operands"
      else if alignment == nativeFieldAlignment then do
        match values with
        | [value] => pure (persistentHashNativeTerm value.term)
        | _ => throw "Native persistent_hash requires exactly one field operand"
      else do
        let atoms ← alignment.getArr?
        if atoms.size ≥ 1 && atoms.size ≤ Types.defaultLimits.maxExpandedNodes &&
            atoms.all (· == nativeFieldAtom) then do
          ensure (values.length == atoms.size)
            "Native vector persistent_hash field count differs from its alignment"
          pure (persistentHashNativeVectorTerm (values.map (·.term)))
        else if atoms.size ≤ 1 then
          checkedFixedByteHashTerm opcode alignment values
        else if atoms.any (fun atom =>
            match atom.getObjVal? "value" with
            | .ok value =>
              match value.getObjVal? "tag" with
              | .ok tag => match tag.getStr? with
                | .ok "field" => true
                | _ => false
              | .error _ => false
            | .error _ => false) || atoms.any (fun atom =>
              match atom.getObjVal? "value" with
              | .ok value =>
                match value.getObjVal? "tag", value.getObjVal? "length" with
                | .ok tag, .ok length =>
                  match tag.getStr?, length.getNat? with
                  | .ok "bytes", .ok width => width != 32
                  | _, _ => false
                | _, _ => false
              | .error _ => false) then do
          let (descriptors, operands) ← checkedFabHashOperands alignment values
          pure (persistentHashFabTerm descriptors operands)
        else do
          let hasOpening := atoms.size == Types.defaultLimits.maxExpandedNodes + 1 &&
            atoms[0]? == some bytes32Atom
          ensure (atoms.size ≥ 1 &&
            (atoms.size ≤ Types.defaultLimits.maxExpandedNodes || hasOpening) &&
            atoms.all (· == bytes32Atom))
            "persistent_hash supports only bounded Bytes32 or Native field vectors"
          ensure (values.length == atoms.size * 2)
            "Bytes32 vector persistent_hash requires two fields per aligned value"
          let pairs ← alignedBytes32Pairs values
          pure (persistentHashVector32Term pairs)
    let fact ← combine term (Field.modulus - 1) values
    let output ← stringField instruction "output"
    define state output {fact with valueType := .bytes32}
  | "nth" => do
    let bytes ← argument state instruction "bytes"
    let some length := byteLength? bytes.valueType | throw "nth requires typed bytes"
    let index ← natField instruction "index"
    ensure (index < length) "nth byte index is out of range"
    let fact ← combine (bytesByteAtTerm length bytes.term index) 255 [bytes]
    defineResult state instruction {fact with valueType := .byte}
  | "encode" => do
    let input ← argument state instruction "input"
    let outputs ← arrayField instruction "outputs"
    if let .foreign kind := input.valueType then do
      requireForeignValid input
      ensure (outputs.size == kind.encodedFieldCount) "foreign encode field count mismatch"
      let mut state := state
      for index in List.range outputs.size do
        let name ← outputs[index]!.getStr?
        let fact ← combine (foreignEncodedFieldTerm kind input.term index)
          (foreignEncodedFieldMaximum kind index) [input]
        state ← define state name fact
      pure state
    else if let some length := byteLength? input.valueType then do
      defineByteChunks state input length outputs
    else if input.valueType == .bool then do
      ensure (outputs.size == 1) "Bool encode requires exactly one Native output"
      requireBoolean input
      let output ← outputs[0]!.getStr?
      let fact ← combine (boolToNativeTerm input.term) 1 [input]
      define state output fact
    else if input.valueType == .jubjubScalar then do
      ensure (outputs.size == 1) "JubjubScalar encode requires exactly one Native output"
      let output ← outputs[0]!.getStr?
      let fact ← combine (Term.unary "jubjub_scalar_to_native" input.term)
        (Jubjub.scalarOrder - 1) [input]
      define state output fact
    else if input.valueType == .byte then do
      ensure (outputs.size == 1) "Byte encode requires exactly one Native output"
      ensure (input.maximum ≤ 255) "Byte encode operand lacks its byte range precondition"
      let output ← outputs[0]!.getStr?
      define state output {input with valueType := .native}
    else throw "encode accepts only qualified typed bytes, Bool, Byte or JubjubScalar values"
  | "to_bytes" => do
    let input ← argument state instruction "input"
    if let .foreign kind := input.valueType then do
      requireForeignValid input
      let fact ← combine (foreignUnaryTerm "to_bytes" kind input.term) 0 [input]
      defineResult state instruction {fact with valueType := byteValueType kind.byteLength}
    else do
      let term ← toBytes32Term input.valueType input.term
      let fact ← combine term 0 [input]
      defineResult state instruction {fact with valueType := .bytes32}
  | "bytes_into_natives" => do
    let bytes ← argument state instruction "bytes"
    let some length := byteLength? bytes.valueType
      | throw "bytes_into_natives requires typed bytes"
    let outputs ← arrayField instruction "outputs"
    defineByteChunks state bytes length outputs
  | "reverse" => do
    let bytes ← argument state instruction "bytes"
    let some length := byteLength? bytes.valueType | throw "reverse requires typed bytes"
    ensure (0 < length && length ≤ Noctium.maxByteSequenceOperationLength) "reverse byte length is unsupported"
    let fact ← combine (reverseBytesTerm length bytes.term) 0 [bytes]
    defineResult state instruction {fact with valueType := byteValueType length}
  | "slice" => do
    let bytes ← argument state instruction "bytes"
    let some length := byteLength? bytes.valueType | throw "slice requires typed bytes"
    let start ← natField instruction "start"
    let count ← natField instruction "len"
    ensure (0 < count && start + count ≤ length && length ≤ Noctium.maxByteSequenceOperationLength)
      "native slice requires a nonempty in-bounds byte range"
    let fact ← combine (sliceBytesTerm length start (start + count) bytes.term) 0 [bytes]
    defineResult state instruction {fact with valueType := byteValueType count}
  | "concat" => do
    let values ← arguments state instruction "inputs"
    let [left, right] := values | throw "source concat requires exactly two byte operands"
    let some leftLength := byteLength? left.valueType | throw "concat requires typed bytes"
    let some rightLength := byteLength? right.valueType | throw "concat requires typed bytes"
    ensure (0 < leftLength && 0 < rightLength && leftLength + rightLength ≤ Noctium.maxByteSequenceOperationLength)
      "concat byte length is unsupported"
    let fact ← combine (concatBytesTerm leftLength rightLength left.term right.term) 0 values
    defineResult state instruction {fact with valueType := byteValueType (leftLength + rightLength)}
  | "bytes_from_natives" => do
    let values ← nativeArguments state instruction "inputs"
    let length ← natField instruction "len"
    ensure (0 < length && length ≤ Noctium.maxByteSequenceOperationLength)
      "bytes_from_natives length is unsupported"
    ensure (values.length == bytesChunkCount length) "bytes_from_natives chunk count mismatch"
    for (value, index) in values.zipIdx do
      ensure (value.maximum ≤ 2 ^ (8 * bytesChunkWidth length index) - 1)
        "bytes_from_natives operand lacks its exact chunk range bound"
    let terms := values.map (·.term)
    -- Exact complementary chunks represent the same original Bytes32 once.
    let children := if length == 32 && (reassembledBytes32? terms).isSome then
      values.take 1 else values
    let fact ← combine (bytesFromChunksTerm length terms) 0 children
    defineResult state instruction {fact with valueType := byteValueType length}
  | "from_bytes" => do
    let bytes ← argument state instruction "bytes"
    let typeName ← stringField instruction "type"
    if let some kind := Foreign.kinds.find? (·.nativeName == typeName) then do
      let some length := byteLength? bytes.valueType | throw "foreign from_bytes requires typed bytes"
      ensure (0 < length && length ≤ Noctium.maxByteOperationLength)
        "foreign from_bytes length is unsupported"
      if let .point _ := kind then
        ensure (length == kind.byteLength) "foreign point decoding requires the curve's exact byte length"
      let fact ← combine (foreignFromBytesTerm kind length bytes.term) 0 [bytes]
      defineResult state instruction {fact with valueType := .foreign kind, foreignValid := true}
    else do
      let some length := byteLength? bytes.valueType | throw "from_bytes requires typed bytes"
      ensure (0 < length && length ≤ Noctium.maxByteOperationLength)
        "from_bytes length is unsupported"
      let (valueType, term, maximum) ←
        if typeName == "Point<Jubjub>" then do
          ensure (bytes.valueType == .bytes32) "Jubjub point decoding requires a typed Bytes32 operand"
          fromBytes32Term typeName bytes.term
        else scalarFromBytesTerm typeName length bytes.term
      let fact ← combine term maximum [bytes]
      defineResult state instruction {fact with valueType}
  | "jubjub_scalar_from_native" => do
    let value ← nativeArgument state instruction "native"
    let term := Term.unary "jubjub_scalar_from_native" value.term
    let fact ← combine term (Jubjub.scalarOrder - 1) [value]
    defineResult state instruction {fact with valueType := .jubjubScalar}
  | "hash_to_curve" => do
    let values ← nativeArguments state instruction "inputs"
    ensure (values.length ≤ Types.maxCryptoOperands)
      "hash_to_curve exceeds the source field-vector bound"
    let fact ← combine (hashToCurveTerm (values.map (·.term))) (Field.modulus - 1) values
    defineResult state instruction {fact with valueType := .jubjubPoint}
  | "ec_mul_generator" => do
    let scalar ← argument state instruction "scalar"
    if let .foreign (.scalar curve) := scalar.valueType then do
      defineResult state instruction (← foreignResult (.point curve)
        (foreignUnaryTerm "mulGenerator" (.scalar curve) scalar.term) [scalar])
    else do
      ensure (scalar.valueType == .jubjubScalar) "ec_mul_generator requires a qualified curve scalar"
      let fact ← combine (.unary "ec_mul_generator_jubjub" scalar.term) (Field.modulus - 1) [scalar]
      defineResult state instruction {fact with valueType := .jubjubPoint}
  | "ec_mul" => do
    let point ← argument state instruction "a"
    let scalar ← argument state instruction "scalar"
    if let .foreign (.point curve) := point.valueType then do
      ensure (scalar.valueType == .foreign (.scalar curve)) "foreign ec_mul scalar family mismatch"
      defineResult state instruction (← foreignResult (.point curve)
        (foreignBinaryTerm "ecMul" (.point curve) point.term scalar.term) [point, scalar])
    else do
      ensure (point.valueType == .jubjubPoint && scalar.valueType == .jubjubScalar)
        "ec_mul requires a matching point and scalar"
      let fact ← combine (.binary "ec_mul_jubjub" point.term scalar.term) (Field.modulus - 1) [point, scalar]
      defineResult state instruction {fact with valueType := .jubjubPoint}
  | "from_coordinates" => do
    let inputs ← arguments state instruction "inputs"
    let [x, y] := inputs | throw "from_coordinates requires exactly two inputs"
    if let .foreign (.base curve) := x.valueType then do
      ensure (y.valueType == x.valueType) "foreign coordinate field family mismatch"
      let fact ← foreignResult (.point curve)
        (foreignBinaryTerm "fromCoordinates" (.base curve) x.term y.term) [x, y]
      defineResult state instruction {
        fact with foreignNonidentity := coordinateExtractionRequiresNonidentity curve}
    else do
      requireNative x
      requireNative y
      let pointTerm := Term.binary "from_coordinates_jubjub" x.term y.term
      let fact ← combine pointTerm (Field.modulus - 1) [x, y]
      let state ← defineResult state instruction {fact with valueType := .jubjubPoint}
      let required := [(x.term, Term.unary "jubjub_x" pointTerm), (y.term, Term.unary "jubjub_y" pointTerm)]
      pure {state with requiredCoordinateEqualities := (state.requiredCoordinateEqualities ++ required).eraseDups}
  | "into_coordinates" => do
    let point ← argument state instruction "point"
    let outputs ← arrayField instruction "outputs"
    ensure (outputs.size == 2) "into_coordinates requires exactly two outputs"
    let xName ← outputs[0]!.getStr?
    let yName ← outputs[1]!.getStr?
    if let .foreign (.point curve) := point.valueType then do
      if coordinateExtractionRequiresNonidentity curve then
        ensure (point.foreignNonidentity || state.establishedAssertions.contains (foreignNonzeroTerm (.point curve) point.term))
          "foreign coordinate extraction lacks its nonidentity assertion"
      let x ← foreignResult (.base curve) (foreignUnaryTerm "x" (.point curve) point.term) [point]
      let state ← define state xName x
      let y ← foreignResult (.base curve) (foreignUnaryTerm "y" (.point curve) point.term) [point]
      define state yName y
    else do
      ensure (point.valueType == .jubjubPoint) "into_coordinates requires a qualified point"
      let x ← combine (.unary "jubjub_x" point.term) (Field.modulus - 1) [point]
      let state ← define state xName x
      let y ← combine (.unary "jubjub_y" point.term) (Field.modulus - 1) [point]
      define state yName y
  | "transient_hash" =>
    let values ← nativeArguments state instruction "inputs"
    let terms := values.map (·.term)
    let limit := match terms with
      | .unary "jubjub_x" r :: .unary "jubjub_y" r' ::
          .unary "jubjub_x" key :: .unary "jubjub_y" key' :: _ =>
        if r == r' && key == key' then maxSchnorrMessageFields + 4
        else Types.maxCryptoOperands
      | _ => Types.maxCryptoOperands
    ensure (values.length ≤ limit) "transient_hash exceeds the source field-vector bound"
    let fact ← match conditionalSwapHash? terms with
      | some term => combine term (Field.modulus - 1) (values.take 1)
      | none => combine (.hash terms) (Field.modulus - 1) values
    defineResult state instruction fact
  | "impact" =>
    ensure (descriptor.privacy == .publicBindingSink) "native Impact lacks a public binding policy"
    let guardText ← stringField instruction "guard"
    let guard ← nativeOperand state guardText
    requireBoolean guard
    let values ← nativeArguments state instruction "inputs"
    let some group := expected.groups[state.groupCount]? | throw "unexpected native activity group"
    let expectedGuard ← if expected.groupGuards.isEmpty then pure (.constant 1) else
      match expected.groupGuards[state.groupCount]? with
      | some guard => pure guard
      | none => throw "source activity guard schedule is incomplete"
    ensure (guard.term == expectedGuard)
      "native Impact guard differs from the source-derived activity guard"
    let actualTerms := values.map (·.term)
    ensure (actualTerms == group) "native transcript activity grouping/payload mismatch"
    pure {state with groupCount := state.groupCount + 1}
  | "output" =>
    ensure (descriptor.privacy == .publicReturn) "native output lacks a public return policy"
    let values ← nativeArguments state instruction "vals"
    ensure (values.map (·.term) == expected.returns) "native return signature/value mismatch"
    pure state
  | _ => throw "registered native descriptor has no executable validation rule"

end Noctium.Backend.Native
