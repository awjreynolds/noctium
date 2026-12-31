# Circuits, entries and interfaces

[Language reference and check labels](../language.md#whole-call-check)

A circuit declares inputs and computes values. An entry selects a circuit and performs ledger actions. Place all state declarations before the first entry. A ledger function returns Unit. A source function computes a value.

## Source requirements

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`noctium_require_source_api "0.1.0"`](../../tests/LanguageExamples.lean#L5) | Require a source API version or range. Incompatible versions fail. | No | <!-- command commandNoctium_require_source_api_ -->
| [`noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"`](../../tests/LanguageExamples.lean#L6) | Require a target profile. A different selected profile fails. | No | <!-- command commandNoctium_require_target_ -->

## Circuit body

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`public x : Native`](../../tests/LanguageExamples.lean#L11) | Declare a public input. Names must be unique. | After | <!-- nlcstmt nlcstmtPublic_:_ -->
| [`private a : UInt 8`](../../tests/AggregateState.lean#L8) | Declare a private input. Public release needs disclosure review. | After | <!-- nlcstmt nlcstmtPrivate_:_ -->
| [`let lead : UInt 8 := byteAt(key, 0)`](../../tests/LanguageExamples.lean#L77) | Bind a local value. The declared type must fit. | After | <!-- nlcstmt nlcstmtLet_:_:=_ -->
| [`assert a >= b, "lower limit missed"`](../../tests/UIntOrder.lean#L30) | Reject `assert(a >= b, "lower limit missed")`. The link shows the correction. | Refused | <!-- nlcstmt circuitCallWithMessage -->
| [`assert a >= b, "lower limit missed"`](../../tests/UIntOrder.lean#L30) | Check a Boolean. False stops the call with the message. | Rule | <!-- nlcstmt nlcstmtAssert_,_ -->
| [`output nextNonce : Bytes32 := shieldedOutputNonce(nonce)`](../../tests/LanguageExamples.lean#L15) | Publish a named result. The declared type must fit. | After | <!-- nlcstmt nlcstmtOutput_:_:=_ -->
| [`noctium_circuit noInputs where end`](../../tests/CoinClaims.lean#L86) | Declare circuit inputs, constraints and outputs. Duplicate bindings fail. | After | <!-- command circuitCommand -->

## Contract and entries

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`noctium_contract VaultTarget where entry ping uses vaultMethod where end end`](../../tests/InterfaceEligibility.lean#L90) | Declare public state before entries. State names must be unique. | After | <!-- command contractCommand -->
| [`x : Native`](../../tests/SourceFunctions.lean#L79) | Declare a ledger parameter. Duplicate names fail. | After | <!-- nlfunctionparam nlfunctionparam_:_ -->
| [`noctium_function bump(n : UInt 16) : Unit where increment total by n end`](../../tests/ConstructorLoops.lean#L43) | Define reusable ledger actions. Only Unit results here. | After | <!-- nlentry nlentryNoctium_function_(_):UnitWhere_End -->
| [`entry inspect uses keys where read total as count return result : UInt 64 := count end`](../../tests/LanguageExamples.lean#L68) | Attach a circuit to an entry. The circuit must exist. | After | <!-- nlentry nlentryEntry_Uses_Where__End -->
| [`entry ping uses shadowMethod arguments [] where end`](../../tests/InterfaceEligibility.lean#L72) | List private circuit inputs in call order. Omit other witnesses such as the spending secret. | After | <!-- nlentry nlentryEntry_Uses__[_]Where__End -->
| [`entry ping from methodSource entry "indirect" end`](../../tests/InterfaceEligibility.lean#L51) | Import a helper entry. The named export must exist. | After | <!-- nlentry nlentryEntry_From_Entry_End -->

## Documentation

Put one doc comment directly above a subject. The editor shows it on hover. A comment changes no circuit and no plan. The line numbers in `noctium.json` follow the source. [The guide](../guide/first.md#document-a-contract) says what to write.

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`/-- Checks one size. -/ noctium_circuit documentedInputs where /-- Everyone sees the size. -/ public size : UInt 8 end`](../../tests/LanguageExamples.lean#L92) | Describe a circuit. Two comments in a row fail. | After | <!-- command documentedCircuit -->
| [`/-- Checks one size. -/ noctium_circuit documentedInputs where /-- Everyone sees the size. -/ public size : UInt 8 end`](../../tests/LanguageExamples.lean#L92) | Reject `/-- Checks one size. -/ end`. The link shows the correction. | Refused | <!-- command orphanDocumentation -->
| [`/-- Keeps no state. -/ noctium_contract DocumentedPing where /-- Anyone may call. -/ entry ping uses documentedInputs where end end`](../../tests/LanguageExamples.lean#L98) | Describe a contract. Two comments in a row fail. | After | <!-- command documentedContract -->
| [`/-- Everyone sees the size. -/ public size : UInt 8`](../../tests/LanguageExamples.lean#L94) | Describe an input, output or assertion. A comment on `let` fails. | After | <!-- nlcstmt documentedInput -->
| [`/-- The largest accepted size. -/ cell limit : UInt 8`](../../tests/LanguageExamples.lean#L106) | Describe any state, also after `sealed`, or a constructor. A comment between the keyword and the name fails. | After | <!-- nlstate documentedState -->
| [`/-- Anyone may call. -/ entry ping uses documentedInputs where end`](../../tests/LanguageExamples.lean#L100) | Describe an entry for its callers. The report prints the sentence. | After | <!-- nlentry documentedEntry -->
| [`/-- The deployer chooses the limit. -/ start : UInt 8`](../../tests/LanguageExamples.lean#L109) | Describe a deployment argument. The comment stands inside the parentheses. | No | <!-- nlconstructorparam documentedParameter -->
| [`/-- A limit of zero would refuse every call. -/ assert start > 0, "zero limit"`](../../tests/LanguageExamples.lean#L111) | Describe a deployment assertion. A comment on another action fails. | No | <!-- nlconstructorinit documentedInit -->
| [`/-- Keeps large sizes out. -/ assert size <= most, "too large"`](../../tests/LanguageExamples.lean#L117) | Describe an entry assertion. A comment on another action fails. | After | <!-- nlstatement documentedStatement -->

## Statements

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`for index in 1 ..< 4 do read total as prior let updated := add(prior, index) write total := updated end`](../../tests/LedgerLoops.lean#L15) | Repeat over a half-open range. The expansion must fit the loop budget. | After | <!-- nlstatement nlstatementFor_In_..<_Do_End -->
| [`for amount in amounts do read total as prior let updated := add(mul(prior, 10), disclose(amount)) write total := updated end`](../../tests/LedgerLoops.lean#L20) | Iterate a named sequence. The source must be iterable. | After | <!-- nlstatement nlstatementFor_In_Do_End -->
| [`let reply := call route.update(7)`](../../tests/TypedContractReference.lean#L619) | Call a typed method and bind its result. The signature must match. A result with several fields cannot hold a Bytes value. Use callCommitment there. | No | <!-- nlstatement nlstatementLet_:=Call_(_) -->
| [`call receiver.notify(7)`](../../tests/TypedContractReference.lean#L842) | Call a typed method without binding a result. Use the word call. | No | <!-- nlstatement nlstatement__(_) -->
| [`let receipt := call target.pay({ approved := true, fee := disclose(charge), amount := disclose(requested)})`](../../tests/GroupedCallArguments.lean#L60) | Pass one record by field name and bind the result. Each field appears once, in any order. | No | <!-- nlstatement nlstatementLet_:=Call_({_}) -->
| [`call journal.note({count := 7})`](../../tests/GroupedCallArguments.lean#L170) | Pass one record without binding a result. Unknown fields fail. | No | <!-- nlstatement nlstatement__({_}) -->
| [`let squared := mul(i, i)`](../../tests/ConstructorLoops.lean#L37) | Name a local expression. Unknown references fail. | After | <!-- nlstatement nlstatementLet_:=_ -->
| [`assert known, "known must hold"`](../../contracts/EffectCallCases.lean#L48) | Reject `assert(known, "known must hold")`. The link shows the correction. | Refused | <!-- nlstatement entryCallWithMessage -->
| [`bump(delta)`](../../tests/ConstructorLoops.lean#L39) | Invoke a ledger function by name. Arity and parameter types must match. | After | <!-- nlstatement nlstatement_(_) -->
| [`read total as count`](../../tests/LanguageExamples.lean#L69) | Run one ledger effect. Its state path must be valid. | After | <!-- nlstatement nlstatement_ -->
| [`if enabled then { accumulate(second) } else { }`](../../tests/SourceFunctions.lean#L84) | Choose a block with a Boolean. Both blocks must type-check. The condition is always checked, also when both blocks are empty. | After | <!-- nlstatement nlstatementIf_Then{_}Else{_} -->

## Results

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`return low : Bool := below`](../../tests/LanguageExamples.lean#L31) | Return a named expression. The declared type must fit. | After | <!-- nlreturn nlreturnReturn_:_:=_ -->
| [`returnMaybe head as (headPresent, headValue)`](../../tests/GuardedConstructorListCounter.lean#L27) | Return a Maybe from a presence flag and value. The flag must be Boolean. | After | <!-- nlreturn nlreturnReturnMaybe_As(_,_) -->
| [`returnEither result as (isLeft, leftValue, rightValue)`](../../tests/NativeScalarEitherReturns.lean#L21) | Return an Either from a tag and two arms. The tag must be Boolean. | After | <!-- nlreturn nlreturnReturnEither_As(_,_,_) -->
| [`return flags`](../../examples/AggregateSerialization.lean#L81) | Return an existing binding. Unknown names fail. | After | <!-- nlreturn nlreturnReturn_ -->

## Migration

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`prior next : Bool`](../../tests/MigrationDeclaration.lean#L49) | Describe an old cell. The stored layout must match. | No | <!-- nlmigrationcell nlmigrationcellPrior_:_ -->
| [`next next : Bool := next`](../../tests/MigrationDeclaration.lean#L52) | Compute a new cell. Its expression must fit. | No | <!-- nlmigrationcell nlmigrationcellNext_:_:=_ -->
| [`noctium_migration LargestNarrowNumber where prior total : UInt 9 prior version : UInt 9 next total : UInt 16 := total next version : UInt 16 := uint(512) end`](../../tests/MigrationDeclaration.lean#L39) | Declare an ordered cell migration. Prior references must resolve. | No | <!-- command migrationCommand -->

## Interfaces

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`left : Bool`](../../examples/AggregateSerialization.lean#L102) | Name a signature field. Use distinct names. | No | <!-- nlinterfacefield nlinterfacefield_:_ -->
| [`tag : Bytes 2`](../../examples/AggregateSerialization.lean#L104) | Declare one interface value. Its type must resolve. | No | <!-- nlinterfacevalue nlinterfacevalue_ -->
| [`reply := fields(updated : TypedRefAmount)`](../../tests/TypedContractReference.lean#L47) | Group signature fields by name. Field order matters. | No | <!-- nlinterfacevalue nlinterfacevalue_:=Fields(_) -->
| [`entry ping accepts [] yields []`](../../tests/InterfaceEligibility.lean#L24) | Declare accepted and returned values. Entry names must be unique. | No | <!-- nlinterfaceentry nlinterfaceentryEntry_Accepts[_]Yields[_] -->
| [`noctium_interface PingInterface where entry ping accepts [] yields [] end`](../../tests/InterfaceEligibility.lean#L23) | Declare a contract interface. Duplicate methods fail. | No | <!-- command interfaceCommand -->
| [`noctium_implements Codec implements PaymentInspection`](../../examples/AggregateSerialization.lean#L112) | Compare a contract with an interface. Signature mismatches fail. | No | <!-- command implementsCommand -->
| [`tag`](../../examples/EligibilityEscrowComposition.lean#L53) | Pass one value. Its type must match the call signature. | No | <!-- nlcallvalue nlcallvalue_ -->
| [`payload := fields(amount)`](../../tests/TypedContractReference.lean#L168) | Pass a named group of fields. Order and arity must match. | No | <!-- nlcallvalue nlcallvalue_:=Fields(_) -->
| [`callCommitment(EligibilityRegistry, "authorize", opening, [beneficiary, tag], [])`](../../examples/EligibilityEscrowComposition.lean#L52) | Commit to a contract entry, opening, inputs and results. Unknown entries fail. | No | <!-- nlexpr nlexprCallCommitment(_,_,_,[_],[_]) -->
| [`callCommitment("update", 1, [payload := fields(amount)], [reply := fields(expected)])`](../../tests/TypedContractReference.lean#L167) | Commit through the target interface. Requires a typed reference. | No | <!-- nlexpr nlexprCallCommitment(_,_,[_],[_]) -->
| [`callCommitment(PayShape, PayCall, "pay", again, [count], [])`](../../tests/CallCertificateScope.lean#L69) | Commit with a callee and interface. The entry signature must agree. | No | <!-- nlexpr nlexprCallCommitment(_,_,_,_,[_],[_]) -->

A [call claim](../guide/calls.md) requires a matching call in the same transaction. The app supplies both calls. For example, a vault expecting a token transfer still needs someone to authorize the token debit. `noctium check` checks the declarations. `noctium test` replays `claimContractCall` only in a [pair test](../guide/pairs.md). A test of the vault alone stops and names `callPair`.

## Programs and modules

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`noctium_helper_circuit asymmetricUintSubtractionCircuit from asymmetricProgram entry "subtractAsymmetric"`](../../tests/AsymmetricUintSubtraction.lean#L23) | Compile an exported helper circuit. The export must resolve. | After | <!-- command helperCircuitCommand -->
| [`noctium_generic_circuit fieldForward from source entry "field"`](../../tests/NestedGenericForwarding.lean#L38) | Compile a generic helper entry. Its instantiation must resolve. | After | <!-- command genericHelperCircuitCommand -->
| [`noctium_component_circuit componentRelease from componentDisclosureProgram entry "release"`](../../tests/component-disclosure/authorized.lean#L33) | Compile a component entry. Unknown exports fail. | After | <!-- command componentCircuitCommand -->
| [`noctium_control pairHost from pairProgram entry "pair"`](../../contracts/WitnessSource.lean#L127) | Extract the host control plan. The source must supply the entry. | After | <!-- command controlPlanCommand -->
| [`noctium_witness_circuit plainMethod from methodSource entry "plain"`](../../tests/InterfaceEligibility.lean#L21) | Compile a witness program entry. Unknown exports fail. | After | <!-- command witnessCircuitCommand -->
| [`noctium_witness_circuit guardedWitnessValues from guardedWitnessProgram entry "claim" expose checkedCircuit`](../../contracts/GuardedWitness.lean#L41) | Name the checked circuit option after the export. Other option names fail. | After | <!-- command witnessCircuitCommand@expose -->
| [`noctium_witness_circuit specializedCount from generic(genericCountSource) entry "countTwice"`](../../tests/ReadableRecordConstruction.lean#L95) | Compile a generic witness entry. The specialization must resolve. | After | <!-- command genericWitnessCircuitCommand -->
| [`noctium_module from modulePingRoot`](../../tests/InterfaceEligibility.lean#L149) | Register a module request. Imports must resolve. | After | <!-- command moduleSourceCommand -->
| [`noctium_module_type LocalKey from importedModuleTypesRequest with "selected", "LocalKey"`](../../tests/modules/ImportedModuleTypes.lean#L128) | Import a named module type. The selected type must exist. | After | <!-- command moduleTypeCommand -->
| [`noctium_module_contract ModulePing from modulePingRequest`](../../tests/InterfaceEligibility.lean#L151) | Build a module contract. The request must describe a contract. | After | <!-- command moduleContractCommand -->
