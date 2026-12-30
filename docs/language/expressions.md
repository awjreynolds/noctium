# Values and conditions

[Language reference and check labels](../language.md#whole-call-check)

Use a bare name for a bound value. A numeral gets its type from the destination when available. A wider result needs an explicit narrowing cast. Field arithmetic wraps at the field modulus.

## Names and literals

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`x`](../../tests/LanguageExamples.lean#L14) | Read a binding in scope. Unknown names fail. | Rule | <!-- nlexpr nlexpr_ -->
| [`1`](../../tests/LanguageExamples.lean#L53) | Unsigned literal or contextual number. The destination must fit. | Rule | <!-- nlexpr nlexpr__1 -->
| [`true`](../../tests/LanguageExamples.lean#L26) | Boolean truth. Use a Boolean destination. | Rule | <!-- nlexpr nlexprTrue -->
| [`false`](../../contracts/NativeBlockTime.lean#L14) | Boolean falsehood. Use a Boolean destination. | Rule | <!-- nlexpr nlexprFalse -->
| [`let y := me in y`](../../tests/AddressTypeForms.lean#L24) | Bind once for the body. The name has no scope in its own value. | Rule | <!-- nlexpr nlexprLet_:=_In_ -->
| [`tupleAt(pair, 0)`](../../tests/OrdinaryTupleInputs.lean#L10) | Read a tuple input by zero-based position. The index must exist. | After | <!-- nlexpr ordinaryTupleProjectionSyntax -->
| [`copyValue(me)`](../../tests/AddressTypeForms.lean#L21) | Copy a value. A name outside scope fails. | No | <!-- nlexpr nlexprCopyValue(_) -->
| [`uint(1)`](../../tests/LanguageExamples.lean#L65) | Unsigned literal bounded by its value. Maximum 2^248 minus one. | Rule | <!-- nlexpr nlexprUint(_) -->
| [`cast(Native, 0)`](../../tests/ShieldedMintRecipient.lean#L22) | Convert a scalar. Values outside the destination range fail. | Rule | <!-- nlexpr nlexprCast(_,_) -->
| [`default(Amount)`](../../tests/NominalUInt.lean#L41) | Build the type's zero value. Large byte defaults exceed the literal limit. | After | <!-- nlexpr nlexprDefault(_) -->

## Calculations

`a - b - c` means `(a - b) - c`. Write `a - (b - c)` to subtract the difference. In `a - b == c`, subtraction runs first. Comparisons do not chain. Put a space before `!=`, because a name can end in `!`. The lexer reads `a--b` as `a` followed by a comment, and Noctium rejects the missing space. Write `a --b` for a comment or `a - b` for subtraction. Use `boolAnd(a == b, b == c)` to test all three for equality. Negative literals are unavailable.

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`add(i, j)`](../../tests/ReadableFiniteRange.lean#L107) | Add numbers. Unsigned sums widen. Narrow destinations need a cast. | Rule | <!-- nlexpr nlexprAdd(_,_) -->
| [`mul(i, i)`](../../tests/ConstructorLoops.lean#L37) | Multiply numbers. Unsigned products must fit the supported width. | No | <!-- nlexpr nlexprMul(_,_) -->
| [`n - 1`](../../tests/SourceFormCoverage.lean#L566) | Subtract left to right, before comparison. Unsigned underflow fails. | Rule | <!-- nlexpr infixSubtraction -->
| [`(sub - c)`](../../tests/AssertBeforeSubtract.lean#L47) | Group an expression before applying another operator. | After | <!-- nlexpr groupedExpression -->
| [`inv(scalar)`](../../tests/NativeInverse.lean#L10) | Invert Native or JubjubScalar. Zero has no inverse. | No | <!-- nlexpr nlexprInv(_) -->

## Conditions

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`boolAnd(left, right)`](../../tests/BooleanGates.lean#L14) | Conjunction. Both operands must be Boolean. | Rule | <!-- nlexpr nlexprBoolAnd(_,_) -->
| [`boolOr(left, right)`](../../tests/BooleanGates.lean#L15) | Inclusive disjunction. Both operands must be Boolean. | Rule | <!-- nlexpr nlexprBoolOr(_,_) -->
| [`boolNot(left)`](../../tests/BooleanGates.lean#L13) | Negate a Boolean. Numeric operands fail. | After | <!-- nlexpr nlexprBoolNot(_) -->
| [`andThen(a, orElse(b, n - 1 == 3))`](../../tests/SourceFormCoverage.lean#L567) | Skip the second test after false. Both tests need Bool. | After | <!-- nlexpr nlexprAndThen(_,_) -->
| [`orElse(b, n - 1 == 3)`](../../tests/SourceFormCoverage.lean#L567) | Skip the second test after true. Both tests need Bool. | After | <!-- nlexpr nlexprOrElse(_,_) -->
| [`boolXor(left, right)`](../../tests/BooleanGates.lean#L16) | Exclusive disjunction. Both operands must be Boolean. | Rule | <!-- nlexpr nlexprBoolXor(_,_) -->
| [`<`](../../tests/SourceFunctions.lean#L9) | Strictly less. Only unsigned operands. | Rule | <!-- nlorder nlorder< -->
| [`<=`](../../tests/UIntOrder.lean#L18) | At most. Only unsigned operands. | After | <!-- nlorder nlorder<= -->
| [`>`](../../tests/UIntOrder.lean#L24) | Strictly greater. Only unsigned operands. | Rule | <!-- nlorder nlorder> -->
| [`>=`](../../tests/UIntOrder.lean#L30) | At least. Only unsigned operands. | After | <!-- nlorder nlorder>= -->
| [`a < b`](../../tests/SourceFunctions.lean#L9) | Compare two unsigned values. Field order is undefined here. | After | <!-- nlexpr nlexpr___ -->
| [`eq != sub`](../../tests/AssertBeforeSubtract.lean#L49) | Test inequality. Both operands follow the equality rules. | Rule | <!-- nlexpr infixInequality -->
| [`n == 0`](../../tests/SourceFormCoverage.lean#L568) | Test equality. Byte lengths must agree. Group nested comparisons with parentheses. | Rule | <!-- nlexpr infixEquality -->
| [`ite(b, 1, n - 1)`](../../tests/SourceFormCoverage.lean#L566) | Evaluate the selected arm. Arms need a common type. | After | <!-- nlexpr nlexprIte(_,_,_) -->
| [`select(pick, y, userId)`](../../tests/AddressTypeForms.lean#L27) | Choose between evaluated values. A failure in either arm stops the call. | Rule | <!-- nlexpr nlexprSelect(_,_,_) -->
| [`if enabled then 7 else 9`](../../tests/NamedProofUnit.lean#L34) | In a witness circuit, evaluate one branch under a Boolean guard. In an entry expression use `ite(enabled, 7, 9)`. | After | <!-- nlexpr nlexprIf_Then_Else_ -->

## Assertions and disclosure

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`assert(pick, "pick must hold", me)`](../../tests/AddressTypeForms.lean#L25) | Require a Boolean before evaluating the body. False stops the call. | Rule | <!-- nlexpr nlexprAssert(_,_,_) -->
| [`assert(first, "outer tuple denied")`](../../tests/NamedProofUnit.lean#L62) | Check a Boolean in witness code. False stops the computation. | After | <!-- nlexpr nlexprAssert(_,_) -->
| [`disclose(a)`](../../tests/AggregateState.lean#L26) | Mark a release for disclosure review. The operand must still type-check. | Rule | <!-- nlexpr nlexprDisclose(_) -->
| [`assumeFreshOpening(persistentCommitFab( scalarFabCommitEnvironment, flagType, flagOpening, [flag]))`](../../tests/BoundedFabHashCommit.lean#L78) | Release a commitment under a freshness assumption. Use a direct, single-use private opening. | No | <!-- nlexpr nlexprAssumeFreshOpening(_) -->
