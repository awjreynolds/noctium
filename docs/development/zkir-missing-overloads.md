# ZKIR forms without a source operation

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This note prepares the five `missing` rows and two deprecated operations of the [overload table](../compatibility/zkir-overloads.md) for a later change. Nothing here is implemented. The affected proof files were found by search, not by a trial build.

## Recommendation

| Form | Named replacement | Rows, direct and replaced | Recommendation for G1 |
| --- | --- | ---: | --- |
| `mul` on `Scalar<Jubjub>` | none | 599 | Implement. |
| `add` on `Scalar<Jubjub>` | `encode`, `add`, `jubjub_scalar_from_native` | 506, 1228 | Accept the replacement. Implement it with `mul`, because the same files change. |
| `neg` on `Scalar<Jubjub>` | `encode`, `neg`, `add`, `jubjub_scalar_from_native` | 596, 879 | As for `add`. |
| `cond_select` on `Point<Jubjub>` | `into_coordinates`, `cond_select`, `from_coordinates` | 15, 20 | Accept the replacement and record the row as `redundant` after the test below. |
| `cond_select` on `Scalar<Jubjub>` | `encode`, `cond_select`, `jubjub_scalar_from_native` | 328, 1229 | As for the point. |
| `div_mod_power_of_two` | `private_input`, `constrain_bits`, `mul`, `add`, `constrain_eq` | 149, 70 | Accept the replacement for values below 2^254. Do not implement a deprecated operation. |
| `reconstitute_field` | `constrain_bits`, `mul`, `add` | 151, 69 | Accept the replacement for bounded parts. Do not implement. |

The row counts come from the ZKIR 3.2.1 cost model and have not been measured on ZKIR 4. They are for one-operation relations, including their inputs. For the five Jubjub forms except `mul`, a relation that computes both versions and compares them executed for these values: scalar sums below, at and above the order, the negations of 0, 1 and order - 1, and both conditions with the identity point and a zero scalar.

## Scalar multiplication, addition and negation

Two 252-bit scalars have a product that does not fit the Native field, so `mul` cannot use a Native product and a reduction. `inv` already accepts a Jubjub scalar, so a scalar division also becomes available with `mul`.

Add `jubjubScalarMul(a, b)`, `jubjubScalarAdd(a, b)` and `jubjubScalarNeg(a)`. Follow the existing `jubjubAdd` and `jubjubNeg` cases in each file:

| File | Edit |
| --- | --- |
| `Noctium/IR/Expression.lean`, `Noctium/IR/ExpressionValidation.lean` | Three `Expr` constructors and their `Expr.validate` cases, which require `caps.jubjub` |
| `Noctium/Semantics/Expression.lean` | `Expr.eval` cases that reduce modulo `Jubjub.scalarOrder`. The negation of zero is zero. |
| `Noctium/Frontend/Core.lean` | Syntax near line 409, the operand scan near line 1375 and `expression` near line 1948 |
| `Noctium/Authoring.lean` | Rendering near line 1059, the two traversals near lines 1190 and 1299, `lowerCurve` near line 3060 and the `CurveOp` term near line 3642 |
| `Noctium/Helpers/` | `CurveOp`, `operationName` and `signature` in `Program.lean`, `expressionUsesName` in `LoweredValues.lean`, `lowerTermCore` in `TermLowering.lean` |
| `Noctium/GuardedExpression.lean`, `Noctium/Disclosure.lean` | Structural cases that keep all operand origins |
| `Noctium/Compiler.lean`, `Noctium/NativeExpression.lean`, `Noctium/Backend/Impact/EvaluatedJson.lean` | JSON tags and expression names |
| `Noctium/Backend/Zkir/` | `checkConstants` in `Checks.lean`. In `lowerExpr` of `Expression.lean`, call `binary "mul"`, `binary "add"` or `unary "neg"` on the typed wires without an encoding. |
| `Noctium/Backend/NativeMeaning.lean` | `normalize` cases with the new terms `mul_jubjub_scalar`, `add_jubjub_scalar` and `neg_jubjub_scalar` |
| `Noctium/Backend/NativeProducer/Instruction.lean` | Scalar branches in `mul`, `add` and `neg` with maximum `Jubjub.scalarOrder - 1` and result type `jubjubScalar`. Refuse a mixed Native, scalar or point operand. |
| `runtime/src/expression.rs`, `runtime/src/expression/evaluate.rs`, `runtime/src/control/operations.rs`, `runtime/src/control/operations/` | `Expr` variants with serde tags, `evaluate` cases and the control operation signatures |

The separate term names matter. `ScalarTermMeaning.lean` reads `add`, `mul` and `neg` terms as Native arithmetic. A scalar operation under those names would get the wrong meaning.

Proof files affected:

- `Noctium/Verification/GenericStateExpressionScope.lean` names a case for each constructor and needs three.
- `Noctium/Verification/ReuseLowering.lean` lists the cases of `lowerOpaqueBytes.mutual_induct` by number. New `lowerExpr` arms shift those numbers, so the lists need a recount.
- `Noctium/Verification/ReuseEvaluator.lean` evaluates `add`, `mul` and `neg` for Native values, and `neg` for Bool. It needs scalar arms, or a relation with the new rows has no evaluation.
- `Noctium/Verification/GenericStateExpressionEnvironment.lean`, `ReuseFrame.lean`, `ReuseNarrow.lean` and `ReuseSites.lean` cover every expression with general tactics. Rebuild them first. They may need no edit.
- `proofs/ConfidentialTokenNativeLocate.lean` handles an unlisted constructor as not found. The theorem in `ConfidentialTokenNativeExpression.lean` should build unchanged. The token row parser admits only Native wires in the overloaded rows, so it refuses scalar arithmetic. Extend it only when a token circuit uses the new operations.

`NativeRelationJson.lean` needs no change. It decodes Native inputs only and has no instruction that makes a Jubjub scalar.

Tests:

- Lean: known answers for (order - 1) + 2 = 1, (order - 1)^2 = 1, -0 = 0 and a + (-a) = 0. Refuse Native and point operands in source. In `tests/NativeProducer.lean`, refuse each operation on mixed operand types.
- Compiler: add the three operations to the scalar relation of `tests/ZkirOverloads.lean`. The retained relation must then contain the three rows.
- Runtime: extend `runtime/tests/zkir_overloads.rs` with the accepted values and a changed result for each operation, and compare the prepared result with the source evaluation.
- Proof: `jubjub_scalar_constraints` in `runtime/tests/zkir_constraint_proofs.rs` already proves the three raw rows. Then change the row status to `tested`.

## Selection of Jubjub values

Readable helper bodies already select both types. `selectExpr` in `Noctium/Helpers/LoweredValues.lean` selects the coordinates of a point or the Native encoding of a scalar and rebuilds the value. Only a direct `select` in a circuit body is refused, by `Expr.validate` in `Noctium/IR/ExpressionValidation.lean`. No test in the overload table executes the helper form.

To accept the replacement:

1. Add a helper to `tests/ZkirOverloads.lean` that returns one of two points and one of two scalars.
2. Execute both conditions in `runtime/tests/zkir_overloads.rs`, including the identity point and a zero scalar. Refuse the other arm for each.
3. Record both rows as `redundant` with the operations in the table above.

This needs no compiler or proof edit. Optionally, give `Expr.validate` a message that names the helper form.

To emit the direct form instead, make these edits:

- Admit both types in the `select` case of `Expr.validate`. `lowerExpr`, `Expr.eval` and the selection term already treat the arms as typed values.
- In `cond_select` of `NativeProducer/Instruction.lean`, admit matching scalar or point arms. The maximum of a scalar result is `Jubjub.scalarOrder - 1`.
- Replace the refused Jubjub cases of `case select` in `GenericStateExpressionScope.lean` with the argument used for Native values. `ReuseEvaluator.lean` already selects between values of the same type.
- Leave `selectExpr` unchanged at first. A change there alters the relations and keys of existing helper circuits.

The change is worth it only when an application selects scalars in a large circuit.

## Bit splits

Upstream marks both operations as deprecated and names no replacement. [`bit_splits_agree_with_current_operations`](../../runtime/tests/zkir_overload_admission.rs) compares the replacement with both operations and refuses an oversized or changed part.

For a split at `n` bits, take a private quotient `q` and remainder `r`. Bound `r` to `n` bits and `q` to at most `254 - n` bits, and require `q * 2^n + r` to equal the value. The sum stays below 2^254, which is below the Native modulus, so the split is unique. For a value that is already bounded to `w` bits, a bound of `w - n` bits on `q` is enough. A 64-bit value then needs 22 rows.

The replacement differs in one case. `div_mod_power_of_two` splits every Native value, including those from 2^254 up to the modulus. The replacement refuses them. A full-range split would also need a comparison of the two parts with those of the largest field value.

For `reconstitute_field`, bound both parts in the same way and compute `q * 2^n + r`. The deprecated operation also accepts parts whose sum lies between 2^254 and the modulus.

A source helper is optional. Existing private witnesses with `UInt` types and one equality express the split. If a shared helper is wanted, write it as a library helper from those operations, so no compiler, producer or proof file changes. Test the largest admitted value, a remainder of exactly 2^n and a quotient one bit too wide.

If G1 requires a literal emission of deprecated operations, the producer needs new cases for both. `tests/NativeProducer.lean` currently checks that it refuses `div_mod_power_of_two`.
