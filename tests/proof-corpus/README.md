# Frozen theorem corpus

`corpus.json` lists nine theorems Noctium already proves, with their plain
meaning, limits, permitted axioms and pinned identity. It also lists
submissions which must fail. The proofs stay in `proofs/`.

```sh
NOCTIUM_PROOF_JOBS=2 python3 -B tests/proof-corpus/corpus.py claim
NOCTIUM_PROOF_JOBS=2 python3 -B tests/proof-corpus/corpus.py mint
NOCTIUM_PROOF_JOBS=2 python3 -B tests/proof-corpus/corpus.py escrow
python3 -B tests/test_operation_policy_candidates.py
```

The first three commands compile the sources into a new directory, export the
proofs and check them in an empty Lean kernel. The last runs without Lean.
Leave out the suite name to run all three.

## What the pins mean

- `propositionSha256` covers the theorem's type as Lean renders it.
- `modelSha256` covers the exported type and every definition it uses. It
  changes when someone weakens a definition and leaves the theorem text alone.
- `axioms` must match exactly.
- `CORPUS_SHA256` in `corpus.py` covers the whole file, including its wording.

Lean also compares each submitted proof with the frozen statement by kernel
definitional equality.

## Negative cases

| Kind | Expected rejection |
| --- | --- |
| Weakened conclusion | `wrong_statement` |
| Impossible premise | `wrong_statement` |
| Swapped theorem | `wrong_statement` |
| Extra axiom | `forbidden_axiom`, naming the axiom |
| `sorry` | `forbidden_axiom: sorryAx` |
| Redefined statement | `model_declaration_mismatch`, naming the definition |

Every negative compiles. A compile error or a different reason fails the check.

## Change a statement

A mismatch prints the expected and observed value. Review the new statement
and its definitions before editing a pin, then update `CORPUS_SHA256`. Keep
proof changes in a separate commit from statement changes. A toolchain or
`Noctium/` change can move a `modelSha256` without changing the meaning, and
still needs a review.

The corpus records no independent review. It covers these nine statements only.
