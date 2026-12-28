# One order for the divisions and the compiler plan

Written on 28 December 2026. The parts are in [the design](source-file-size.md) and [its list](source-file-parts.md).

Steps A, W, S and B are those of `compiler-core-plan.md` on `codex/night-200`, commit `210370a06`. Everything starts at the full batch 23 join. A row starts when the rows it names are merged.

| # | Work | Who | After | Files it owns |
| --- | --- | --- | --- | --- |
| 1 | A0: comparison script, missing fixtures | 203 | join | `tests/`, `scripts/` |
| 2 | Reserved names, no silent default | 206 | join | `Impact` 3074–3093, `IR` 2517–2531, `Compiler` 815–833 |
| 3 | Import check, guard builders and Quote files, and **A0a**: the printers leave `Compiler` | 205 | 1, 2 for A0a. The rest at the join | `Compiler` 1–1090, 1220, 1229–1447, `Impact` 1537–1667, `Core` imports |
| 4 | Rust series: `control` after 180, `client` and `proof` after 191, the others at once | 2 workers | join | `runtime/src` |
| 5 | **Divide `IR`, then `Impact`** | 202 | 1, 2, 3 and Night 199 | `IR`, `Impact` |
| 6 | **Clean ends** of `Core`, `Helpers`. `Witness/Semantics` divided by Night 233 | 202 | 1, 3, 180, 189 | those two |
| 7 | W: the witness split | 203 | 3 | `Witness`, its callers in `Core` and `Authoring` |
| 8 | B1: row type, printer, reader | 204 | 1 | `Row`, `NativeRelationJson` |
| 9 | S: public interface of `Semantics`. **`Semantics.lean` divides in the same step** | 204 | Nights 196-plan, 197, 198 | `Semantics`, the proofs that open its names |
| 10 | A0b, then A0c | 203 | 7. A0c also after 6 | `Compiler` 1091–1227, 1448–1513, declarations of `Core` |
| 11 | A1, A2, A3, A4a, A4b, one after the other | 203 | 10 | `Compiler` 1515–1769, `Compile` |
| 12 | One list of guarded effects | 207 | 5, 6, 9 | `IR`, `Impact`, `Semantics`, `Core`, up to 127 proof files |
| 13 | B2 | 204 | 8, 9, 12 | the row readers in `proofs/` |
| 14 | Steps 3 to 5 of the source-to-circuit plan | | 11, 13 | `proofs/` to the library |
| 15 | Decision on the `Reuse` proofs, see below | Adam | 14 | |
| 16 | **Divide `Zkir`, `NativeProducer` and `RangeDedup`** | 202 | 15, Night 199 | those three |
| 17 | B3, B4, B5, B6 | 204 | 16 | `Backend/`, the scalar proofs |
| 18 | `Core` and `Authoring` by the surface tree | 208 | 12 | `Core`, `Authoring` |

- **Nobody divides `Compiler.lean` 1091–1227, 1448–1513 and 1515–1769**, except that `artifactName` (1220) moves with the printers. Steps A0b to A3 rewrite or empty them.
- **Side by side:** rows 1, 2 and 4, then 5, 6, 7 and 8. Row 11 is the long one, about 6 nights by the plan's estimate. Rows 9, 12 and 13 can run beside it.
- **Rows 6 and 7 both touch `Core.lean`** in different places: row 6 takes lines before 842 and after 9226. Merge row 6 first, it is a move.
- **Row 12 stands between S and B2**, because all three edit the same proofs. `Compiler.lean` names `effectGuards` once, so row 12 does not wait for A.
- **`Zkir` waits until just before B3.** Step 5 and Night 199 still use its names, and the decision in row 15 settles what happens to the 37 files that open them.
- **Row 18:** Adam decided for the surface tree. So nobody divides the middle of `Core` and `Authoring` before Night 208's design.
- **Three renewals of evidence**, because each Lean change alters the compiler digest: after rows 11 and 12 together, after row 14, after row 17.

**Every division commit:** one old file, only moves, visibility and imports. Theorem names stay. The script of A0 shows byte-identical files. Library, proofs and tests build with the same axiom report. The size list goes down. A part that is still over the limit is named in `divided-files.json`. A branch that made a listed file larger writes its new size by hand in the join commit.

## How `open_lowering` goes

[`open_lowering`](../../Noctium/Verification/ReuseAccess.lean) builds private names from the fixed module name `Noctium.Backend.Zkir`, so it breaks when that file is divided. By Night 200's count, 34 library files open 72 names with it. Three tests use it too. All 37 belong to the `Reuse` family.

**An import rule alone is not enough.** Lean passes imports on: whoever imports `Zkir` also sees the public names of every module below it. So the helpers also need a namespace of their own, and the rule must watch that name. The row 16 commit does this:

1. The helpers that lose `private` move to the namespace `Noctium.Backend.Zkir.Internal`. Names that are public today do not change.
2. In the 37 files, `open_lowering a b` becomes `open Noctium.Backend.Zkir.Internal (a b)`. The list of names stays, so each file still says what it uses.
3. The macro `open_lowering` is deleted. Its helper `openPrivate` stays while `HelperSource` and `HelperTarget` use it.
4. Night 205's check gets one rule with two parts. Only `Backend/Zkir.lean`, the parts themselves and the named `Reuse` files may import `Noctium.Backend.Zkir.*`, and only they may write `Zkir.Internal`. The list may only shrink.

Tests for the rule: a new file that imports a part, a new file that writes the namespace, and a listed file that no longer uses it must each fail. *Risk:* `ReuseLowering` lists the cases of `lowerOpaqueBytes.mutual_induct` by number. The mutual block must move whole and in its present order. Not tried in Lean.

Lean's module system (`module`, `public import`) could hide the parts for real. No file uses it today, so that is a separate change.

## What depends on the `Reuse` proofs

A finding, not a recommendation. The family is 54 library files (21,186 lines) and 10 tests (1,428 lines). I searched for its module names, for file paths and for its 1,156 public names in every tracked text file.

| Kind | Depends on it? |
| --- | --- |
| Capability rows, `native-220`, compositions | No row cites it |
| Core promises, review pack, registered theorems, axiom lists | No |
| Certificates, whole-call check, compiler modules | No |
| Library proofs outside the family | Two use only the macro helper in `ReuseAccess` (35 lines): `HelperSource`, and `HelperTarget` through it |
| Tests outside the family | One: `tests/UIntOrder.lean` runs the emitted order comparisons in the evaluator of `ReuseEvaluator` |
| Pages | Three name its files: [assurance.md](../development/assurance.md) (4 theorems, and one open point), [zkir-optimization-readiness.md](../development/zkir-optimization-readiness.md) (a whole section), [zkir-missing-overloads.md](../development/zkir-missing-overloads.md) (work notes). `big-bang-14-handoff.md` states its result without a file name |
| Scripts and CI | `check-reuse-theorems.sh` and `replay-reuse-evaluator.sh`, each a step in `ci.yml`. `check-module-lists.py`, `test_compositions.py` and `test_receipt_selection.py` name them |
| Rust | `runtime/tests/reuse_evaluator.rs` and its entry in `runtime-suites.json` |
| Old record | `tests/deployment57-public/deployment.json` lists the hashes of the 54 files at that time. It describes an old commit and stays |

So claims and test evidence depend on it, but no other proof does.

**What deletion would lose**

1. *The only theorem about the row cache.* The default lowering reuses a row when it needs the same value again. `entrypoint_unshared` says that the shipped rows accept the same inputs, and show the same transcript and returned values, as a build without reuse. It covers every accepted ledger call that passes a scope check, for an evaluator that meets two laws. The whole-call check needs no such theorem, but covers class C only. Outside class C nothing would replace it.
2. *Facts about bytes.* Every byte leaf of a validated expression is below 256, and packed bytes keep their value and length.
3. *A comparison with Midnight's executor.* 2,000 generated programs run in a Lean evaluator of 29 row operations and in the pinned executor, and must agree row by row. This part does not need the reuse theorems: the evaluator is about 280 of the 491 lines of `ReuseEvaluator.lean`, on the value types of `ReuseSemantics.lean` (276 lines). It could be kept, and `UIntOrder` with it.
4. *An answer to issue #97*, which lists common subexpressions and byte packing among its deliverables.

**What deletion would not lose or gain.** No emitted byte changes. The 104 names that cross between the parts of `Zkir` stay, because the lowering itself needs them.

| | Keep and divide around it | Delete, but keep the evaluator |
| --- | --- | --- |
| Work at row 16 | 37 files change their `open` line, a list of 37 exceptions | No exceptions. Move about 560 lines, repair the pages, scripts and tests above |
| Later | Each step of B3 to B6 repairs these proofs. Night 200 sees 10 files that could leave this route and 24 that must stay | Nothing |
| Library | 21,186 lines stay | About 20,600 lines go |
| Other routes to private names | `open_composite` (20 names), `open_source` and `open_native_meaning` stay | They go too: only this family uses them |
