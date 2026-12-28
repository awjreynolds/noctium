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
| 6 | **Clean ends** of `Core`, `Helpers`, `Witness/Semantics` | 202 | 1, 3, 180, 189 | those three |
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
- **`Zkir` waits until just before B3.** Step 5 and Night 199 still use its names, and the decision in row 15 can remove 37 of the files that open them.
- **Row 18:** Adam decided for the surface tree. So nobody divides the middle of `Core` and `Authoring` before Night 208's design.
- **Three renewals of evidence**, because each Lean change alters the compiler digest: after rows 11 and 12 together, after row 14, after row 17.

**Every division commit:** one old file, only moves, visibility and imports. Theorem names stay. The script of A0 shows byte-identical files. Library, proofs and tests build with the same axiom report. The size list goes down. A part that is still over the limit is named in `divided-files.json`. A branch that made a listed file larger writes its new size by hand in the join commit.

## Does anything need the `Reuse` proofs?

No proof and no compiler module does. The family has 54 files with 21,186 lines. Outside it, one library file (`HelperSource`) imports only the macro file, and 11 tests import theorems. Two proof scripts, `ci.yml`, a Rust test and [assurance.md](../development/assurance.md) cite it. It shows that the row cache of the lowering changes nothing. The whole-call check makes that unnecessary, but only for contracts of class C.

*Recommendation:* keep it until step 5 is merged and the check covers the shipped contracts. Then delete it with its claims, before `Zkir` is divided. Deleting it earlier removes a proved statement with nothing in its place. If Adam keeps it, the division costs about one night more, and its files import the internal parts.
