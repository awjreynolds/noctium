# Size of a source file

Measured on 28 December 2026 at `2f8b76694`. `Backend/Impact.lean` and `Backend/NativeProducer.lean` are divided since then. The guard exists: rule `oversized-file` in [the code rules](../development/code-rules.md#size-of-a-source-file).

## The limit: 50,000 bytes

An agent must be able to load a whole file in one read and still have room to think. The Read tool of Claude Code returns at most 25,000 tokens per call. Our lines are long and uneven (37 bytes on average in Rust, 50 in Lean, 59 in `Core.lean`), so a line limit would measure the wrong thing.

| | Files | Median | 95 % | 99 % | Largest |
| --- | --- | --- | --- | --- | --- |
| Lean | 2,085 | 5 KB | 30 KB | 78 KB | 578 KB, 149,000 tokens |
| Rust | 680 | 7 KB | 33 KB | 160 KB | 400 KB, 83,000 tokens |
| Python | 572 | 7 KB | 31 KB | 63 KB | 104 KB, 24,000 tokens |
| Shell | 137 | 2 KB | 11 KB | 35 KB | 54 KB |

Tokens are counted with OpenAI's `o200k_base`, because no Claude tokenizer runs offline. It gives 3.1 to 5.1 bytes per token on our large files, so 50,000 bytes are 10,000 to 16,000 tokens. Line numbers add about three tokens per line. A tokenizer that needs a quarter more still fits one read. At 64,000 bytes the densest proofs would not.

79 files are over the limit. They hold 8.9 MB. Files that already pass are not meant to grow: 95 % are under 33 KB, and the parts below are mostly 5 to 30 KB.

**Exceptions.** Compiler output, known by its whole first line, and data files have no limit. Nothing else is exempt. Four single definitions are larger than the limit, so no move of text can cut them:

| Definition | Size | What would cut it |
| --- | --- | --- |
| `lowerExpr`, `Authoring.lean` 1707–3315 | 96 KB | One function per form group that takes the recursive call as an argument |
| `execute_next`, `lib.rs` 8239–10069 | 81 KB | One method per instruction family |
| `elabContract`, `Core.lean` 8232–9099 | 58 KB | State, entry and output phases that pass one record |
| The mutual block of `lowerTerm`, now `Helpers/TermLowering.lean` | 54 KB | As `lowerExpr` |


## No tight coupling

Many small files that all reach into each other are no better than one large file. A cut must therefore pass three tests:

1. Imports between the parts go in one direction.
2. A part exposes at most 10 names that are private today. Ten is my choice: a list that a reader can hold.
3. The part has one subject, and its helpers stay private.

**My first plan failed them.** It had 32 parts for `Core.lean` and 28 for `lib.rs`. It would have made 775 private Lean names public, and 27 of the 28 parts of `lib.rs` would have imported each other in circles. For this version a script moved helpers to their users and joined parts, to find the fewest exposed names below the size limit. Counts are text searches, so single numbers can be off by a few.

| File | Private names | Exposed: first plan → best found | Verdict |
| --- | --- | --- | --- |
| `Backend/Impact.lean`, 187 KB | 146 | 71 → **15**, no circle | Divided: 11 files, at most 8 names from one part |
| `Backend/NativeProducer.lean`, 82 KB | 38 | 16 → **7**, no circle | Divided: 6 files, at most 5 names from one part |
| `IR.lean`, 183 KB | 40 | 17 → 9 → **3**, no circle | Divided: 14 parts and the root, see [its page](../../Noctium/IR/README.md) |
| `Modules.lean`, 110 KB | 79 | 22 → **32**, no circle | Divided: 10 internal parts and the root, see [its page](../../Noctium/Modules/README.md). More names, but each part has one concept |
| `Frontend/Core.lean`, 578 KB | 318 | 207 → 149 | `Syntax` and `Commands` leave now (7 names). The rest by effect family, later |
| `Witness/Semantics.lean`, 339 KB | 242 | 127 → 105 | Divided by subject into 26 parts with 130 internal names. [The table](source-file-parts.md) |
| `Helpers.lean`, 267 KB | 195 | 102 → 80 | Divided by concept, 18 parts, see [the list](source-file-parts.md) |
| `Authoring.lean`, 271 KB | 147 | 122 → 101 | Wait |
| `Backend/Zkir.lean`, 293 KB | 177 | 129 → 104 | Divide before step B3, as internal modules. See below |
| `Compiler.lean`, 106 KB | | 21 | The printers leave as step A0a, 3 parts, by Night 205 |
| `lib.rs`, `control.rs`, `localnet.rs`, `proof.rs`, `native_ffi.rs` | | circles in mine | See the three Rust designs, not repeated here |
| `aggregates.rs`, 122 KB, and two test files | | 17, 56, 50 | Wait |

**Rust.** The designs `split-runtime-lib.md`, `split-runtime-control.md` and `split-runtime-net.md` in the night folder give the modules, their graphs and what each exposes. They replace the Rust cuts of my first plan. The limit, the guard and the order here apply to them. One module, `preparation/advance`, starts at 81 KB, so its commit names it in `divided-files.json`.

**`Zkir.lean`.** It cannot pass the second test: 104 private names cross. The `Reuse` proofs open 72 of its names already. It is divided all the same, because steps B3 and B4 are easier on small files. So its parts are **internal**: their helpers live in the namespace `Zkir.Internal`, and a rule names the files that may import or name them. `Zkir` itself offers `lowerCircuit`, `lowerPrunedEntrypoint`, `lowerEntrypoint`, `Rewrites` and the theorems about them. [`open_lowering` goes](source-file-order.md#how-open_lowering-goes). The parts, each importing only parts before it: LowerState 1 KB · JsonRows 6 · Steps 16 · ScalarsAndCurves 46 · Bytes 38 · ForeignValues 15 · Expressions 49 · HashFieldCapacity 27 · ExpressionCapacity 49 · Entrypoint 46. JsonRows holds all of the about 120 lines that steps B3 and B4 delete. The type `LowerState` and the monad `LowerM` must lie below it in a file of their own, otherwise JsonRows and Steps form a circle.

## The graph of the good cuts

[The list of parts](source-file-parts.md) gives the lines. An arrow means "imports". Everything not named under "exposes" stays private.

```mermaid
flowchart LR
  subgraph IR
    HashLayout --> Expression
    LedgerValue --> Expression
    Circuit --> Expression
    Effect --> LedgerValue
    Contract --> Circuit & Effect
    ExpressionValidation --> HashLayout & ValidationBasis
    LedgerValidation --> ExpressionValidation & LedgerValue
    CircuitValidation --> Circuit & ExpressionValidation
    ConstructorValidation --> Contract & LedgerValidation
    EffectValidation --> Contract & LedgerValidation
    ReturnValidation --> Contract & ExpressionValidation
    EntrypointValidation --> CircuitValidation & EffectValidation & ReturnValidation
    IR.lean --> ConstructorValidation & EntrypointValidation
  end
  subgraph Impact
    Plan --> FieldGroups
    Validation & RootNesting & PublicInputs & StoredValues & EvaluatedJson --> Plan
    AppendEffect --> StoredValues
    GuardedEffects --> AppendEffect
    EffectBoundaries --> GuardedEffects
    Impact.lean --> EffectBoundaries & PublicInputs & Validation & RootNesting
  end
  subgraph NativeProducer
    Facts --> Fields
    Instruction & InputSeeding --> Facts
    OutputDefinitions --> Instruction
    NativeProducer.lean --> InputSeeding & OutputDefinitions
  end
```

The picture leaves out an arrow when a longer path exists.

| Part | Size | Private names it exposes | To change it, read |
| --- | --- | --- | --- |
| IR, 14 parts | 2 to 30 KB | `validateStateScalar`, `validateCellOrKeyScalar`, `Constructor.validate` | the part and the types it names |
| Impact `FieldGroups` | 27 KB | `alignedByteChunkCount`, `alignedByteChunkWidth`, `ledgerFieldPayloads` | |
| Impact `Plan` | 7 KB | `nativeRead`, `exceptBindOk` | |
| Impact `Validation` · `RootNesting` | 11 · 13 KB | `Plan.validate_guardConstraints_success` · `Plan.nestRoot_checked` | |
| Impact `StoredValues` | 9 KB | `refLedgerFieldExpr`, `nativeAligned`, `pushKey`, `storageWriteValue`, `storageReadValue`, `nativePathKeys`, `recordSchemaForFields`, `listHeadParts` | |
| Impact `PublicInputs` · `AppendEffect` · `GuardedEffects` · `EffectBoundaries` · `EvaluatedJson` | 14 · 37 · 31 · 7 · 12 KB | none | |
| `Impact.lean`, the whole entry | 18 KB | none | |
| NativeProducer `Fields` | 3 KB | `fields`, `nativeType` | |
| NativeProducer `Facts` | 6 KB | `isForeignType`, `byteLength?`, `requireNative`, `requireForeignValid`, `ensureGraphBudget` | |
| NativeProducer `Instruction` · `InputSeeding` · `OutputDefinitions` | 38 · 12 · 11 KB | none | |
| `NativeProducer.lean`, the whole relation | 12 KB | none | |

`AppendEffect`, `GuardedEffects` and `Instruction` each hold one definition of 19 to 28 KB and the helpers that only it uses. A cut between them would make 6 to 30 helpers public for a single user, so they stay together.

"Read" is the part and the signatures of the names it uses. It is counted for `IR` only. **Before, an agent loads 183 KB. After the first plan, on average 42 KB**, weighted by code. The 14 parts of `IR` are smaller than the 7 of that plan. For `Core.lean` the two clean ends bring the average only from 578 to 453 KB, which shows that moves are not enough there. These numbers do not cover a change of an exposed name: then all its users must be read.

The 3 names of `IR` get the prefix `Noctium.IR.`, because authors open `Noctium`. A name that loses `private` is part of the interface from then on and needs a reason in the commit.

## What the entangled files need

- **`Core.lean`.** `elaborateEffect` calls about 45 helpers of all effect families, and each needs the entry state. Give each family (collections, coins, tokens, events, Merkle trees) one function that receives the statement and says whether it is its own. Then a family exposes one name. About half of the exposed names have a single user today and would become private. Night 208 designs the surface tree that Adam decided for. It should give each family this one entry point.
- **`Witness/Semantics/`.** The proofs unfold helpers of `Machine`, `RuntimeValues` and `HostBoundary`. One lemma for each machine operation would let most of the 130 internal names become private again.
- **`Authoring.lean`, `Helpers/TermLowering.lean`.** One large recursion uses every coercion helper. First group the helpers behind a small record of operations.
- **`execute_next` in Rust.** One function per instruction family, as stage 2 of the `lib.rs` design says.

Each is a design change with its own review. It keeps the output byte-identical too.

## Direction between areas

Night 205 builds this check, with the rules of `lean-coupling-map.md`. New modules need a place in it when they arrive: `Compile` belongs to the compiler, `Row` to the backend. **The whole-call check must lie below `Compile`.** Step 5 lets `compile` use it, and a compiler that imports `Noctium/Verification/` breaks the rule.

## What makes a move hard

Private names are tied to a module, mutual blocks move whole, Rust test paths change, and 83 files name one of the 16 largest files. **Every Lean move makes the evidence stale although the output is the same**, so do them in one batch. [The page of parts](source-file-parts.md#what-makes-a-move-hard) lists what to update.

## Build time

A change inside one part compiles that part and the files that import it, so a leaf such as `Lowering` gains most and `Term` gains nothing. Rust has one crate, so its build time hardly changes. Measure a clean `lake build Noctium` and the build after a change in `Lowering`, before and after, on the same idle machine.

## Order

[One order](source-file-order.md) puts the divisions together with steps A0 to A4b and B1 to B6 of the compiler plan. The page also answers whether anything needs the `Reuse` proofs.

## How an agent finds its way

Each divided directory gets a `README.md` with one line per part: its subject, what it exposes and what it imports. [The code map](code-map.md) links to it. The commit that divides a file writes it. A check should then require that every file is listed.

**EGM bootstrap: not for this.** Its unit is the directory, and `Noctium/Verification` is one directory with 421 files. Nothing checks its prose against the code later, while in Lean the signature and the theorem are checked. It costs about 210 agents for `Noctium` and `runtime/src`, and needs Adam's approval above 15 directories. It may help where types say little, such as files, keys and network. Try it on `runtime/src/client` when that has settled, and extend it only if an agent answers better with it.
