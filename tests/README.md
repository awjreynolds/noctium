# Tests

Run one Lean test with `python3 scripts/check-unrun-lean.py tests/StructuredCells.lean`, and one Python test with `python3 -B tests/test_reader_pages.py`. Build the compiler first with `lake build`. The runner checks the expected errors and warnings for each Lean test. Tests may import anything in the repository.

| Subject | Files |
| --- | --- |
| Contracts, refusals and small theorems | `*.lean` |
| Scripts, records and pages | `*.py`, `*.txt`, `*.json` |
| The command line, and programs that compare compiled output | `*.sh`, `*.mjs`, `*.ts` |
| 1. Elaborate | `modules/`, `helpers/`, `generics/`, `composite-types/`, `composite-values/` |
| 2. Validate and disclose | `disclosure/`, `component-disclosure/` |
| 2 to 8. The compile function | `compiler-core/` |
| 5 to 7. Circuit | `scalars/`, `boundaries/`, `zkir321/` |
| [Random contracts](../docs/designs/random-contracts.md) | `RandomContracts/`, `random-contracts/` |
| Comparison with Compact | `compact/` |
| `noctium test` projects | [Package reuse](../docs/guide/proof.md#use-a-rule-in-a-second-project) with `bash tests/package-reuse.sh` after building `noctium` and `noctium-replay`, `ReplayArguments/`, `ReplayCollections/`, `ReplayPrivate/`, `PairVault/`, `CompactVault/`, `DishonestProver/`, `LocalnetToken/`, `LocalnetWitness/` |
| Typed argument kinds, called by `project-dishonest.py` | `ReplayKinds/` |
| One contract against [its rules](../examples/README.md#the-rules-of-eitherkey), with cheats that must fail | `EitherKey/`, `EitherKeyBlind/` |
| Check read plans and the parcel counter proof | `SlotTrace/` |
| Two wrong contracts against the [rules of the two-code release](../examples/TwoPersonBlind/CLAIM.md) | `TwoPerson/` |
| Theorem checks | [`proof-corpus/`](proof-corpus/README.md), [`operation-policy/`](operation-policy/README.md), [`operation-sequences/`](operation-sequences/README.md) |
| Exercises and guide examples | [`exercises/`](exercises/README.md), `guide-cases/`, `CellSwitch/`, `CellGate/`, [`CellUnsubscribe/`](CellUnsubscribe/Proof.lean) for a false write and an unchanged second flag, plus `CellLimits/` and `CellRefusals/` for what [`prove_cell_call`](../docs/guide/proof.md) does not find or refuses |
| Deployed contracts | `layout-migration/`, `staged-layouts/`, `verifier-maintenance/`, `live-outcomes/`, `deployment57-public/` |
| Paused hosts | `device/` |
| Saved inputs that several tests read | `fixtures/` |
