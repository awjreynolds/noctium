# Write, check and run a Noctium contract

Follow this guide from a clean checkout to a checked contract, then to a
private one-time claim on a local development network. It describes Noctium
0.1.0 with Lean 4.35.0.

1. [Build the compiler and check a contract](#build-the-compiler)
2. [Learn the contract language](language.md)
3. [Read the diagnostics](diagnostics.md)
4. [Prove a property of one operation](proofs.md)
5. [Run a private claim on a local network](local-claim.md)
6. [Try a proof exercise](exercises/README.md)

Each page says which commands its author ran. The
[guide test](../../tests/test_guide_examples.py) compiles every Lean example
in these pages and compares each rejection quoted on the diagnostics page with
the compiler's output.

## Build the compiler

Install Git and [elan](https://github.com/leanprover/elan#installation). Elan
selects the Lean version in `lean-toolchain`.

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
lake build
lake exe noctium check examples/BoundedScalars.lean
lake exe noctium compile examples/BoundedScalars.lean --output build/bounded
```

`check` elaborates the file and validates it for the selected target. It
prints this line and exits 0:

```text
checked 1 circuit(s), 1 contract(s); target midnight-ledger-9 (source-baseline-unqualified)
```

`compile` does the same work and writes four files: `boundedRelation.zkir`,
`BoundedScalars.apply.zkir`, `BoundedScalars.apply.impact.json` and
`noctium.json`. The output directory must be new or empty.

Test the exit status in scripts. A failing `check` can print a `checked …`
line for the circuits it accepted before the error. Lean diagnostics go to
standard output and command-line errors go to standard error.

Compile only Lean source you trust. Importing a Lean module can run its
elaboration code.

## Choose a profile

A profile pins the ledger, the circuit format and the native components.
`lake exe noctium profiles` lists the two selectable profiles.

| Profile | Manifest | Circuit format | Status |
| --- | --- | --- | --- |
| `midnight-ledger-9` (default) | [profiles/midnight-ledger-9.json](../../profiles/midnight-ledger-9.json) | ZKIR 3.2.0 | `source-baseline-unqualified` |
| `midnight-ledger-9-zkir-3.2.1` | [profiles/midnight-ledger-9-zkir-3.2.1-target.json](../../profiles/midnight-ledger-9-zkir-3.2.1-target.json) | ZKIR 3.2.1 | `selected-native-subset-qualified` |

Both pin ledger 9.1.0.1, circuits 7.3.0, zkStdlib 2.4.0, proof server 9.0.0
and on-chain runtime 4.0.1. The status names are narrow. "Qualified" covers
the [tested 3.2.1 subset](../development/zkir-3.2.1-integrated.md), and
"unqualified" makes no claim for the profile as a whole.

```sh
lake exe noctium check examples/BoundedScalars.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json
```

Select the file ending in `-target.json`. The file
`profiles/midnight-ledger-9-zkir-3.2.1.json` records an earlier experiment and
the compiler rejects it as a target. A source file can
[require a profile](language.md#versions-and-targets).

## Choose outputs

`--emit` selects a role and repeats. Without it, a contract compiles to its
ledger and standalone relations.

| Role | Files | Purpose |
| --- | --- | --- |
| `ledger` | `Contract.entry.zkir`, `Contract.entry.impact.json` | The circuit and ledger plan for a contract call |
| `standalone` | `circuit.zkir` | The relation without ledger effects |
| `witness` | `.witness.json`, `.witness.control.json` | Host callbacks and private state |
| `control` | `.control.json` | Host-only control |
| `specialization` | `.specialization.json` | Generic instances |
| `observations` | `.observations.json` | Declared observations |

A contract whose entrypoint calls a host witness needs both roles:

```sh
lake exe noctium compile examples/PrivateStateCounter.lean \
  --emit ledger --emit witness --output build/counter
```

`--bindings rust` or `--bindings typescript` adds typed host modules.
`compile` never creates keys. Its output is
[not a deployable bundle](../development/portable-artifacts.md#artifact-stages).

`Native` inputs are canonical decimal strings below the field modulus.
Unsigned inputs are decimal strings within the declared range. Public
`Bytes32` inputs occupy two bounded field chunks. The exact rules are in
[unsigned scalars](../development/native-unsigned-scalars.md),
[public Bytes32](../development/public-bytes32.md) and
[composite values](../development/composite-values.md).

## What each stage establishes

| Stage | What success tells you |
| --- | --- |
| `noctium check` | The source type-checks, follows the disclosure rules and fits the target |
| `noctium compile` | The emitted circuit and plan passed the compiler's own validators |
| `noctium proof check` | A Lean theorem has the exact statement required for one source operation |
| Zero-knowledge proof | One invocation satisfies one compiled circuit |
| Finalized local transaction | One development network accepted one call |

One stage never stands in for another. Read
[what is proved and what is trusted](../designs/architecture.md#assurance-boundaries)
before relying on a contract.

## Unsupported and unverified

- **Preview network.** No Noctium claim has been deployed on Preview. The
  [Preview harness](../../scripts/preview/README.md) needs a funded wallet, and
  using one awaits an owner decision.
- **Production.** No profile, contract or SDK here is approved for production
  use or real funds.
- **Whole-compiler correctness.** Lean proofs cover named passes and named
  operations. A contract that compiles has no preservation theorem by default.
- **Compact.** Noctium does not read Compact source or use its compiler or
  runtime, so there is no adapter to configure. Compact is a
  [comparison reference](../compatibility/comparison.md). Most compared
  features are still marked unverified, and this guide claims no parity.
- **ZKIR 3.3.0.** The
  [continuation profile](../../profiles/midnight-ledger-9-zkir-continuation-3.3.0-target.json)
  is local and unqualified. `noctium profiles` omits it.

The [language page](language.md#capabilities-and-evidence) links each language
area to its evidence. The [roadmap](../ROADMAP.md) lists open work.
