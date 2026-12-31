# Hand over the token for review

Fill in `Brief.json` with the purpose, actors, assets, privileges, privacy choices and risks. If you ran page 8, record the lock and the disposable network. Otherwise record circuit replacement as undecided and deployment as unrun.

For this exercise, replace the empty brief with these example answers after page 8. Use your own contact and choices for real reviews.

```json
{
  "purpose": "Demonstrate one claim per account",
  "actors": "Anyone chooses an account and payout",
  "assets": "100 test tokens with no value",
  "privilegedRoles": "None",
  "circuitReplacement": "Locked on a disposable development node",
  "privacy": "Public totals reveal part of the private split",
  "knownRisks": "Account numbers prove no ownership",
  "outOfScope": "Real funds and registry integration",
  "securityContact": "Local exercise author",
  "ruleDescriptions": {
    "Contract.payout": "A successful claim credits a fresh account with a positive payout and deducts exactly the same amount from the reserve.",
    "Contract.allClaims": "Across any finite history of claim calls from the initial state, total paid plus the remaining reserve equals 100.",
    "Contract.payoutCap": "Across the same histories, total paid never exceeds 100."
  }
}
```

Use the installed release. Review every brief field and every source file before marking the files public. Replace any real private inputs in tests with synthetic examples. The pack copies the named source bytes, including comments and literals. Add imported project modules by relative path after `Tests.lean`. Run once from `Faucet`.

```sh
noctium report . --pack Review --public Contract.lean Tests.lean
cd Review
noctium report . --check report.json
```

Expect `Verification report matches local evidence.` The check repeats compilation and tests with the same installed release. The line `pack files:` counts the files listed in the report, without `report.json` itself. The check compares the files with the saved report before it runs project code. It refuses any added, changed or missing file, and any link except the generated `.lake`. A match gives no audit or approval. A failed step ends the report with its output and writes no report. Lean runs the project files and their calls. A separate check replays those calls and counts the results. A third process reads theorem facts from the compiled files. The project still chooses its calls and reports its own source tests. Read four results separately.

- **Source rule.** Look for `Token.claim source rule proved: payout for Token.claim.policy`. The theorem line reads `Contract.payout (module Contract): registered for Token.claim (functional)`. The type below names `Token.claim.obligation`. Read the definition on [page 6](proof.md) to check the rule. For each successful source call, the requested key was absent and now holds the positive published amount. The amount fits the old reserve. The new reserve plus the payout equals the old reserve. The proof supports only the contract shape on page 4. Lean checks one successful example. The proof covers neither the emitted circuit nor the ledger.
- **Compiled replay.** Expect `Token.claim compiled replay: 4 accepted, 3 refused by the circuit, 1 refused before the circuit`. The eight calls include the extra test on page 5.
- **Changed values.** Read the number of different changes tried and refused by the circuit across four accepted calls. The number of trials is separate. The report lists operations without samples under `changedValues.notChecked` and prints `NOT CHECKED` for each. An empty list means every operation had a sample. The report also names each changed value the circuit did not refuse, with the reason and counts under `notRefused`. [Page 5](testing.md#values-that-a-dishonest-prover-changes) explains each reason. `NOT CHANGED` and `NOT JUDGED` give no evidence for the named value. The sample leaves other values untested.
- **Local run.** If you ran page 8, the saved receipt lists one deployment and two calls from the six-claim sequence. Four other calls stopped locally. The report hashes the verifier and receipt. The check does not repeat deployment, derive the key or establish chain finality or deployment identity.

## Repeat offline

Send the newly created `Review` directory before running a local check, or omit the generated `.lake` link after checking. The installed command regenerates the link. The check allows this link and refuses anything else the report does not list, including editor and Finder files. The directory contains:

- `Contract.lean`, `Tests.lean`, any other named Lean sources and `Brief.json` with the template fields and optional `ruleDescriptions`. Every report leaves out other fields. These author descriptions refer to theorem names. Compare each sentence with the Lean statement. Policy descriptions come from the registered policies. Lean checks the proofs, not the prose.
- `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` generated for the same release. `report.json` records the release manifest digest, Lean version, [target](README.md#the-target-profile), compiler and runner hashes, theorem assumptions, public disclosures and replay counts. Review [test gaps](testing.md#read-the-test-gaps) near the top, including assertion messages from imported files. Gaps do not block a pack. A matching check prints them after confirming the match.
- The pack reads replacement authority from the Rust deployment record. With no persistent deployment the choice reads `missing`. The public revision list travels in `deployment.json`. If you edited `Contract.lean` after the deployment, even a comment, `--pack` refuses it. Make the pack from the unedited contract, or upgrade first. A report with `--output` compares the two builds and goes on if the contract is the same. Rechecking a deployed pack requires the managed local node. The check rebuilds keys and compares all operations, authority and counter at one finalized block. It does not look up earlier revisions, their transactions or their blocks. See [changing a live contract](../designs/change-live-contract.md). Other optional files include `keys/Token.claim.verifier` and `localnet.txt`. Only finalized deployment and call heights and transaction IDs survive receipt filtering. Missing evidence reads `missing`. Keep wallets, openings, prover files, raw logs, page 4 builds and separate examples outside the pack.

Compare the report digest with an independent copy from the author. Review Lean code before running any command. Compilation executes project code. Use a clean writable directory without credentials. From inside the copy, run `noctium report . --check report.json` with the same installed release. The command rebuilds the circuits and replays the tests. Without a deployment it works offline. With one it downloads missing proving parameters, unless you set `NOCTIUM_OFFLINE=1`. A mismatch names the first differing field. Someone replacing both evidence and report together needs an independent reference to detect the substitution.

## Check a project from source

For your own project outside the repository’s checked directories, keep `Proof.lean` beside `Contract.lean` and `Tests.lean`. Fill in the starter’s `Brief.json` as above. From the [checkout root](README.md#run-from-a-source-checkout), run `.lake/build/bin/noctium report MyProject --output report.json`. Replace `MyProject` with your project path and choose a new output file. This command checks the proof and runs the tests. A proof error stops the report.

For example, copy the [Token contract](../../examples/Token/Contract.lean), [tests](../../examples/Token/Tests.lean) and [proof](proof.md#prove-a-rule-about-another-contract) into a fresh project. Look for `Proof.Token.Accounting.debitMoves (module Proof): not registered`. Read the statement immediately below. In JSON, find the same theorem under `theoremStatements` and read `module`, `registration` and `statement`. The line `Token.debit source rule proved: none registered` refers to policy registration. A standalone theorem does not register a policy. The compiled replay counts cover only the tested calls.

Lean prints the type from the compiled module with full names and implicit arguments. For example, look for `LE.le` in place of `≤`. Project notation and the author’s description do not determine the printed statement. Follow named definitions in the source to check their meaning. The report trusts the compiled modules and does not repeat the kernel check.

Read `Proof.Token.Accounting.debitMoves depends on` under `theoremAxioms`. The report flags additional axioms beyond `propext`, `Classical.choice` and `Quot.sound`. A proof depending on `sorryAx` stops the report.

Checkout reports depend on the same built checkout. For release review, repeat the [independent model pin and export replay](../development/proof-registration.md#independent-model-pin-and-fresh-replay).
