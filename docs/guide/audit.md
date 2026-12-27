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
  "securityContact": "Local exercise author"
}
```

The report reads every top-level Lean module. Move the two separate examples out of its input first. Run these commands once from `Faucet`.

```sh
mkdir review
mv TokenForReview.lean Registered.lean review/
noctium report . --output report.json
noctium report . --check report.json
```

Expect `Verification report matches local evidence.` The check repeats compilation and tests with the same installed release. A match gives no audit or approval. Read four results separately.

- **Source rule.** Look for `Token.claim source rule proved: payout for Token.claim.policy`. For each successful source call, the requested key was absent and now holds the positive published amount. The amount fits the old reserve. The new reserve plus the payout equals the old reserve. The [page 6 proof](proof.md) supports only the contract shape on page 4. Lean checks one successful example. The proof covers neither the emitted circuit nor the ledger.
- **Compiled replay.** Expect `Token.claim compiled replay: 4 accepted, 4 refused`. The eight calls include the extra test on page 5.
- **Changed values.** Read the number of changes tried and refused by the circuit across four accepted calls. The report lists operations without samples under `changedValues.notChecked` and prints `NOT CHECKED` for each. An empty list means every operation had a sample. The sample leaves other values untested.
- **Local run.** The saved receipt lists one deployment and two calls from the six-claim sequence. Four other calls stopped locally. The report hashes the verifier and receipt. The check does not repeat deployment, derive the key or establish chain finality or deployment identity.

Include the files recording your tool versions and verifier replacement choice alongside the report, brief and saved evidence.

Give the reviewer `review/TokenForReview.lean` from [page 4](checks.md) and the matching `build/token-guide/` directory including `noctium.json`. Include `lean-toolchain`, the [target](README.md#the-target-profile) and the [build commands](checks.md). For a fresh build, copy the review file to `Contract.lean` in a separate project and use an empty output directory.

Include `Contract.lean` with both theorems and `Tests.lean`. For every finite source history of `claim` calls from the initial state, `allClaims` proves total published payouts plus remaining reserve equals 100. Refusals keep the previous state. This total counts successful payouts over time, not the sum of current balances.

Include the [test sequence](testing.md) with expected and observed results in separate columns. Mark unrun cases as unrun. Identify `review/Registered.lean` as a separate, source-checked extension.

Name the open risks. Account numbers prove no ownership. Anyone chooses the payout. Public totals reveal part of a private split. The registry accepts standalone registrations.

Share synthetic inputs. Keep wallet secrets, private inputs and call openings out of the handover.
