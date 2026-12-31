# Use a rule in a second project

Importing a package runs its Lean code on your machine. Read the source and choose a full Git commit you trust.

Run `.lake/build/bin/noctium test examples/Token` to check this package’s own [rules](Rules.lean) against its contract and proof. With a local `Proof.json` and no `Dependency.json`, the command checks the local source digest, compiler version and proof assumptions.

Use a repository with the [Token contract](Contract.lean), [proof](Proof.lean) and [proof record](Proof.json) at its root. From a [built checkout](../README.md#build-and-test-a-project), set `repo` to the repository URL or local path and `rev` to the full commit ID. Start with no `Shop` directory.

```sh
.lake/build/bin/noctium new Shop
git clone "$repo" Shop/Token
git -C Shop/Token checkout --detach "$rev"
printf '{"name":"Token","commit":"%s"}\n' "$rev" > Shop/Dependency.json
```

Save this file as `Shop/Rules.lean`.

```lean
import Proof
open Noctium Token.Accounting

theorem neverMoreThanHeld {ctx : EvalContext} {inputs outputs : EvalEnv} {before after : LedgerState}
    (h : debit.run ctx inputs before = .ok (outputs, after)) :
    ∃ account amount held, balance before account = some (amountOf held) ∧ amount ≤ held := by
  obtain ⟨account, amount, held, _, _, stored, enough, _⟩ := debitMoves h
  exact ⟨account, amount, held, stored, enough⟩

#print axioms neverMoreThanHeld
```

Run `.lake/build/bin/noctium test Shop`. Expect `PASS package Token` with your commit and a passing Shop suite. Lean rebuilds Token’s contract, its proof and your rule together, apart from Shop’s own `Contract`. The rule concerns Token’s source. This step runs no Token tests or circuit comparison.

For one dependency, keep `Dependency.json` beside `Rules.lean`. The package’s [Proof.json](Proof.json) records the Noctium version and the SHA-256 of `Contract.lean`. When changing the contract, check the proof before recording the new digest from `shasum -a 256 Contract.lean`. The check refuses changed files, a different commit or version, and assumptions beyond `propext`, `Classical.choice` and `Quot.sound`.
