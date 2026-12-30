# A balance per account, with one check for two subtractions

Run `.lake/build/bin/noctium test examples/Vault` from a [built checkout](../README.md#build-and-test-a-project). Replay makes no proof and uses no live ledger.

`withdraw` reads the balance and the total, checks `amount <= held` once and then subtracts twice. That `assert` [covers both subtractions](../../docs/guide/checks.md#one-check-protects-the-lines-below-it). A call for one token too many fails in the circuit with “insufficient balance”, and both values stay the same.

Anyone may take from every account. The contract shows the arithmetic, not who owns an account. No token moves. See [the owner check](../../docs/guide/owner.md) before you use a balance like this.

Everything is public: the account, the amount, the limit and every balance. An account holds at most 65,535. A deposit above that is refused before the circuit runs, without a text of its own.
