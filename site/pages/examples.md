# Contract examples

New here? Build the [faucet](../../docs/guide/first.md) first. Each source below answers one question. An example in the repository shows how to write something. It is no claim that the contract runs on a network.

| Question | Source | What to look for |
| --- | --- | --- |
| How do I refuse an outdated request? | [Shared price](../../examples/SharedPrice/Contract.lean) | The caller names the price it saw. The [tests](../../examples/SharedPrice/Tests.lean) refuse a stale one. |
| How do I move a balance? | [Token](../../tests/LocalnetToken/Contract.lean) | A mint, a transfer and two refused transfers in the [tests](../../tests/LocalnetToken/Tests.lean). |
| Which fault hides until the second call? | [Double booking](../../examples/DoubleBooking/Contract.lean) | Each booking passes alone. The [sequence tests](../../examples/DoubleBooking/Tests.lean) find two for the same seat. |
| What does a public sum give away? | [Bounded sum](../../examples/BoundedScalars.lean) | Two private numbers and a public total. The slider on the home page counts what remains possible. |
| How do I publish one derived value? | [Disclosure](../../examples/Disclosure.lean) | One `disclose` for one result. |
| How do I keep state in a wallet? | [Private counter](../../examples/PrivateStateCounter.lean) | A wallet cell and a value supplied by the application. The public result still reveals the old counter. |
| How do I pay a grant once? | [Eligibility escrow](../../examples/EligibilityEscrow.lean) | A private credential releases one public credit. The credit stays inside the contract. |
| What does a larger port look like? | [Confidential token](../../examples/openzeppelin/ConfidentialToken.lean) | Encrypted balances beside a public supply, adapted from an OpenZeppelin contract. |

The [example guide](../../examples/README.md) explains the test and report commands for a repository checkout.
