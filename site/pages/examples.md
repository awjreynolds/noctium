# Contract examples

New here? Build the [faucet](../../docs/guide/first.md) first. Each source below answers one question. An example in the repository shows how to write something. It is no claim that the contract runs on a network.

| Question | Source | What to look for |
| --- | --- | --- |
| How do I refuse an outdated request? | [Shared price](../../examples/SharedPrice/Contract.lean) | The caller names the price it saw. The [tests](../../examples/SharedPrice/Tests.lean) refuse a stale one. |
| Who gets to spend a balance? | [Build a token](../../docs/guide/owner.md) | Mint as the owner, transfer as Alice and try Bob’s secret. [Tests](../../examples/Owned/Tests.lean) and [proof](../../examples/Owned/Proof.lean). Deployment needs evidence. |
| Which fault hides until the second call? | [Double booking](../../examples/DoubleBooking/Contract.lean) | The contract is wrong on purpose. Its [tests](../../examples/DoubleBooking/Tests.lean) pass for each booking alone. The sequence test fails and shows two bookings for the same seat. A [check](../../tests/example-tests.sh) expects this. |
| What does a public sum give away? | [Bounded sum](../../examples/BoundedScalars.lean) | Two private numbers and a public total. The slider on the home page counts what remains possible. |
| How do I publish one derived value? | [Disclosure](../../examples/Disclosure.lean) | One `disclose` for one result. |
| How do I keep state in a wallet? | [Private counter](../../examples/PrivateStateCounter.lean) | A wallet cell and a value supplied by the application. The public result still reveals the old counter. |
| How do I pay a grant once? | [Eligibility escrow](../../examples/EligibilityEscrow.lean) | A private credential releases one public credit. The credit stays inside the contract. |
| What does a larger port look like? | [Confidential token](../../examples/openzeppelin/ConfidentialToken.lean) | Encrypted balances beside a public supply, adapted from an OpenZeppelin contract. |

The [example guide](../../examples/README.md) explains the test and report commands for a repository checkout.
