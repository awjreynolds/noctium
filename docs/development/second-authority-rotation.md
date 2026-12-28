# Second signed authority rotation

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

On 26 December 2026, a contract on the Ledger 10 development chain replaced a verifier key and then changed its signing authority twice. The [finalized transactions and public states](../../tests/native-second-authority-rotation-state-fixture.json) show the authority counter advancing from 0 to 1, 2 and 3.

The first authority lost access after the first handoff. After the second handoff, neither earlier authority could authorize a change. Replaying the second rotation failed the committee signature check. A request from the third authority with an old counter also failed.

These checks cover the development contract and its test authorities. They leave the choice of a production signing policy to the owner.
