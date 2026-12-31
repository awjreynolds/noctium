# AI and contributors

An assistant can draft contracts and proofs. One wrote the contract of the [emergency stop](../../docs/guide/emergency-stop.md). Do not trust such drafts. Lean checks that the proof fits the stated theorem. You still have to check that the theorem says what you mean.

## Give an assistant a small task

```text
Read the claim entry on the "Reject a claim" page of the Noctium guide.
List what must be true before a claim and what changes after it.
Say what happens on a second claim for the same account.
Name the assertion and the test that show it.
List what stays unproved. Do not change the rule.
```

Compare the answer with [the contract](../../docs/guide/checks.md) and [its tests](../../docs/guide/testing.md). Keep wallet secrets and private inputs out of prompts.

## Read the site as text

Each article links to a text copy. The file `llms.txt` at the root of this site lists all of them.

## Contribute

Start with the [contribution guide](../../CONTRIBUTING.md). Report a suspected security problem through the [private route](../../SECURITY.md), never in a public issue.
