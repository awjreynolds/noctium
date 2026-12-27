# AI and contributors

An assistant writes contracts and proofs quickly. Lean checks the proof. You still have to check that the rule says what you mean.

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

Each page links to its Markdown source. The file `llms.txt` at the root of this site lists all of them.

## Contribute

Start with the [contribution guide](../../CONTRIBUTING.md). Report a suspected security problem through the [private route](../../SECURITY.md), never in a public issue.
