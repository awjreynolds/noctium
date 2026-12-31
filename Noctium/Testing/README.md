# Parts of the test runner

`../Testing.lean` runs the source tests of a project and hands their calls to the replay. A file imports only what stands above it in the table.

| File | Subject |
| --- | --- |
| `Point.lean` | Curve points and native requests for values that Lean cannot compute |
| `Hash.lean` | The session that answers such requests with Midnight's hash code |
| `Changes.lean` | The changed inputs and starting states that the replay tries on an accepted call |
| `Check.lean` | The record of a call, the test clock and which accepted calls get changes |
| `Failure.lean` | The reason of a refusal and the text for the author |
| `Trials.lean` | One evaluation of an entry, alone or in a pair, and its changed runs |
| `Metadata.lean` | A constructor with text arguments |
| `Assertions.lean` | Source assertions whose removal changes no verdict, and refusals caught only by their message |
| `Trace.lean` | The wallet requests of one call |
| `Wallet.lean` | The wallet cells, answers and named rules of a wallet circuit |
| `Pair.lean` | Two calls in one transaction. Imports `../Testing.lean` |

## Read the assertion report

A full `noctium test` run identifies gaps by file, line and column. “Assert unnoticed” means no test call changed its verdict or lost an expected message when the runner removed this check. “Assert noticed only by message” means another check still refused the call. For example, a balance check above a subtraction might change only the text. Use `refuse` with the expected message to cover the distinction.

Only the first failing assertion needs a retry. Earlier checks passed and later checks never ran. The runner retries the typed call with the same inputs and starting state, including calls from every generated sequence. Repeated copies of one source location count as one assertion. Compiled replay still uses the original contract.
