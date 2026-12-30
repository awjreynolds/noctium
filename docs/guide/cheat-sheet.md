# Token cheat sheet

| You want to | Write | Meaning |
| --- | --- | --- |
| Take an input | `public account : UInt 8` | Everyone sees a number from 0 to 255 |
| Keep an input off the public list | `private bonus : UInt 8` | One call supplies the value. The prover sees it |
| Publish a sum | `disclose(add(base, bonus))` | Review what the total reveals |
| Store a value | `cell reserve : UInt 16` | One public number from 0 to 65,535 |
| Store balances | `map balances : UInt 8 => UInt 16` | Account number to balance |
| Set the initial supply | `initialize reserve := 100` | Inside the constructor |
| Read a cell | `read reserve as left` | Use the name for the rest of the entry |
| Test for absence | `missing(balances[account])` | A zero balance still counts as present |
| Check the reserve | `assert amount <= left, "reserve too low"` | Refuse if false |
| Credit an account | `insert balances[account] := amount` | Replaces an existing balance |
| Spend | `write reserve := left - amount` | Put [the check](checks.md#one-check-protects-the-lines-below-it) above it |
| Name a public result | `output amount : UInt 16 := disclose(add(base, bonus))` | Publish the total |
| Check membership | `member balances[account] as known` | True even for a stored zero |
| Read or start at zero | `when known read balances[account] as old` | Put this after the membership check. A plain read refuses a missing key. |
| Skip a write | `when known write reserve := amount` | The call goes on without the write if false. The circuit keeps its rows. |
| Fix an address | `sealed cell registry : Bytes32` | Set once in the constructor |
| Run tests | `noctium test` | Run source tests and replay from page 5 |
| Expect success | `let a ← call (← Token.deploy) (claim 7 9 3)` | Start fresh and save the new state |
| Expect refusal | `let b ← refuse a "already claimed" (claim 7 4 1)` | Check the reason and keep state |
| Close a block | `end` | One for each `where` |

Use `a == b` for equality and `a != b` for inequality. With `a - b`, `UInt` stops on underflow and `Native` wraps modulo the field. Write `add(a, b)` for addition. Sums grow wider: adding two `UInt 8` values gives a result up to 510. A cast such as `cast(UInt 8, total)` refuses totals above 255. Keep balances unsigned.

Start with the first error in [your file](first.md). Read the line and column after the filename. An error on the next declaration often means a missing `end` above. If the first circuit is unknown, check both opening lines.

## Names to avoid

With Noctium syntax open, a word from another part of the language might already be taken. For example, `tree` in a constructor parameter gives “unexpected token”. After a read, `stage` gives “reserved word”. Use `rootHash` and `live` instead.

| Source of leading keywords | Avoid as names |
| --- | --- |
| [Contract state](../../Noctium/Frontend/Core/Grammar.lean) | `cell`, `constructor`, `counter`, `historicMerkleTree`, `map`, `merkleTree`, `numberedSet`, `sealed`, `set`, `tree` |
| [Witness statements](../../Noctium/Authoring.lean) | `assert`, `for`, `if`, `let`, `output`, `private`, `public`, `read`, `stage`, `witness` |

Also avoid `member`, `from`, `by`, `of`, `write`, `when` and `struct` as local names.

These two lists cover the first keywords of those declarations. Lean and other Noctium rules reserve more names.

[Back to the guide](README.md)
