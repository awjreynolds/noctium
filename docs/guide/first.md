# Spend from a reserve

The starter `Tests.lean` still calls the price contract. Leave the tests alone and use `noctium check` until [page 5](testing.md). Running `noctium test` sooner produces unknown names because the faucet has no price or reprice operation.

Replace the starter `Contract.lean` beside `lean-toolchain`. Paste the file below. Save before running the command. Run the command in your terminal, outside the file.

The first two lines load Noctium and switch on its syntax. A Solidity function splits into two blocks here. The circuit defines inputs and calculations for one call. The entry connects those values to ledger reads and writes through `uses`. Here anyone sees `amount`. The colon gives its type. `UInt 16` holds whole numbers from 0 through 65,535.

```lean
import Noctium
open scoped Noctium

noctium_circuit request where
  public amount : UInt 16
end

noctium_contract Token where
  cell reserve : UInt 16
  constructor() where
    initialize reserve := 100
  end
  entry claim uses request where
    read reserve as left
    write reserve := sub(left, amount)
  end
end
```

```sh
noctium check Contract.lean
```

Expect one circuit and one contract. The target names the selected ledger and proof format. “Unqualified” means the project has yet to certify integration with this target. Your source passed the check. Checking sends no transaction.

A cell stores one public value. The constructor sets the starting reserve once at deployment. The entry is the operation a caller requests. `uses` brings in the circuit inputs. `read` names a snapshot. `:=` supplies a value. Each `end` closes one `where` block.

For a claim of 7, `sub(100, 7)` leaves 93. Unsigned subtraction refuses a negative result. So far nobody gets the 7.

## Document a contract

Put one Lean doc comment directly above the subject. For example, `/-- With a valid ticket and confirmation, anyone may book Bob even after Alice has booked. -/` describes the risk in [DoubleBooking](../../examples/DoubleBooking/Contract.lean). Hover over a name in the editor to read its comment. For a constructor or assertion, hover over `constructor` or `assert`.

| Above | Tell the reader |
| --- | --- |
| Contract or circuit | What the contract does or what each use of the circuit checks. |
| Cell or sealed cell | Units, special values and who fixes a permanent choice. |
| Map or tree | What each key records. |
| Constructor or parameter | Who sets the initial values and what they mean. |
| Entry | Who may call, when the call succeeds and what changes publicly. |
| Private or public input, output | Where the value comes from and who learns what on success. |
| Assert | Which mistake the refusal prevents. |

Use one short sentence. Never include secrets or promises without a test or proof. Ordinary `--` and `/- ... -/` comments do not appear on hover. [The report](audit.md) prints each entry’s sentence and lists missing ones for information.

[Next, credit an account](state.md)
