# Spend from a reserve

The starter `Tests.lean` still calls the price contract. Leave the tests alone and use `noctium check` until [page 5](testing.md). Running `noctium test` sooner produces unknown names because the faucet has no price or reprice operation.

Replace the starter `Contract.lean` beside `lean-toolchain`. Paste the file below. Save before running the command. Run the command in your terminal, outside the file.

The first two lines load Noctium and switch on its syntax. A Solidity function splits into two blocks here. The circuit defines inputs and calculations for one call. The entry connects those values to ledger reads and writes through `uses`. Here anyone sees `amount`. The colon gives its type. `UInt 16` holds whole numbers from 0 through 65,535.

Document the contract in its own file: `--` starts a comment of one line, `/- ... -/` holds a longer one. Say who may call it and what an observer learns. Everybody who gets the source can read the comments.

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

[Next, credit an account](state.md)
