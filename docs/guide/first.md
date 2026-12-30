# Spend from a reserve

The starter `Tests.lean` still calls the price contract. Leave the tests alone and use `noctium check` until [page 5](testing.md). Running `noctium test` sooner produces unknown names because the faucet has no price or reprice operation.

Replace the starter `Contract.lean` beside `lean-toolchain`. Paste the file below. Save before running the command. Run the command in your terminal, outside the file.

The first two lines load Noctium and switch on its syntax. A Solidity function splits into two blocks here. The circuit defines inputs and calculations for one call. The entry connects those values to ledger reads and writes through `uses`. Here anyone sees `amount`. The colon gives its type. `UInt 16` holds whole numbers from 0 through 65,535.

```lean
import Noctium
open scoped Noctium

noctium_circuit request where
  /-- Everyone can see how much the caller takes. -/
  public amount : UInt 16
end

/-- A reserve that anyone may spend. No token moves yet. -/
noctium_contract Token where
  /-- Whole tokens left to claim. -/
  cell reserve : UInt 16
  constructor() where
    initialize reserve := 100
  end
  /-- Anyone may lower the reserve by an amount up to what is left. -/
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

Put one `/-- ... -/` directly above its subject, as in the file above. Use one short sentence. Hover over the name in the editor to read it, or over the word `constructor` or `assert`.

- Contract or circuit: what it is for, and what a reader could wrongly expect.
- Entry: who may call, when the call succeeds and what changes in public.
- Cell, counter, set, list, map or tree: the unit, any special value and what one key records.
- Input, output or constructor parameter: where the value comes from and who sees it.
- Constructor or `assert`: who sets the first values, or which mistake the refusal prevents.
- Everybody with the source reads your comments. Write no secret, and no promise without a test or a proof.
- [The report](audit.md) prints the sentence of each entry and lists the entries without one. A `/-- ... -/` at another place is an error.
- You can still add a comment after you deploy. [`noctium call`](localnet.md) then builds once and goes on if the contract is the same.

[Next, credit an account](state.md)
