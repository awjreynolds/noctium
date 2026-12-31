# From Compact

Compare the [first faucet](first.md) with its Compact body. Read each column down. Both start at 100. A claim of 7 leaves 93.

| Compact | Noctium |
| --- | --- |
| The parameter appears on the exported circuit below. | `noctium_circuit request where` |
| | `  public amount : UInt 16` |
| | `end` |
| The file defines the contract. | `noctium_contract Token where` |
| `export ledger reserve: Uint<16>;` | `  cell reserve : UInt 16` |
| `constructor() {` | `  constructor() where` |
| `reserve = 100;` | `    initialize reserve := 100` |
| `}` | `  end` |
| `export circuit claim(amount: Uint<16>): [] {` | `  entry claim uses request where` |
| `const left = reserve;` | `    read reserve as left` |
| `reserve = left - disclose(amount);` | `    write reserve := left - amount` |
| `}` | `  end` |
| | `end` |
| `persistentHash<T>(v)`, `persistentCommit<T>(v, r)` | `persistentHash(v)`, `persistentCommit(v, r)` |

Start the Noctium file with the [two setup lines](first.md). The circuit declares the input. The entry handles ledger state. Here the caller makes the amount public up front. For a private input, choose the expression to release with `disclose` as you would in Compact.

[Continue with balances](state.md)
