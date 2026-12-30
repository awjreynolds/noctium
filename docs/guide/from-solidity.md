# From Solidity

Compare the first version of the [same faucet](first.md). Both start at 100 and subtract a public amount. Solidity 0.8 checks subtraction here. In Noctium, `left - amount` stops on `UInt` underflow. On `Native`, subtraction wraps modulo the field. The fragments in each column run from top to bottom.

| Solidity | Noctium |
| --- | --- |
| `contract Token {` | `noctium_circuit request where` |
| The parameter appears on the function below. | `  public amount : UInt 16` |
| | `end` |
| | `noctium_contract Token where` |
| `uint16 public reserve = 100;` | `  cell reserve : UInt 16` |
| | `  constructor() where` |
| | `    initialize reserve := 100` |
| | `  end` |
| `function claim(uint16 amount) external {` | `  entry claim uses request where` |
| `uint16 left = reserve;` | `    read reserve as left` |
| `reserve = left - amount;` | `    write reserve := left - amount` |
| `}` | `  end` |
| `}` | `end` |

Start the Noctium file with the [two setup lines](first.md). A public account number carries no authority from `msg.sender`. Check ownership separately before spending another user’s balance.

Noctium rejects `a--b`. The lexer reads `a` followed by a comment. Write `a --b` to keep the value of `a`, or `a - b` to subtract.

Solidity’s `private` limits source access. A Midnight private input is not published. The prover, the party producing the proof, sees it, and so does the program that prepares the call. A public balance change still reveals the amount.

[Set up the project](README.md#the-target-profile), then [write the first faucet](first.md).
