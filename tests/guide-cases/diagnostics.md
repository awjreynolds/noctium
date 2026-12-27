```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit release where
  private secret : UInt 8
  output result : UInt 8 := secret
end
```

```text
Example.lean:4:0: error: Example.lean:6:3: undisclosed private parameter 'secret' at Example.lean:5:3 reaches public output 'result'; use disclose(...) for the released value
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit relation where
  private flag : Bool
  public value : Native
  output result : Native := value
end

noctium_contract Broken where
  cell total : Native
  entry update uses relation where
    when flag write total := result
  end
end
```

```text
Example.lean:10:0: error: Example.lean:13:5: undisclosed private control from parameter 'flag' at Example.lean:5:3 reaches public cell write 'total'; disclose the controlling value explicitly
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit narrow where
  public a : UInt 8
  public b : UInt 8
  output result : UInt 8 := add(a, b)
end
```

```text
Example.lean:7:28: error: Noctium expression type mismatch; use an explicit narrowing cast. Expected UInt 8, found UIntRange 511.
help: Widen the destination or check the range with cast(UInt 8, value).
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit mismatch where
  public value : Native
  assert value, "expected a true value"
end
```

```text
Example.lean:6:9: error: Noctium expression type mismatch. Expected Bool, found Native.
help: Use a Bool condition, for example eq(value, 0) for a number.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit addition where
  public a : Bool
  output r : Native := add(a, 1)
end
```

```text
Example.lean:6:23: error: boolean arithmetic requires an explicit cast
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit wide where
  public value : UInt 256
  output result : UInt 256 := value
end
```

```text
Example.lean:5:17: error: unsigned width exceeds target maximum
Example.lean:5:17: help: Use UInt 248 or fewer bits for numbers. Use Bytes32 for 32 bytes of data.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_enum Phase where draft live end
noctium_enum Status where pending done end

noctium_circuit phaseRelation where
  public value : Status
end

noctium_contract Workflow where
  cell phase : Phase
  entry advance uses phaseRelation where
    write phase := value
  end
end
```

```text
Example.lean:14:19: error: enum values must match the declared enum type. Use an explicit cast to store an ordinal
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit typo where
  public value : Native
  output result : Native := vlaue
end
```

```text
Example.lean:6:28: error: unknown Noctium value 'vlaue'
help: Did you mean 'value'?
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit twice where
  public value : Native
  public value : Native
end
```

```text
Example.lean:6:9: error: duplicate Noctium value 'value'
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit infix_plus where
  public value : Native
  output result : Native := value + 1
end
```

```text
Example.lean:6:33: error: unexpected token '+'; expected 'end'
Example.lean:6:33: help: Use add(a, b) in a contract expression instead of a + b.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit relation where
  public value : Native
end

noctium_contract Reserved where
  entry set uses relation where
  end
end
```

```text
Example.lean:9:7: error: unexpected token 'set'; expected identifier
Example.lean:9:7: help: 'set' is reserved. Rename the entry, for example to 'update'.
```

```lean reject
import Noctium.Frontend

noctium_circuit relation where
  public value : Native
end
```

```text
Example.lean:3:0: error: unexpected identifier; expected command
Example.lean:3:0: help: Put 'import Noctium.Frontend' at the top and 'open scoped Noctium' before this declaration.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_contract Broken where
  entry claim uses missingRelation where
  end
end
```

```text
Example.lean:5:19: error: entrypoint requires a registered Noctium circuit
Example.lean:5:19: help: Declare the name after uses above the contract, for example 'noctium_circuit request where ... end' and 'entry claim uses request where'.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit relation where
  public value : Native
  output result : Native := value
end

noctium_contract Broken where
  cell total : Native
  entry update uses relation where
    write totals := result
  end
end
```

```text
Example.lean:12:10: error: write requires a declared state cell
Example.lean:12:10: help: Match the name after write to a cell declaration, for example 'cell total : Native' and 'write total := result'. Use insert for maps.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit relation where
  public value : Native
  output result : Native := value
end

noctium_contract Broken where
  sealed cell total : Native
  constructor(start : Native) where
    initialize total := start
  end
  entry update uses relation where
    write total := result
  end
end
```

```text
Example.lean:9:0: error: Example.lean:15:5: sealed state 'total' cannot be written by an entrypoint
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_require_target "midnight-ledger-9"

noctium_circuit pinned where
  public value : Native
  output result : Native := value
end
```

```text
Example.lean:4:23: error: unknown Noctium source target requirement 'midnight-ledger-9', expected 'midnight-ledger-10-zkir-4.0.0-rc.2'
```

```lean reject
import Noctium.Frontend
```

```text
Example.lean:3:0: error: source contains no Noctium circuit declarations
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit request where
  public amount : UInt 8
```

```text
Example.lean:5:24: error: Unclosed block. Add 'end' on a new line after the last declaration.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit request where
  public amount : UInt 8
  output result : UInt 8 := 256
end
```

```text
Example.lean:6:28: error: unsigned constant exceeds its type
Example.lean:6:28: help: Lower the literal or widen its type. For example, 256 needs at least UInt 9.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit request where
  public amount : UInt 8
end

noctium_contract Token where
  map balances : Bytes32 => UInt 8
  entry claim uses request where
    insert balances[amount] := amount
  end
end
```

```text
Example.lean:11:20: error: Noctium expression type mismatch. Expected Bytes32, found UInt 8.
help: Supply a Bytes32 value. For a map key, match the type before =>.
```

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit request where
  public amount : UInt 8
  output result : UInt 8 := amount - 1
end
```

```text
Example.lean:6:35: error: unexpected token '-' in a contract expression
Example.lean:6:35: help: Use sub(a, b) in a contract expression instead of a - b.
```

```console
$ noctium check
noctium: error: expected a source path
$ noctium check nope.lean
noctium: error: cannot read source 'nope.lean'
$ noctium check examples/BoundedScalars.lean --target nope.json
noctium: error: cannot read target manifest 'nope.json'
$ sed s/midnight-ledger-10-zkir-4.0.0-rc.2/other/ profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json > other.json
$ noctium check examples/BoundedScalars.lean --target other.json
noctium: error: unsupported target profile name 'other', expected 'midnight-ledger-10-zkir-4.0.0-rc.2'
$ noctium check examples/BoundedScalars.lean --output build/x
noctium: error: --output is only supported by compile
$ noctium compile examples/BoundedScalars.lean --output examples
noctium: error: output 'examples' must be a new or empty directory
$ noctium compile examples/BoundedScalars.lean --emit keys
noctium: error: unknown artifact role 'keys'
$ noctium compile examples/PrivateStateCounter.lean --emit witness
noctium: error: --emit witness requires --emit ledger or --emit standalone
```
