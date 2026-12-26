# Diagnostics

Fix the first error, then run `check` again. A failed circuit leaves nothing
for the rest of the file to use, so later messages such as
`source contains no Noctium circuit declarations` often follow from it.

Each rejected example below is a complete file saved as `Example.lean`. The
quoted text is the start of the compiler's output on the default profile. The
[guide test](../../tests/test_guide_examples.py) compares it line for line.
Every rejection exits with status 1.

## Disclosure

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

The second position marks the release and the third marks the private input.
Decide whether the value should be public. If so, wrap it in `disclose(...)`.
Otherwise output something derived that does not reveal it.

A private condition also leaks, because observers can see whether a write
happened.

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

A host callback result counts as private. The message then names a
`private provider result` and asks for the same decision.

## Types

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
Example.lean:7:28: error: Noctium expression type mismatch; use an explicit narrowing cast
```

The sum can reach 510. Declare a wider type such as `UIntRange 511`, or write
`cast(UInt 8, add(a, b))` to reject larger sums.

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_circuit mismatch where
  public value : Native
  assert value
end
```

```text
Example.lean:6:9: error: Noctium expression type mismatch
```

`assert` needs a `Bool`. Compare the value, for example `eq(value, 0)`.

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

Write `cast(Native, a)` to use a Boolean as 0 or 1.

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
```

The widest unsigned type is `UInt 248`. Use `Bytes32` for 32 bytes of data.

```lean reject
import Noctium.Frontend
open scoped Noctium

noctium_enum Phase where draft live end

noctium_circuit phaseRelation where
  public value : Native
  output result : Native := value
end

noctium_contract Workflow where
  cell phase : Phase
  entry advance uses phaseRelation where
  end
end
```

```text
Example.lean:12:15: error: unknown nominal UInt type 'Phase'
```

Ledger cells do not accept enum types. The message mentions only unsigned
types, although `Phase` is declared. Store a `UInt` and convert it yourself.

## Names and syntax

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
```

Write `add(value, 1)`. The same kind of message appears when a grammar word is
used as a name:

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
```

Without `open scoped Noctium`, none of the grammar is active:

```lean reject
import Noctium.Frontend

noctium_circuit relation where
  public value : Native
end
```

```text
Example.lean:3:0: error: unexpected identifier; expected command
```

## State and entrypoints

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
```

Declare the circuit above the contract, or import the module that contains it.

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
```

Check the spelling. Use `insert` for maps and sets, and `increment` for
counters.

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

Remove `sealed` if calls should change the value.

The compiler does not report a sealed cell that has no initializer. The cell
keeps its typed default, such as 0, false or an empty string, and no entrypoint
can change it. Before you deploy, check that your constructor initializes every
sealed cell. See the
[accepted example](language.md#initialize-every-sealed-cell).

At deployment, `constructor argument schema mismatch` can mean that you passed
explicit state values to a contract with sealed state and no constructor. The
compiler gave it an empty constructor. Declare a constructor and pass its
arguments.

## Targets and empty files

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

Name [the one target profile](README.md#the-target-profile).

```lean reject
import Noctium.Frontend
```

```text
Example.lean:3:0: error: source contains no Noctium circuit declarations
```

## Command-line errors

Run these from the repository root, with `lake exe noctium` in place of
`noctium`.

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

| Problem | What to do |
| --- | --- |
| Another target manifest | Omit `--target` |
| Output directory in use | Choose a new directory for each compile |
| `requires --emit witness` | Add `--emit ledger --emit witness` |
| `generated artifact filenames collide` | Rename a circuit or an entrypoint |

The [command-line tests](../../tests/cli.sh) cover filename and output
failures. `noctium proof` has [its own messages](proofs.md#when-a-check-fails).
