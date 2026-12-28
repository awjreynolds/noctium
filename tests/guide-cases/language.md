```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit depositRelation where
  public account : Bytes32
  public amount : UInt 64
  output who : Bytes32 := account
  output credited : UInt 64 := amount
end

noctium_contract Vault where
  sealed cell limit : UInt 64
  cell total : UInt 64
  map balances : Bytes32 => UInt 64
  set seen : Bytes32
  counter deposits

  constructor(limit_ : UInt 64) where
    initialize limit := limit_
  end

  entry deposit uses depositRelation where
    read limit as maximum
    assert credited <= maximum, "deposit exceeds the limit"
    read total as old
    member balances[who] as known
    when known read balances[who] as previous
    write total := cast(UInt 64, add(old, credited))
    insert balances[who] := cast(UInt 64, add(previous, credited))
    insert seen[who]
    increment deposits by 1
    return newTotal : UInt 64 := cast(UInt 64, add(old, credited))
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_function withinLimit(amount : UInt 8, limit : UInt 16) : Bool where
  return amount <= limit
end

noctium_witness_circuit checkCredit with withinLimit where
  public amount : UInt 8
  public limit : UInt 16
  assert withinLimit(amount, limit), "credit exceeds limit"
end

noctium_contract Credits where
  cell lastAmount : UInt 8
  noctium_function recordCredit(value : UInt 8) : Unit where
    write lastAmount := value
  end
  entry credit uses checkCredit where
    recordCredit(amount)
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit noInputs where
end

noctium_contract Settings where
  sealed cell limit : UInt 64
  sealed cell fee : UInt 8

  constructor(limit_ : UInt 64, fee : UInt 8) where
    initialize fee := fee
    initialize limit := limit_
  end

  entry inspect uses noInputs where
    read fee as current
    return result : UInt 8 := current
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit guardRelation where
  public enabled : Bool
  public amount : UInt 8
  private secret : Native
  public commitment : Native
  assert eq(disclose(poseidon2(7, secret, 0)), commitment), "commitment mismatch"
  output on : Bool := enabled
  output value : UInt 8 := amount
end

noctium_contract Guarded where
  cell latest : UInt 8
  entry update uses guardRelation where
    when on write latest := value
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit scalarOperations where
  private preimage : Bytes 16
  public a : UInt 8
  public b : UInt 8
  public flag : Bool
  let digest : Bytes32 := sha256(preimage)
  let total : UIntRange 511 := add(a, b)
  let chosen : UInt 8 := select(flag, a, b)
  assert boolOr(flag, eq(a, b)), "unequal operands need the flag"
  output commitment : Bytes32 := disclose(digest)
  output narrowed : UInt 8 := cast(UInt 8, total)
  output larger : UInt 8 := chosen
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_enum Phase where draft live settled end

noctium_circuit phaseRelation where
  public phase : Phase
  output next : Phase := phase
end

noctium_contract Workflow where
  cell current : Phase
  entry advance uses phaseRelation where
    write current := next
    read current as stored
    return number : UInt 8 := cast(UInt 8, stored)
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit voteRelation where
  public yes : Bool
  output choice : Bool := yes
end

noctium_contract Vote where
  counter ayes
  counter noes
  entry vote uses voteRelation where
    if choice then {
      increment ayes by 1
    } else {
      increment noes by 1
    }
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit messageRelation where
  public owner : Bytes32
  public note : UInt 32
  output author : Bytes32 := owner
  output body : UInt 32 := note
end

noctium_contract Inbox where
  list messages : UInt 32
  merkleTree members : 10 of Bytes32
  tree notes : Bytes32 => UInt 32 => Bool

  entry post uses messageRelation where
    pushFront messages := body
    length messages as total
    insertLeaf members := author
    member notes[author] as known
    if eq(known, false) then {
      insert notes[author] := emptyMap
    } else {
    }
    insert notes[author][body] := true
  end
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_witness_circuit sumBytes where
  public values : Bytes 4
  private offset : UInt 8
  let adjusted := map([values], fun value => add(value, offset))
  assert eq(offset, 0), "offset must be 0"
  output sum : Native := disclose(fold(cast(Native, 0), [adjusted], fun acc value => add(acc, value)))
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_private_state Wallet where
  cell saved : UInt 8
end

noctium_witness nextValue(previous : UInt 8) : UInt 8

noctium_witness_circuit advance where
  public expected : UInt 8
  read private Wallet.saved as previous
  let next : UInt 8 := witness nextValue(previous)
  assert eq(next, cast(UInt 8, add(previous, uint(1)))), "private counter must increase by one"
  assert eq(next, expected), "next does not match expected"
  stage Wallet.saved := next
  output nextCount : UInt 8 := expected
end
```

```lean
import Noctium.Frontend
open scoped Noctium

noctium_require_source_api ">=0.1.0, <0.2.0"

noctium_circuit pinned where
  public value : Native
  output result : Native := value
end
```
