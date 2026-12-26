# The contract language

Noctium contracts are Lean files. Every file starts with the same two lines,
and each declaration ends with `end`. The grammar lives in
[Noctium/Frontend/Core.lean](../../Noctium/Frontend/Core.lean) and
[Noctium/Authoring.lean](../../Noctium/Authoring.lean).

The examples on this page are complete files. The
[guide test](../../tests/test_guide_examples.py) checks each one against
[the target profile](README.md#the-target-profile). Passing `check` shows the source is
accepted. Evidence for native behaviour is
[listed separately](#capabilities-and-evidence).

## A circuit, a contract and an entrypoint

A circuit relates public and private inputs to named outputs. A contract
declares ledger state. An entrypoint uses one circuit, then reads and updates
that state.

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

This example reads `limit` without enforcing it. Add a `require` for any rule
that a call must satisfy.

- Circuit statements are `public`, `private`, `let`, `assert` and `output`.
- `private` marks a witness input. It does not store anything.
- Effects run in order. A false `assert` or `require` rejects the whole call.
- Everything in ledger state is public. Entrypoints cannot write a `sealed`
  field after construction.
- Operators are functions, such as `add(a, b)`. Infix `+` is not accepted.
- Words used by the grammar, such as `set` and `open`, cannot name an entry or
  an enum member.

### Initialize every sealed cell

A sealed cell without an initializer keeps its typed default for the life of
the contract. No entrypoint can change it, and the compiler gives no warning.
This contract is accepted, but its `fee` is 0 forever:

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit noInputs where
end

noctium_contract Settings where
  sealed cell limit : UInt 64
  sealed cell fee : UInt 8

  constructor(limit_ : UInt 64) where
    initialize limit := limit_
  end

  entry inspect uses noInputs where
    read fee as current
    return result : UInt 8 := current
  end
end
```

If you want the default, write it out, for example `initialize fee := 0`.
Sealed state with no constructor gets an empty constructor, so explicit state
values are rejected at deployment. See the
[default for each cell type](../development/constructors.md#sealed-cells-without-an-initializer).
The register covers this under `C-STATE-SEALED`.

## Private values and disclosure

The compiler tracks where private values go. A private value reaches a public
output, ledger write or controlling condition only through `disclose(...)`.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit guardRelation where
  public enabled : Bool
  public amount : UInt 8
  private secret : Native
  public commitment : Native
  assert eq(disclose(poseidon2(7, secret, 0)), commitment)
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

`disclose` marks a release and adds no protection. Hashing a small or
predictable value does not hide it. An `assert` over private values reveals
that the condition holds when a call succeeds. The
[disclosure rules](../development/disclosure.md) cover these limits.

## Types and arithmetic

| Type | Values |
| --- | --- |
| `Native` | Integers modulo the native field |
| `Bool` | `true` and `false`; no implicit arithmetic |
| `UInt n` | 0 to 2^n − 1, with n at most 248 |
| `UIntRange n` | 0 to n − 1 |
| `Bytes32`, `Bytes n` | Fixed-length bytes |
| `OpaqueBytes`, `OpaqueString` | Opaque host values |
| `JubjubScalar`, `JubjubPoint` | The native embedded curve |
| `Secp256k1…`, `Secp256r1…`, `Curve25519…` | `Base`, `Scalar` and `Point` for each curve |
| `ContractRef Name` | A reference to a declared interface |

Unsigned arithmetic widens instead of wrapping. Adding two `UInt 8` values
gives a range up to 510. Narrow with `cast(T, e)`, which rejects a value
outside `T`. An unsigned `sub` rejects when the result would be negative.
`Native` arithmetic wraps at the field modulus.

A bare number in unsigned arithmetic is unsigned, as in Compact. For
`balance : UInt 64`, `sub(balance, 1)` and `sub(balance, uint(1))` compile to
the same circuit, which checks the range of the result. When `balance` is 0, the
call fails with `unsigned subtraction underflow`. `mul(a, 1000)` with
`a : UInt 248` does not compile, because its range exceeds 248 bits.

**Warning: a `Native` operand makes the result `Native`.** With
`amount : Native`, `sub(balance, amount)` wraps at the field modulus when
`amount` is larger, and the call does not fail. Give amounts a `UInt` type.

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
  assert boolOr(flag, eq(a, b))
  output commitment : Bytes32 := disclose(digest)
  output narrowed : UInt 8 := cast(UInt 8, total)
  output larger : UInt 8 := chosen
end
```

`select` evaluates both arms, so a failing operation in the unused arm still
rejects.

An enum works in circuit inputs and outputs. An enum-typed ledger cell is
[rejected](diagnostics.md#types).

```lean
import Noctium.Frontend
open scoped Noctium

noctium_enum Phase where draft live settled end

noctium_circuit phaseRelation where
  public phase : Phase
  output next : Phase := phase
end
```

## Branches and collections

Use `when` to guard one effect and `if` to choose between groups of effects.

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

Lists, Merkle trees and nested maps sit beside cells, maps, sets and counters.
Create a nested map's parent before inserting into it. Merkle tree depth runs
from 2 to 32.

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

## Loops

A `noctium_witness_circuit` accepts bounded iteration, inferred `let` types and
`prove` in place of `assert`. Loop bounds are fixed at compile time.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_witness_circuit sumBytes where
  public values : Bytes 4
  private offset : UInt 8
  let adjusted := map([values], fun value => add(value, offset))
  prove eq(offset, 0)
  output sum : Native := disclose(fold(cast(Native, 0), [adjusted], fun acc value => add(acc, value)))
end
```

## Host witnesses and private state

`noctium_witness` declares a callback that the host answers.
`noctium_private_state` declares wallet-owned cells. The answer is untrusted
until a `prove` statement constrains it. `stage` proposes a private write,
which the host commits after finality.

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
  prove eq(next, cast(UInt 8, add(previous, uint(1))))
  prove eq(next, expected)
  stage Wallet.saved := next
  output nextCount : UInt 8 := expected
end
```

A successful call here reveals `next` and `previous` through `expected`. The
[complete contract](../../examples/PrivateStateCounter.lean) adds the ledger
entry. Compile it with `--emit ledger --emit witness`.

## Versions and targets

```lean
import Noctium.Frontend
open scoped Noctium

noctium_require_source_api ">=0.1.0, <0.2.0"

noctium_circuit pinned where
  public value : Native
  output result : Native := value
end
```

Files that import this one inherit the requirement. The
[source API guide](../development/source-api-versions.md) explains version
ranges. To pin a profile, add `noctium_require_target` with its name. The
compiler [rejects any other name](diagnostics.md#targets-and-empty-files).

## Capabilities and evidence

Look up a register ID with, for example,
`python3 scripts/query-capability.py compact C-ADT-COUNTER-INCREMENT`. The
result gives the evidence files and the recorded comparison status with
Compact. It says nothing about a Lean proof of the compiled operation.

The records for every ID below were made on the earlier `midnight-ledger-9-zkir-3.2.1` target,
through the [220-capability record](../compatibility/native-220.md). Results
there bind to a recorded revision. The linked pages state any other profile
and the limits of each check.

| Area | Register IDs | Evidence and limits |
| --- | --- | --- |
| Unsigned and field arithmetic | `C-LANG-UINT`, `C-LANG-FIELD`, `C-LANG-CAST` | [Unsigned scalars](../development/native-unsigned-scalars.md) |
| Booleans and selection | `C-LANG-BOOL`, `C-LANG-SELECT` | [Boolean gates](../development/boolean-gates.md) |
| Bytes and opaque values | `C-LANG-BYTES`, `C-LANG-OPAQUE` | [Fixed bytes](../development/fixed-bytes.md), [byte storage](../development/byte-storage.md) |
| Enums and records | `C-LANG-ENUM`, `C-LANG-STRUCT` | [Composite types](../development/composite-types.md), [composite values](../development/composite-values.md) |
| Hashes | `C-STDLIB-PERSISTENTHASH`, `C-STDLIB-TRANSIENTHASH`, `C-STDLIB-SHA512`, `C-STDLIB-KECCAK256` | [Byte hashes](../development/byte-hashes.md), [transient hash](../development/transient-hash.md) |
| Curves and signatures | `C-STDLIB-ECADD`, `C-STDLIB-SECP256K1ECDSAVERIFY`, `C-STDLIB-ED25519VERIFY` | [Foreign operations](../development/foreign-operations.md), [Curve25519](../development/curve25519.md), [signatures](../development/signatures.md) |
| Disclosure | `C-PRIVATE-INPUT`, `C-PRIVATE-DISCLOSURE` | [Disclosure](../development/disclosure.md) |
| Witnesses and private state | `C-PRIVATE-WITNESS`, `C-PRIVATE-STATE` | [Typed witnesses](../development/typed-witnesses.md) |
| Constructors and sealed fields | `C-STATE-CONSTRUCTOR`, `C-STATE-SEALED` | [Constructors](../development/constructors.md) |
| Cells and guarded effects | `C-ADT-CELL-READ`, `C-ADT-CELL-WRITE`, `C-LANG-CONTROL` | [Structured cells](../development/structured-cells.md), [helper branches](../development/native-helper-branches.md) |
| Maps and sets | `C-ADT-MAP-INSERT`, `C-ADT-MAP-REMOVE`, `C-ADT-SET-MEMBER` | [Map removal](../development/native-map-remove.md) |
| Counters and lists | `C-ADT-COUNTER-INCREMENT`, `C-ADT-LIST-PUSHFRONT` | [Counters](../development/native-counter.md), [lists](../development/native-lists.md) |
| Merkle trees | `C-ADT-MERKLETREE-INSERT`, `C-ADT-HISTORICMERKLETREE-INSERT` | [Merkle trees](../development/direct-impact.md) |
| Loops, helpers and generics | `C-LANG-LOOP`, `C-LANG-MAPFOLD`, `C-LANG-FUNCTION`, `C-LANG-GENERICS` | [Iteration](../development/iteration.md), [helpers](../development/named-helpers.md), [generics](../development/generics.md) |
| Modules | `C-LANG-MODULE` | [Modules](../development/modules.md) |
| Contract calls | `C-CONTRACT-INTERFACE`, `C-CONTRACT-CALL` | [Call claims](../development/native-call-claims.md) |
| Events | `C-EVENT-EMIT` | [Standard events](../development/standard-events.md) |

`poseidon2` is a Noctium extension, recorded as `C-NATIVE-POSEIDON` outside
the 220 acceptance rows. The
[private claim](../development/native-localnet.md) exercises it on localnet.

The grammar accepts shielded and unshielded token effects. This guide does not
teach them because their wallet and settlement limits differ by operation.
Start from the [confidential token](../development/confidential-token.md) and
query the matching ID first.
