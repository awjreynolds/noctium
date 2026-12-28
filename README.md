# Noctium

Noctium is a compiler, written in Lean 4, for smart contracts on Midnight.

You write a contract in Lean. For each ledger entrypoint, Noctium writes two files for Midnight: a circuit (ZKIR) and a ledger plan (Impact). You can prove rules about the contract in the same project.

This is a research preview. It targets Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2 and runs on local networks only. Nobody outside the project has reviewed it.

[How it works](docs/compiler.md) · [Write a token](docs/guide/README.md) · [What you have to trust](docs/trust.md) · [Documentation](docs/README.md)

![The compiler has eight stages, from the contract text to a circuit file and a ledger plan file. Each stage carries the word Proved, Checked after or Tested. A separate check compares the typed contract with the circuit file.](docs/assets/compiler.svg)

[Each stage, with its code and its gaps](docs/compiler.md#the-stages)

## The main theorem

No proof covers the whole compiler. Instead, a check reads the finished circuit file and compares it with the contract. The theorem [`iff_source`](proofs/EffectCallExact.lean) says what it means when the check passes:

```lean
theorem iff_source (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔ Called decls call ctx state out
```

The circuit accepts exactly the calls that the typed contract accepts, whatever values a prover chooses. "Accepts" refers to our Lean model of ZKIR and the ledger, not to Midnight's code. The compiler does not run this check today. A [script](docs/compiler.md#run-the-check) runs it on 31 entrypoints, and a weaker form on two more. [Terms and assumptions](docs/compiler.md#the-main-theorem)

## One example

This circuit takes two private 8-bit numbers and a public sum. It accepts only when the sum is right.

```lean
noctium_circuit boundedRelation where
  public expected : UIntRange 511
  private left : UInt 8
  private right : UInt 8
  let sum : UIntRange 511 := add(left, right)
  assert eq(sum, expected), "sum does not match expected"
  output result : UIntRange 511 := expected
end
```

The [whole file](examples/BoundedScalars.lean) adds a contract that writes the result to the ledger. [More examples](examples/README.md)

## Build it

1. Install Git and [elan](https://github.com/leanprover/elan#installation). Elan installs the right Lean version.
2. Get the source.
3. Build the compiler.
4. Compile the example.

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
lake build
lake exe noctium compile examples/BoundedScalars.lean --output build/bounded
```

The folder `build/bounded` then holds the circuits, the ledger plan and a list of the files. Compile only source that you trust, because Lean runs code while it compiles. Proofs and transactions also need the [Rust client](docs/development/native-client.md).

## Limits

- The whole-call check covers a [listed set of operations](docs/compatibility/compositions.md#state-effects). Comparisons with `<` and `<=` are not in it.
- The main theorem is about our model of the ledger, which lacks [two size limits](docs/trust.md#our-models-of-midnight). We have not yet shown that no accepted contract reaches them. A repair is under way.
- Nothing proves that the typed contract says what the text says.
- Midnight's prover, hash functions and ledger are assumed to work.
- Noctium uses [40 of 44 current ZKIR instructions](docs/compatibility/comparison.md#pinned-zkir-4-instruction-inventory). The other four check proofs inside a circuit.
- 0 of [220 listed capabilities](docs/compatibility/native-220.md) have accepted evidence for the current target. Earlier results must be repeated first.
- Swift, Kotlin and C/C++ hosts are [paused](docs/development/paused-hosts.md). Rust and [TypeScript](docs/development/web-witness-sdk.md) hosts are active.

## Read on

[Main theorems](docs/proofs.md) · [Roadmap](docs/ROADMAP.md) · [Comparison with Compact](docs/compatibility/comparison.md) · [Contribute](CONTRIBUTING.md) · [Report a security problem](SECURITY.md) · [MIT license](LICENSE)
