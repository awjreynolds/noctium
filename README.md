# Noctium

Noctium is a compiler, written in Lean 4, for smart contracts on Midnight. You write a contract in Lean and can prove rules about it. By default, the compiler writes a circuit (ZKIR) and a ledger plan (Impact) for each ledger entrypoint.

- **No independent audit.** Use test data only.
- **No main network.** Target: Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2, for local networks only.
- **No proof of Midnight.** Its circuits, proof system and ledger are assumed to work.
- **Research.** One maintainer works on it with AI assistants.

**Start here:** [build it and compile one example](#build-it). Then [prove a rule](docs/guide/proof.md). Know Compact? [From Compact](docs/guide/from-compact.md).

[How it works](docs/compiler.md) · [Write a token](docs/guide/README.md) · [What you have to trust](docs/trust.md) · [Roadmap](docs/ROADMAP.md) · [Documentation](docs/README.md)

## The aim

In an AI-native world, people keep control through specification and verification. A person writes and accepts the rules. AI writes the contract and its proofs and is never trusted. Lean and the compiler check.

- **Works today:** Lean checks a proof about the contract source, whoever wrote it. A script compares selected circuits with their source.
- **Still an aim:** one contract taken through every step, with this comparison inside the compiler.

![Eight compiler stages, each marked Proved, Checked after or Tested.](docs/assets/compiler.svg)

## The main theorem

No proof covers the whole compiler. A check compares a finished circuit with the contract. The theorem [`iff_source`](proofs/EffectCallExact.lean) says what a pass means:

```lean
theorem iff_source (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔ Called decls call ctx state out
```

Under these assumptions, the circuit has a satisfying witness whose ledger instructions run exactly when a typed contract call succeeds with the same input streams, encoded next state, events and returned values. "Accepted" refers to our Lean model of ZKIR and the ledger, not Midnight's code. noctium compile does not run this check. noctium test runs it. A [script](docs/compiler.md#run-the-check) runs it on 31 entrypoints. The check refuses two more, which read the block time or the contract address. They pass a weaker check with one more assumption. [Terms and assumptions](docs/compiler.md#the-main-theorem)

## One example

This circuit takes two private 8-bit numbers and a public sum. It accepts only the right sum.

```lean
noctium_circuit boundedRelation where
  public expected : UIntRange 511
  private left : UInt 8
  private right : UInt 8
  let sum : UIntRange 511 := add(left, right)
  assert sum == expected, "sum does not match expected"
  output result : UIntRange 511 := expected
end
```

[Whole file](examples/BoundedScalars.lean) · [More examples](examples/README.md)

## Build it

Install Git and [elan](https://github.com/leanprover/elan#installation), which installs Lean. Then:

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
lake build
lake exe noctium compile examples/BoundedScalars.lean --output build/bounded
```

The folder `build/bounded` then holds the circuits and the ledger plan. Compile only trusted source: Lean runs its code. Transaction proofs need the [Rust client](docs/development/native-client.md).

## Limits

- The check covers a [listed set of operations](docs/compatibility/compositions.md#state-effects). It does not cover all our example calls.
- Our ledger model leaves out [gas and the stack limit](docs/trust.md#our-models-of-midnight).
- Nothing proves that the typed contract says what the text says.
- The local node runs an older ledger than the target.
- 0 of [220 listed requirements](docs/compatibility/native-220.md) have accepted evidence for the target. This counts evidence, not failed tests.
- Rust is the working host. [TypeScript](docs/development/web-witness-sdk.md) needs new live runs. Swift, Kotlin and C/C++ hosts are [paused](docs/development/paused-hosts.md).

[Main theorems](docs/proofs.md) · [Comparison with Compact](docs/compatibility/comparison.md) · [Contribute](CONTRIBUTING.md) · [Report a security problem](SECURITY.md) · [MIT license](LICENSE)
