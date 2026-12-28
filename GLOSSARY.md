# Noctium glossary

The words that these pages use for contracts, the compiler and Midnight.

## Midnight

**Ledger**: Midnight's public record of contract state and transactions. A version of the ledger fixes its rules. Noctium targets Ledger 10.1.0.0-rc.2.

**ZKIR**: Midnight's format for circuits. The name is short for zero-knowledge intermediate representation. Noctium writes ZKIR 4.0.0-rc.2.

**Impact**: Midnight's instructions for reading and changing ledger state. The ledger runs them. ZKIR is separate.

**Compact**: Midnight's own language for smart contracts. Noctium does not use its compiler.

**Target profile**: the file that names one set of Midnight versions, such as [the current one](profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json).

## Contract

**Contract**: ledger state, a constructor and the entrypoints that may change the state.

**Typed contract**: the contract as a Lean value, after Lean has read the text and checked the types. The compiler and the theorems start from this value.

**Entrypoint**: one operation that a user can call.

**Circuit**: a fixed list of constraints over inputs, private values and outputs. A proof shows that some private values satisfy them all.

**Effect**: one declared read or change of ledger state. An effect is not a constraint of the circuit.

**Helper**: a function written in the contract language. The compiler turns it into constraints and effects.

**Public input**: a value that everyone can see and that the proof is bound to.

**Witness**: a private value that the prover supplies. It must stay out of public outputs unless the contract discloses it.

**Disclosure**: the word `disclose` in a contract. It permits one private value to become public.

**Commitment**: a value that fixes some data without showing it.

**Nullifier**: a public value made from private data. The ledger stores it to refuse a second use.

## Compiler

**Elaborate**: turn the contract text into the typed contract.

**Lower**: turn the typed contract into circuit rows and a ledger plan.

**Row**: one instruction of a circuit file.

**Ledger plan**: the file that tells the host which Impact instructions to prepare. Its name ends in `.impact.json`.

**Gate**: the test inside the compiler that every circuit must pass before it is printed.

**Whole-call check**: a program that compares a typed entrypoint with the bytes of its circuit. The compiler does not run it today. See [the main theorem](docs/compiler.md#the-main-theorem).

**Host**: the program that runs a call for a user: it prepares the private values, makes the proof and sends the transaction.

**Transcript**: the public values and ledger instructions of one call. The proof is bound to them.

## Evidence

**Proved**: a Lean theorem covers every input in its stated scope.

**Tested**: examples and planted faults only.

**Replay**: a script that repeats a proof or a run and compares the result.

**Capability row**: one line of the [list of 220 capabilities](docs/compatibility/native-220.md). It counts only after its checks ran for the current target and a second reader accepted them.
