# Decisions for design review

These are review criteria. Some describe planned changes. The current tree still has two source forms and a separate project runner.

## Language and artifacts

Use one statement language for circuits, functions and entries so authors learn one set of rules. Retire the parallel circuit grammar and keep the witness-capable form.

Use ordinary comparison, equality and arithmetic operators so expressions read the same in entries and functions. Avoid a second vocabulary of operator calls.

Carry enum, Maybe, Either, vector and tuple types into storage so authors retain their declared shapes. Avoid requiring hand-written scalar encodings.

Require a message on each assertion so an author sees which rule failed. Reject anonymous assertions.

Keep one typed representation behind the syntax. Stop before wider unification if the typing trial fails, since two implementations behind one syntax would still drift.

Put the circuit in its entry at the final language step so the call reads in one place. Share calculations through functions and review shared input declarations before removing separate circuits.

Start state at Compact defaults when the constructor is absent so every deployment has a defined initial state. Reject arbitrary deployer choices.

Reject out-of-range values and nonzero trailing bytes on deserialization so invalid encodings do not become valid inputs by truncation.

Use one tree form for nested state so depth does not dictate the value type. Reject a separate spelling for each depth.

Test only emptiness for list emptiness and default-head operations because a length calculation adds work the result never uses.

Use persistent hashes for stored values after measuring cost so commitments survive transient representation changes. Keep transient hashes out of durable state.

Use one plan version with sharedBindings always present so readers have one schema. Reject parallel formats selected by the presence of bindings.

## Tools and evidence

Keep typed lowering and specifications in Lean for kernel review and native execution in Rust for Midnight integration. Reject a second compiler in the host.

Expose one noctium command backed by versioned files so other tools compose through stable inputs. Fold the separate project command into the main tool and leave out a plugin runtime.

Ship an installable command with its runtime so projects work outside the source checkout. Remove reliance on Python scripts and debug binaries in the product path.

Add internal extension points only for concrete needs such as hardware signing. Keep a standard contract library in a separate later project so the compiler release does not imply a token audit.

Share contracts and proof helpers through Lean packages. Record exact package versions and digests because imported code runs during compilation. A source file alone omits executable dependencies.

Distinguish kernel claims, byte replay, proof verification and finality because each answers a different question. Reject a single pass flag for all four.

Accept different witnesses satisfying the same rule because a relation need not have a unique solution. Use valid alternatives as positive controls and reject violations of the rule.

Count exercised, refusal-only, uncalled and unsupported operations separately because one successful scenario says little about the rest of a contract.

Keep developer traces private and support offline work because witness inputs belong to the developer. Reject mandatory telemetry and hosted verification.

## Delivery

Target Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2 on local networks so the preview has one reproducible target. Exclude public deployment claims.

Support one Midnight profile per release so an unknown target fails explicitly. Reject silent fallback and avoid version numbers resembling unpublished upstream releases.

Qualify macOS arm64 and Linux x86_64 first to limit the release matrix. Direct Windows users to WSL instead of claiming a native build.

Start the closed trial with installation, typed cell tests and a guide an outsider follows unaided. Defer a general deployment command until collection replay, proof and bindings work together.

Require a project rule, dishonest-prover check, real offline proof, signed release checks and outside trials before a research preview. A successful build alone leaves those claims untested.

Pause public Swift, Kotlin and C/C++ work through 1.0 to concentrate qualification on the developer path. Preserve those sources and maintain the shared ABI used by Node, browser and tooling.

Require a measured human review path before compiler review and 1.0. Keep the first trial focused on developer usability instead of waiting for a full audit.

Require an outside developer to reach an audit handover from an empty directory before a paid review. An internal walkthrough misses undocumented setup.

The tool project owns compiler evidence and independent review. Contract authors own intent, keys, operation and contract audit because the compiler cannot choose a business policy.
