# Code rules

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

One command checks the code rules. A person, an agent and CI run it the same way, from the root of the repository:

```sh
uv run --project scripts/code_rules scripts/check-code-rules.py
```

It takes seconds and builds nothing. It needs [uv](https://docs.astral.sh/uv/), Git, Ruby and Cargo. Run `source scripts/noctium-dev-env.sh` first if `cargo` is not on your PATH. uv installs the exact tool versions in `scripts/code_rules/uv.lock`. New files count before you add them to Git, except for `unrun-test-file`, which reads only the files that Git tracks.

## Comments in repository code

These contribution rules apply only inside this repository. Noctium ships no wording check with `noctium new`. Authors set their own documentation rules.

Keep ordinary comments out of compiler and runtime code. Put gaps in failing checks or issues. Use a guide for design choices, history and implementation details.

The ban covers Lean, Rust, TypeScript, JavaScript, Python, shell, Swift, Kotlin, YAML, C, C++, Ruby and HTML. It also covers shell code in a workflow step, and Lean, Python, JavaScript and shell code in a shell heredoc.

The check stops when it meets a file that it cannot read. A code file must be UTF-8 text with one of the endings in `scripts/code_rules/sources.py`. The same file lists what no rule reads:

- `.bin`, `.compact`, `.hex`, `.license`, `.lock`, `.md`, `.modulemap`, `.params`, `.patch`, `.pbxproj`, `.png`, `.sha256`, `.state`, `.svg`, `.txt`, `.verifier`, `.xcscheme`, `.zip` and `.zkir`
- `.gitattributes`, `.gitignore`, `CODEOWNERS`, `LICENSE` and `lean-toolchain`

`.json` and `.toml` files count as data. Only the rules for records and for Cargo features read them. For another ending, write rules first. If it holds no code, add it to both lists.

These stay allowed:

- shebang, SPDX and copyright lines
- one optional sentence immediately above any Lean `def` or Rust `fn`, including private functions. Every [listed core function](../review/core-promises.txt) requires one. Use `/-- Returns the balance or refuses an unknown account. -/` or `/// Returns the balance or refuses an unknown account.` State what the function returns, changes or refuses for its inputs. End with a period. Use one line of at most 140 characters including indentation and delimiters. Leave no blank line, attribute or second doc between the sentence and the function.
- ordinary comments, one module overview (`/-! ... -/`) and declaration documentation (`/-- ... -/`) for contracts in `examples/` and in repository starter projects (`Contract.lean` beside `Brief.json`). Explain purpose, authority, disclosure and refusals. Record known risks in `Brief.json`. The linter recognises contract and circuit blocks by their declarations and matching indentation. Helper functions still follow the function rule. The grammar determines which positions accept documentation.
- the expected message of `#guard_msgs`
- text that a tool requires: the version after a pinned action, `# shellcheck source=`, and `@ts-expect-error` in a test

The checker looks for excuses before applying exceptions. No check recognises every excuse. The reviewer decides by comparing the brief, tests and code. “Accepts every caller” describes a public faucet or a missing permission check.

Use the reason field of a tool when it has one: `#[allow(dead_code, reason = "...")]`, `#[ignore = "..."]`.

The Rust private-doc rule checks declared visibility. Restricted types also make their public fields and methods private for this check when the type and its plain, named impl share a scope in one file. The rule does not resolve module paths, reexports or generic impl targets.

The base comparison checks new docs under `Noctium/` and `runtime/src/`. Existing violations count against each file’s baseline. The comparison matches identical documentation across files once per removal. Listed promises take priority over copies. Rust and Lean block comments must match through the closing delimiter. Generated Rust bindings neither supply nor receive move credit.

## The rules

| Rule | What it refuses | The harm |
| --- | --- | --- |
| `comment` | a comment, a string that stands alone, a second module text | it excuses a gap |
| `partial-call-reset` | manually clearing only some of the six call effects | uncleared call effects can survive the reset |
| `positioned-name` | using source positions in generated names | use a fresh binder instead |
| `call-without-origin` | `proved.native()` passed to a test helper that takes the whole proof | the client refuses a call without the state it was proved from |
| `plan-input-codec` | decoding initial or deferred inputs outside `plan_input_value` | plan inputs can bypass the declared codec |
| `stale-impact-plan` | an Impact plan without schema 2 and `circuit.sharedBindings` | stale plans can use an obsolete representation |
| `finality-height` | a finalized head hash paired with another height | the record can identify the wrong finalized state |
| `function-doc` | a misplaced, stacked, long or multi-sentence public function doc | the promise is hard to check |
| `private-doc` | documentation on a private item or inside a function outside the exceptions above | it is a comment in another form |
| `excuse` | "for now", "not yet", TODO and the like in documentation or a reason | the gap stays open |
| `unproved` | `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, no kernel check | a claim that nobody proved |
| `outside-kernel` | `partial`, `unsafe`, `implemented_by`, `extern` in `Noctium/` and `proofs/` | no theorem covers what runs |
| `second-write` | any use of `IO.FS`, a file handle or `IO.Process` in the compiler, except one `createDirAll` and one `writeBinFile` in `Noctium/Compiler.lean`. `WRITERS` in `scripts/code_rules/lean.py` lists the programs that write for other reasons | a file could reach the output without the final check |
| `silent-default` | a catch-all such as `\| _ =>` in a function that `COMPLETE_MATCHES` in `scripts/code_rules/lean.py` lists, or a listed function that is gone | a new effect gets an answer that nobody chose |
| `proof-budget` | more `maxHeartbeats`, counted in thousands per file. No limit counts as 1,000,000 | proofs get slower until nobody runs them |
| `suppressed-check` | `allow` without a reason, `noqa`, `@ts-ignore`, `any`, `linter.* false`, `ast-grep-ignore` | a tool stops looking |
| `swallowed-error` | an unused `Result`, `\|\| true`, `set +e`, an empty `catch`, a broad `except`, `continue-on-error` | a failure looks like success |
| `lost-name` | a Python name that is defined twice or never | the first of two equal tests never runs |
| `shell-warning` | a ShellCheck warning | a failed command goes unseen, or a word splits |
| `panic` | `unwrap`, `expect`, `panic!` in the runtime outside tests | one bad input stops the host application |
| `skipped-test` | a test that can skip itself | it looks green and checks nothing |
| `unrun-test-file` | a test file that no workflow step runs. [run-other-tests.py](../../scripts/run-other-tests.py) runs Python and Node files that no step names | it breaks and nobody sees it |
| `unrun-test` | a Rust test that no job runs and no program in `startedBy` starts, also when a list gives the reason | the same |
| `either-outcome` | a Rust test with `if let Ok(..) = call { assert }` and no `else`, or an empty `Err(_) => {}` beside an assertion | it passes when the call fails and when it works |
| `ledger-name` | a Rust test on `FakeChain`, a scripted node or `LedgerState::new` whose name says finalized, localnet, ledger, node or on_chain | a reader takes it for a run on a real ledger. Put `fake`, `scripted` or `in_memory` in the name |
| `unknown-feature` | a Cargo feature that no crate has, in a workflow, a script or the SDKs | the command fails, and the tests after it never run |
| `unpinned-rust` | `cargo build` and other build commands without `+1.100.0` in a workflow or a release script | the machine's default compiler builds the package, and nobody knows which one |
| `vague-refusal` | `assert.throws(call)`, `assert.throws(call, TypeError)`, `assert.throws(call, "text")`, `assertRaises(ValueError)` without a look at the error | the test passes for the wrong reason |
| `crash-as-refusal` | `returncode != 0`, `status > 0` or `if command > log; then exit 1` as the sign of a refusal, or a JavaScript `catch` that answers `refused` without a look at the error | a crash or a typing mistake passes for a refusal. Require exit code 1, in shell with `refused` from `tests/refused.sh`. In a `catch`, name the expected error and throw every other |
| `stand-in` | a mock or simulator in a script that is no unit test, or in a record that says it is live | it is no evidence |
| `comparison-evidence` | a comparison with Compact's in-process runtime that writes to an `evidence` path, or whose result does not say what it is | a comparison in Compact's in-process runtime passes for release evidence |
| `formatted-output` | a Rust module path points to a generated binding | cargo fmt rewrites the compiler output. Use `include!` instead |
| `relabelled-record` | a changed record of a run without a mark of a new run, compared with the merge base | an old result passes for a new one |
| `unmarked-record` | a record of a run without a time, commit, run or transaction, except a Lean report that a proof script pins | nobody can tell whether it is new |
| `family-import` | a file of one expression family that imports another family, a shared file that imports one, a file there without a family, and a file below a family or a shared file. The families are the modules that `Noctium/Frontend/Surface/Tree.lean` imports. Only the two shared files may import that tree | one form then needs several families to understand, and Lean no longer names each place that misses a case |
| `syntax-walk` | a pattern over the raw syntax of an expression outside `Noctium/Frontend/Surface/` | a second reader answers a new form with its default, and Lean does not name it |
| `internal-reach`, `stale-internal-user` | an import of an internal module, or a name in an `Internal` namespace, outside its folder and the users in `scripts/code_rules/internal-modules.json`. An entry that nobody needs | many small files that all reach into each other are no better than one large file |
| `oversized-file` | a hand-written source file over 50,000 bytes. The count is the size in bytes | an agent cannot load it in one read, so it works from a part and misses the rest |
| `wrong-import` | a Lean import against [the layers](#layers-of-the-lean-code) that is no named exception | a change in one area reaches another that should not know it |
| `stale-import-exception` | a named exception that no import needs | the same wrong import could come back unseen |
| `unplaced-module` | a module of `Noctium/` without an area | no direction applies to it |
| `proof-imports-test` | a file in `proofs/` that imports `tests` or `scripts`. The count is the number of such imports | a changed test breaks a proof |
| `private-reach` | a Lean file that opens a private name of another module. The count is the number of names and routes | `private` protects nothing, and a renamed helper breaks a distant proof |
| `unpublished-version` | what `check-midnight-versions.py` refuses | we name a version that does not exist |

The command also runs `check-refusal-guards.py` and `check-bare-refusals.py`. They refuse vague Lean and Rust refusal tests. `check-runtime-suites.py` stays a separate check. It asks for a reason and an owner for each Rust test that no job runs, and `unrun-test` counts those tests. A job that a person starts counts as a job.

## Size of a source file

The limit is 50,000 bytes for every code file that the rules read. [The design](../designs/source-file-size.md) gives the reason and the way to divide a file. Compiler output, known by its whole first line, and data files have no limit.

- A new file over the limit fails.
- A listed file may only shrink. `--base` compares its size with its size at the merge base. The number in the list is the size at which it joined and stays, so two branches that change the same file do not both change that number. When the file is under the limit, `--update` removes the entry.
- With `--base`, no listed file may be larger than at the merge base, and no new file may join the list, even when another file shrank.
- One exception: a division can leave a part over the limit, because one definition is that large. Name it in `scripts/code_rules/divided-files.json`, as `{"old/file.rs": ["new/part.rs"]}`. What is left of the old file and its listed parts must together be smaller than the old file was. A rename alone is refused.

Never shorten names or join lines to pass. Move one concept to its own file.

## Layers of the Lean code

The check reads the import lines of every Lean file, with the letters that Lean allows in a name. An import line that it does not understand stops it. Each module of `Noctium/` belongs to one area. `AREAS` in `scripts/code_rules/lean_coupling.py` lists them. Give a new module an area there.

Read the following order from earliest to latest. Each area imports only its own modules or earlier ones. The check follows imports through local modules, including modules outside the named areas.

1. Base, IR, Semantics, audit API (`Noctium.Verification`)
2. Helpers, Backend, Verification proofs
3. Witness, Frontend, Authoring, the `Noctium.Frontend` umbrella
4. Compiler (including Compile, Cli and Testing), the `Noctium` root
5. contracts, examples, proofs, tests, scripts

Backend also excludes Helpers. Witness, Frontend, Authoring and the frontend umbrella exclude Backend and Verification proofs. Compiler excludes Verification proofs. Put fixtures shared by proofs and tests in `contracts/`. Keep guards and negative checks in `tests/`.

Only a named exception stops traversal along its exact edge. Other paths to the same area still count.

`scripts/code_rules/import-exceptions.json` names each import that may stay until its repair. Another import in the same file fails. When you repair one, take it out by hand, because a stale exception fails. With `--base`, a new exception fails.

Two counts in the list of known hits may only shrink:

- `proof-imports-test` counts the imports of `tests` and `scripts` under `proofs/`.
- `private-reach` counts the private names that a file opens, each name once for each command. It also counts each place that builds a private name: `mkPrivateName`, `mkPrivateNameCore`, `privateToUserName?`, `privateHeader`, `openPrivate`, `import all` and `_private`. A walk through the declarations of an environment counts too, because it can find a private one by its name: `.constants` of an environment, and `.header.moduleData`. Each script that does this has its own entry. The check finds the commands by their definition: an `elab`, `macro` or `syntax` whose body does one of these. So a new command counts from its first use. Its list of names ends at the next command. If the check takes an unknown command word for a name, add the word to `COMMAND_WORDS`.

A listed file that grows fails, also with `--base` when another file shrank. With `--base`, no new file may join these counts. When you divide a listed file, name its parts in `scripts/code_rules/divided-files.json` and move its count by hand. The parts together must not count more than the file did.

List the names that a file opens:

```sh
uv run --project scripts/code_rules scripts/check-code-rules.py --show private-reach proofs/
```

### Internal names of a divided module

An import rule alone does not hide a helper, because Lean passes imports on: a file that imports `Noctium.Backend.Zkir` also sees the public names of every module below it. So the parts of a divided module put their shared helpers in the namespace `Internal` of that module, such as `Noctium.Backend.Zkir.Internal`. `scripts/code_rules/internal-modules.json` lists the module, its namespace and its other users. `Noctium.Witness.Semantics` is divided this way. `Noctium.Backend.Zkir` is listed with the `Reuse` proofs and tests that open its helpers, and with `ReuseStrip`, which copies them and strips the namespace from their names. A folder that also holds modules for everybody names them under `public`. Such a module may use internal names and must not declare one. Each divided folder has a `README.md` with one line for each part. `tests/test_divided_folders.py` fails when a part has no line.

`internal-reach` refuses, outside the module, its folder and the listed users:

- an import of a module in the folder
- a name with the part `Internal`, also in `open` and after `open Noctium.Backend.Zkir`

It also refuses an `Internal` namespace that is not listed, and `export` of internal names everywhere, because that makes them public. A user that needs nothing internal fails as `stale-internal-user`. The first division may name its users. With `--base`, that list may only shrink afterwards.

The check reads names. It does not see an internal function that a public definition, a macro or a `simp` set passes on. A short name such as `Internal.helper` can mean every folder that the `namespace` and `open` lines of the file lead to. Each of them must admit the file, otherwise write the full name. The check does not follow where a `namespace` or an `open` ends.

## Undefined names in JavaScript and TypeScript

A line that uses a name which nothing defines stops only when it runs. A worker that runs in Chrome alone can keep such a line for a long time. This check reads every `.js`, `.mjs`, `.cjs`, `.ts`, `.cts`, `.mts`, `.jsx` and `.tsx` file with the TypeScript compiler of the SDK and reports those names:

```sh
npm ci --prefix sdk/typescript --ignore-scripts
node scripts/check-unbound-names.mjs
```

- It allows the global names of Node. A file listed as a browser file may also use the browser names in the script. Add a name or a file there when a new browser file needs it.
- It reads a fragment together with the worker that a replay adds it to.
- It does not read scripts inside HTML pages, or programs written as text inside other files.
- It does not see a Node name such as `process` in a file that runs only in a browser.

## Comparisons with Compact

A program in `tests/compact/` that runs Compact's JavaScript makes no proof and calls no ledger. Its result must carry this field, at the top or in the object that holds the comparison:

```json
"comparison": "Compact JavaScript, without proof and without ledger"
```

A record under `tests/` that names such a program needs the field. So does the source of a program that writes to a path from its arguments or the environment. The program writes the field when it runs. Do not add it to a record by hand.

## Records of runs

A record in `docs/development/`, `docs/compatibility/native-*.json`, or a JSON file under `tests/` or `sdk/` whose name says evidence, receipt, readback, replay, comparison or observation, comes from a run. Do not edit it by hand. Compare your branch before you hand it off:

```sh
git fetch origin
uv run --project scripts/code_rules scripts/check-code-rules.py --base origin/main
```

A local `main` can be old, and then the comparison is wrong. The list of known hits is compared with it too. CI does the same for a pull request. No list of known hits excuses `relabelled-record`.

- A changed value needs a changed mark in the smallest object around it that has marks: a time, a duration, one of our commits, a run ID, a transaction, block or contract, or another measured number. The commit of a tool, a version number and the size of a pinned file are no marks.
- A removed value is a change too. Another number is no mark for it, because a failed case can go together with its count. It needs a new time, duration, commit, run ID, transaction, block or contract.
- A removed item of a list needs such a mark outside its list too. A new mark in another item shows only that this other item ran again.
- A renamed or copied record is compared with the old one.
- A record without marks is refused when only names, versions, digests or commands changed. The program that writes it must first add a time or a commit.
- A Lean report that lists axioms needs no mark when a script in `scripts/proofs/` pins its SHA-256. The replay makes the same report again and compares it.
- To correct a claim without a new run, set the `status` of the entry to `needs evidence`. The values in such an entry may change or go.

## Rust function length

From `runtime/`, run `cargo clippy --locked --workspace --all-features --lib --bins`. The Rust function length job runs this command on pull requests changing Rust files. Clippy counts up to 100 lines of code per function, excluding blank lines and comments. Clippy checks production libraries and binaries and skips test targets. The job then runs `cargo +1.100.0 check --locked --workspace --all-features --all-targets`, so a test that does not compile stops the pull request.

[check-clippy.sh](../../scripts/check-clippy.sh) refuses every Clippy warning. It checks production with all rules, then all targets with all rules except the length of a function.

Keep an exception on the function with `#[expect(clippy::too_many_lines, reason = "...")]`. Give the reason for keeping the operation together. An unused expectation fails the build.

## File locks in Rust

The same command refuses `lock`, `lock_shared`, `try_lock` and `try_lock_shared` of `std::fs::File`. Use `FileLock` in `runtime/src/localnet_store/file_lock.rs`, which gives the lock back when the process that took it drops it. A forked child that drops its copy leaves the lock with its parent. Closing the file is not enough. A child process that another thread starts has a copy of every open file until it runs its program, and the lock stays held until that copy closes too. `runtime/clippy.toml` lists the refused methods. When an entry for `try_lock` or `try_lock_shared` goes, the expectation in `FileLock` fails the build.

## Known hits

`scripts/code_rules/known-hits.json` has one line per file with the number of hits that existed when a rule came. The list may only get shorter. One entry came later: `runtime/examples/hostile_wires/planting.rs` uses `MockProver`. It evaluates the gates, lookups and copies of the unchanged pinned circuit on chosen cell values. It makes no proof and stands in for nothing.

- A new hit fails, with its place and what to do.
- A repaired hit must leave the list. Run the command with `--update`. That never raises a number.
- When you rename or split a file, move its numbers by hand. The reviewer sees the change.
- With `--base`, the total of a rule may not be higher than at the merge base. Only a rule that is new since then may bring hits. If the merge base has no list, the check prints `NOT COMPARED` and the totals start with your list. A rule that now sees more needs its new hits repaired in the same change.
- Only a joint merge of older branches makes a new list. Delete the file, run `--update`, and compare the totals with the branches. For `--base`, use `origin/main` after `git fetch`.

List the hits of one rule, below a path if you like:

```sh
uv run --project scripts/code_rules scripts/check-code-rules.py --show swallowed-error runtime/
```

## Add a rule

Add a rule when a mistake can come back and a tool can see it. Name the harm it prevents. A rule for taste does not belong here.

1. Look at the hits first. Many false hits mean that the rule is wrong.
2. Write it for [ast-grep](https://ast-grep.github.io/guide/rule-config.html) in `scripts/code_rules/rules/`. Rules for Lean are in `lean.py`, on a scanner for comments and strings. End the rule ID with the language. A condition that several rules share is in `scripts/code_rules/utils/`.
3. Add the harm and the remedy to `RULES` in `scripts/check-code-rules.py`.
4. Add an example that must be refused and one that must pass to `tests/test_code_rules.py`. Break the rule and see the test fail.

```sh
uv run --project scripts/code_rules python -B tests/test_code_rules.py
```

The directions and the two counts have their tests in `tests/test_lean_coupling.py`.

## What the rules cannot see

- The place of a module in `AREAS` is a choice of the reviewer. The check refuses a module without a place, but it does not see a wrong place unless one of its imports then breaks a direction.
- `private-reach` knows an environment by `getEnv`, `importModules` or the type `Environment` in the same file. It does not see one that a function without a type receives, as in `fun env => env.constants.toList`.
- `private-reach` does not count `reuse_free`, which copies private lowering helpers to public names. It does not see a command whose private name comes from a helper function other than `openPrivate`, but it counts that helper function.
- The list counts hits per file. One comment that replaces another does not show.
- Comments in Compact, TOML and Lake files that are not Lean are not read. Code inside a string of another program is not read, except in heredocs.
- A public item can still carry a poor text. The word list finds only common excuses.
- `let _ = call()` counts for every call, because the check does not know the types.
- `startedBy` in `docs/compatibility/runtime-suites.json` names the program or live recipe that starts a test on a node. `check-runtime-suites.py` refuses a file that does not name the test, or names it only in a comment or a skip list. The check reads the text and does not see whether the program uses the name. It also does not show that a run passed. See the receipt of the run.
- `silent-default` reads only the listed functions, and does not see a catch-all inside a tuple of patterns. A match on syntax always needs one. `tests/SyntaxFormCoverage.lean` compares the forms of the parser with those that each syntax function names.
- `unrun-test` reads the crates in the `runtime/` workspace. Rust tests elsewhere, as in `scripts/proofs/native/`, are not counted.
- `ledger-name` reads the test function only. A fake ledger behind a helper function does not show.
- `either-outcome` does not know that an earlier line checked the result. Use `match` with both outcomes there.
- `unknown-feature` does not follow a variable, but it reads the text given to a variable named `features`.
- `comparison-evidence` finds a record by the name of its program in the text. It reads `tests/`, not the receipts in `docs/development/` that also cite a comparison.
- `relabelled-record` believes a mark. It cannot tell that somebody typed a new date by hand.
- `relabelled-record` pairs named list items by name. Removing a case from a list or a keyed object requires a new mark outside the cases. Unnamed list items still pair by position after exact matches.
- A record without marks may lose its meaning in other ways: a changed result passes there. Text and binary records are not compared.
- A record that is deleted as a whole is not reported.
- `stand-in` refuses a record only when it names the stand-in.
