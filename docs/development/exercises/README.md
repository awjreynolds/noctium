# Proof exercises for outside engineers

These exercises test whether someone outside the compiler team can state and
prove a property with the public documentation. No session has taken place, so
there are no results here. The author, a coding agent, has run every command
below. That does not count as a result.

| Exercise | For | Issue or record |
| --- | --- | --- |
| [A property of the private claim](claim-property.md) | Engineer A | [#100](https://github.com/awjreynolds/noctium/issues/100) |
| [A property of the eligibility registry](registry-property.md) | Engineer B | [#100](https://github.com/awjreynolds/noctium/issues/100) |
| [A new voucher operation](voucher-operation.md) | A pair | [#100](https://github.com/awjreynolds/noctium/issues/100) |
| [A caller and callee from two teams](composition.md) | Two teams | [Composition evidence](../composition-evidence.md) |

## Prerequisites

- macOS or Linux, Git, Bash and Python 3.11 or later.
- [Elan](https://github.com/leanprover/elan#installation). It installs the Lean
  version in `lean-toolchain`, which includes `leanexport`.
- Some practice with Lean proofs. The guide does not teach Lean.
- The [contract guide](../../guide/README.md), the [language page](../../guide/cheat-sheet.md) and
  the [proof page](../proof-registration.md), read beforehand.

Exercises need no wallet, Docker, Rust, network node or private data. After the
first build they work offline.

Start with a full clone. A session uses one commit, named by the organiser.

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
git checkout COMMIT
```

## Commands

Run these from the repository root, one at a time. Replace `claim-property`
with the name on your exercise page and `build/my-exercise` with a new directory.

```sh
python3 -B tests/exercises/exercise.py start claim-property build/my-exercise
python3 -B tests/exercises/exercise.py compile claim-property build/my-exercise
python3 -B tests/exercises/exercise.py compile claim-property build/my-exercise ClaimProperty
python3 -B tests/exercises/exercise.py check claim-property build/my-exercise
```

`start` builds the compiler and imports, then copies the starting files. They
compile, with `sorry` in place of each missing proof. `compile` compiles your
files and lists the lines still to prove. Add a file name to compile one file
against its compiled imports. `check` fails until every `sorry` is gone. Then it:

1. compares your statements and fixed definitions with the starting files;
2. refuses axioms other than `propext`, `Classical.choice` and `Quot.sound`;
3. replays the proofs in an empty Lean kernel;
4. runs `noctium proof check` on the policy, where the exercise has one;
5. compiles your contracts and prints the ZKIR and Impact digests.

To use Lean in an editor or run `noctium` yourself, load the same search path:

```sh
eval "$(python3 -B tests/exercises/exercise.py env claim-property build/my-exercise)"
cd build/my-exercise
```

The `exercise.py` commands still run from the repository root.

Do not move the directory after `start`. You may add imports, definitions and
lemmas. Keep the supplied names and statements. If a fixed statement seems wrong, stop and tell the organiser.

Inside a file which opens `Noctium`, some ordinary Lean words belong to the
contract language, among them `true`, `false`, `entry`, `read` and `member`.
Write `Bool.true` and `_root_.Bool`, and choose other names for variables.

## Session rules

- Do not open `tests/exercises/reference` or `tests/exercises/README.md`. They
  hold the organiser's answers. The rest of the repository is allowed, and the
  proofs of other operations are useful examples.
- The organiser may explain the task and fix the computer. Any help with Lean,
  Noctium or the proof counts as a hint.
- Record every attempt you start, including one you stop.
- Use letters such as A or B for people. Never record a name or an account.

## What to record

Copy [results-template.json](../../../tests/exercises/results-template.json) and fill in one entry per
attempt.

| Field | Meaning |
| --- | --- |
| `exercise`, `participant`, `peopleOnAttempt` | The exercise name, a letter, and how many people worked on it |
| `outsideCompilerTeam`, `leanExperience` | True or false, then `none`, `some` or `regular` |
| `outcome`, `stopReason` | `completed`, or `stopped` with the reason |
| `organiserHints` | How many hints were given |
| `engineeringMinutes` | Time from opening the exercise page to the last check, without breaks |
| `coldCheckSeconds` | `start` plus `check` in a fresh clone which has never been built. This includes building the compiler |
| `incrementalCheckSeconds` | `compile` with your proof file's name after one small edit |
| `coldReplayPassed` | The organiser's replay, described below |
| `diagnosis` | For the two property exercises, the false clause and why |
| `artifactSha256` | For contract exercises, the file names and digests `check` prints |
| `diagnosticsSeen` | How many different error messages you met |
| `unusableDiagnostics` | For each message which did not help: the command, the text and what was missing |

Take the two check times from `time`, with no other build running. A message is
unusable if you had to search the source or ask someone to learn what to change.

Validate the finished file:

```sh
python3 -B tests/exercises/results.py session.json
```

The checker refuses an unfilled template, a missing attempt, a name in place of
a letter and a completed attempt without its measurements. It prints completions
with their denominators. It cannot tell whether a session took place.

## How a result is judged

An attempt is complete when all of these hold:

1. `check` passes on the participant's computer.
2. The organiser copies only the participant's `.lean` files over the starting
   files in a fresh clone on another computer, and `check` passes there. This is
   the cold replay.
3. The organiser reads the property or contract against the exercise page. The
   checker tests examples, and a weak property can still pass them.

The organiser reports completed attempts out of attempts started, per exercise.
Attempts by the compiler team or with hints are listed but do not count as an
unaided outside result.

These exercises prove facts about Lean source. They do not generate a
zero-knowledge proof, deploy a contract or approve one.
