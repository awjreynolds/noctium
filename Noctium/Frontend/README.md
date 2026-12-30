# From contract text to checked terms

This folder gives a contract its syntax and turns the text into the typed representation in `Noctium/IR`. It decides what an author can write and which message a wrong text gets.

- Types and expressions: the grammar in `Syntax.lean` and the readers in `Surface/`, one for each kind of value, such as numbers, bytes and hashes.
- Contracts, entries, statements and constructors: `Core/`. Its [README](Core/README.md) names each part.
- The way back into Lean: the files `Quote*.lean` turn a checked value into a Lean term, so that a proof can speak about it.
- Names: `AsciiNames.lean` and `ReservedNames.lean`.

## Where to start

Read [Core/README.md](Core/README.md), then follow one statement from its grammar to its lowering. [Add a ledger read](../../docs/add-an-operation.md) shows one operation through every stage.

## What must not change alone

- A new form needs its grammar, its reader and its lowering in one change.
- An assertion text belongs to a check by its place. Keep the number and the order of both lists the same.
- A new field of the representation needs its line in the matching `Quote*.lean`.
- The [language reference](../../docs/language.md) describes what an author can write.
