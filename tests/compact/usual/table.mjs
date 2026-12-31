import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export const ROOT = join(import.meta.dirname, '../../..');
export const RECORD = join(ROOT, 'docs/compatibility/compact-side-by-side.json');
export const PAGE = join(ROOT, 'docs/compatibility/compact-side-by-side.md');

export const digest = path =>
  createHash('sha256').update(readFileSync(join(ROOT, path))).digest('hex');

/** Returns the inputs of a record that are not the files of this checkout. */
export const changedInputs = record =>
  Object.keys(record.inputs).filter(path => digest(path) !== record.inputs[path]);

/** Returns which changed inputs belong to a contract: its own files and the shared programs. */
export function changedFor(contract, contracts, changed) {
  const others = contracts.filter(other => other !== contract)
    .flatMap(({ source, twin }) => [source, twin]);
  return changed.filter(path => !others.includes(path));
}

/** Returns why an entry has no level, or null when its evidence is complete. */
export function missing(contract, entry, changed) {
  const evidence = contract.entries[entry];
  if (changed.length) return 'a file changed after the run';
  if (contract.constructor.unlisted || evidence.unlisted) return 'a difference that is not listed';
  if (!evidence.accepted) return 'no accepted call';
  if (!evidence.refused.circuit) return 'no call that the circuit refused';
  if (contract.uncalledChecks.length) return 'a check that no call broke';
  if (!contract.plants.planted || contract.plants.unnoticed.length) {
    return 'a planted difference that no call noticed';
  }
  return null;
}

/** Returns the level that the evidence of an entry gives. */
export function level(contract, entry, changed = []) {
  const reason = missing(contract, entry, changed);
  return reason ? `none: ${reason}` : 'same results, checker';
}

const beside = pair => `${pair.compact} / ${pair.noctium}`;

function row(contract, entry, changed) {
  const { calls, accepted, refused, k, rows, form } = contract.entries[entry];
  const { circuit, host, source } = refused;
  return [`\`${contract.name}.${entry}\``, level(contract, entry, changed), calls, accepted, circuit, host,
    source, beside(k), beside(rows), form];
}

function contractRow(contract) {
  const { name, seconds, lines, plants, source, twin, constructor } = contract;
  const link = (text, path) => `[${text}](../../${path})`;
  const silent = plants.silent.length;
  return [`\`${name}\``, `${link('Compact', twin)} / ${link('Noctium', source)}`,
    `${seconds.compact.toFixed(1)} / ${seconds.noctium.toFixed(1)}`, beside(lines),
    constructor.calls, `${plants.planted - silent} of ${plants.planted}`];
}

const table = (head, rows) =>
  [head, head.map(() => '---'), ...rows].map(cells => `| ${cells.join(' | ')} |`).join('\n');

const escaped = text => text.replaceAll('|', '\\|');

/** Returns the page that shows a record, with no level for a contract that changed since. */
export function page(record, changed) {
  const { contracts, differences, notCopied, compact, seed } = record;
  const entries = contracts.flatMap(contract => Object.keys(contract.entries)
    .map(entry => row(contract, entry, changedFor(contract, contracts, changed))));
  const total = key => differences.map(({ name }) => contracts.reduce((sum, contract) =>
    sum + [contract.constructor, ...Object.values(contract.entries)]
      .reduce((count, part) => count + (part[key][name] ?? 0), 0), 0));
  const counts = total('listed');
  const others = notCopied.map(({ name, compact: form, instead, reason, source, check }) =>
    [name, form, instead, `${reason} Source: [${source.text}](${source.link}).`,
      `\`${check.entry}\` refuses a wrong secret on both sides with "${check.text}".`]);
  const silent = contracts.flatMap(contract => contract.plants.silent
    .map(({ line, plant, text, reason }) => `- \`${contract.name}\` line ${line}, ${plant} in \`${text}\`: ${reason}`));
  return `# Side by side with Compact

Five usual contracts and one small contract, each written in Compact and in Noctium from the same rules. A program makes the same calls to both and compares every answer. It also writes this page, so change the program and not the page.

"Same results, checker" means that both sides gave the same answer to every call in the list, apart from the differences named below. Compact ${compact} ran as the JavaScript that its compiler writes. Noctium ran its source and then its compiled circuit in Midnight's checker. No Compact circuit ran, and there was no proof and no ledger. The calls are a chosen sample: they do not show that no other call differs.

## The entries

The first nine are the usual ones. \`Pausable\` joins them because it has an entry that returns a value and one that emits an event.

In each pair the first number is Compact's. The refusals are Noctium's:

- By circuit: the source refused, and then the compiled circuit refused in the checker.
- Before it: the host refused while it prepared the call, so no circuit ran. An example is a read of a missing entry.
- By source only: the source refused, but the replay could not prepare the call for the circuit. Examples are an argument outside its type, and a sum below the failed \`assert\` that does not fit. These calls say nothing about the circuit.

${table(['Entry', 'Level', 'Calls', 'Accepted', 'Refused by circuit',
    'Refused before it', 'Refused by source only', 'k', 'Rows', 'Noctium form'], entries)}

"Condition repeated" means that the Noctium contract states the condition of an \`assert\` again with \`when\` on a line below it. "Stated once" means that it does not. Compact never needs the repetition.

## The contracts

${table(['Contract', 'Sources', 'Seconds to compile', 'Lines', 'Deployments', 'Planted differences noticed'], contracts.map(contractRow))}

Seconds are the middle of three runs on one Apple computer, without keys, and change from run to run. Lines are counted without blank lines and comments.

## What is compared

After each deployment and each call:

- Accepted or refused, and the text of the \`assert\` that refused.
- Every stored field with every entry of each map, also after a refusal.
- For an accepted call, each public read and write in its order, with the key and the value.
- The returned value. Only \`Pausable.balanceOf\` returns one.
- Each event with its kind and content, in its order among the reads and writes. Only \`Pausable.pause\` emits one.

The calls follow fixed rules: each limit, one below and one above it, a missing entry, a second call, each check broken alone and in pairs, one second around a deadline, each input changed by one and moved to the edge of its type, two inputs of one type swapped, and random calls from the seed ${seed}.

## Differences on purpose

Each other difference makes the check fail.

${table(['Difference', 'Calls', 'What is still compared', 'Reason'], differences.map(({ name, compared, reason }, index) => [name, counts[index], compared, reason].map(cell => escaped(String(cell)))))}

The secret of a caller is a private argument on both sides. A Compact contract often takes it from a witness instead.

A form of Compact that both sides leave out on purpose:

${table(['Form', 'In Compact', 'Used here instead', 'Reason', 'Test'], others)}

\`Mine\` and \`Pausable\` hash the secret alone, in both languages. Midnight's page hashes a label together with the secret, so that the same secret gives another hash in another application. The next step is to add a label on both sides.

## Planted differences

The program changes one line of the Compact contract at a time: it removes a check or an event, moves a limit by one, emits another event, changes a returned value, or swaps two public actions. The comparison must then fail. A removed check or a moved limit must change a verdict or the text of a refusal.
${silent.length ? `\nThese changes make another contract with the same behaviour, so no call can notice them:\n\n${silent.join('\n')}\n` : ''}
## Run it

\`\`\`sh
source scripts/noctium-dev-env.sh
lake build noctium Noctium.Testing
cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-replay
python3 -B scripts/compact_tools.py --install
python3 -B scripts/run-compact-comparisons.py usual-contracts.mjs
\`\`\`

The run fails when its result differs from [the record](compact-side-by-side.json) in anything but the seconds. Then read the difference and write the new record and page with \`node tests/compact/usual-contracts.mjs $(python3 -B scripts/compact_tools.py) --write\`.

A run takes a few minutes and needs the built compiler, so GitHub does not start it. GitHub checks that this page follows from the record. When a contract changed after the run, \`node tests/compact/usual/table.mjs\` writes the page again and takes the level away from its entries, until the next run.
`;
}

if (import.meta.main) {
  const record = JSON.parse(readFileSync(RECORD, 'utf8'));
  writeFileSync(PAGE, page(record, changedInputs(record)));
}
