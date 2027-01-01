import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { ROOT, changedInputs, ledgerInventory } from './inventory.mjs';
import { PLANNED } from './planned.mjs';

export const RECORD = join(ROOT, 'docs/compatibility/compact-side-by-side.json');
export const LEDGER = join(ROOT, 'docs/compatibility/compact-ledger.json');
export const PAGE = join(ROOT, 'docs/compatibility/compact-side-by-side.md');

/** Returns which changed inputs belong to a contract: its own files and the shared programs. */
export function changedFor(contract, contracts, changed) {
  const others = contracts.filter(other => other !== contract)
    .flatMap(({ source, twin }) => [source, twin]);
  return changed.filter(path => !others.includes(path));
}

const addsUp = ({ calls, accepted, refused }) => {
  const parts = [accepted, refused.circuit, refused.host, refused.source];
  return parts.every(count => Number.isInteger(count) && count >= 0)
    && calls === parts.reduce((sum, count) => sum + count, 0);
};

const noticed = ({ planted, silent, unnoticed }) => planted - silent.length - unnoticed.length;

/** Returns why an entry has no level, or null when its evidence is complete. */
export function missing(contract, entry, changed) {
  const evidence = contract.entries[entry];
  if (changed.length) return 'a file changed after the run';
  if (contract.constructor.unlisted || evidence.unlisted) return 'a difference that is not listed';
  if (!addsUp(evidence)) return 'counts that do not add up';
  if (!evidence.accepted) return 'no accepted call';
  if (!evidence.refused.circuit) return 'no call that the circuit refused';
  if (contract.uncalledChecks.length) return 'a check that no call broke';
  if (!contract.plants.planted || contract.plants.unnoticed.length) {
    return 'a planted difference that no call noticed';
  }
  return null;
}

/** Returns whether the kept result holds exactly the planned calls of an entry, all of them equal. */
export function matchedOnLedger(contract, entry, ledger, changed) {
  const place = `${contract.name}.${entry}`;
  const planned = PLANNED.counts[place];
  const calls = planned.accepted + planned.refused;
  return !changed.length
    && isDeepStrictEqual(ledger.entries[place], { calls, ...planned, different: 0 });
}

/** Returns the level that the evidence of an entry gives. */
export function level(contract, entry, changed = [], onLedger = false) {
  const reason = missing(contract, entry, changed);
  if (reason) return `none: ${reason}`;
  return onLedger ? 'same results, ledger' : 'same results, checker';
}

const beside = pair => `${pair.compact} / ${pair.noctium}`;

function row(contract, entry, changed, onLedger) {
  const { calls, accepted, refused, k, modelK, rows, form } = contract.entries[entry];
  const { circuit, host, source } = refused;
  return [`\`${contract.name}.${entry}\``, level(contract, entry, changed, onLedger), calls, accepted, circuit, host,
    source, beside(k), beside(modelK), beside(rows), form];
}

function contractRow(contract) {
  const { name, seconds, lines, plants, source, twin, constructor } = contract;
  const link = (text, path) => `[${text}](../../${path})`;
  return [`\`${name}\``, `${link('Compact', twin)} / ${link('Noctium', source)}`,
    `${seconds.compact.toFixed(1)} / ${seconds.noctium.toFixed(1)}`, beside(lines),
    constructor.calls, `${noticed(plants)} of ${plants.planted}`];
}

const table = (head, rows) =>
  [head, head.map(() => '---'), ...rows].map(cells => `| ${cells.join(' | ')} |`).join('\n');

function ledgerSection(places, ledger) {
  if (!places.length) return 'No entry has this level now.';
  const rows = places.map(place => {
    const { accepted, refused, sentAgain } = ledger.entries[place];
    return [`\`${place}\``, accepted, refused, sentAgain];
  });
  return `The saved run is of commit \`${ledger.commit}\`.

${table(['Entry', 'Finalized', 'Refused by ledger', 'Sent again'], rows)}`;
}

const escaped = text => text.replaceAll('|', '\\|');

function totals(contracts) {
  const calls = contracts.flatMap(({ entries }) => Object.values(entries));
  const sum = pick => calls.reduce((total, entry) => total + pick(entry), 0);
  return {
    calls: sum(entry => entry.calls), accepted: sum(entry => entry.accepted),
    circuit: sum(entry => entry.refused.circuit), host: sum(entry => entry.refused.host),
    source: sum(entry => entry.refused.source),
    deployments: contracts.reduce((total, { constructor }) => total + constructor.calls, 0),
    planted: contracts.reduce((total, { plants }) => total + plants.planted, 0),
    noticed: contracts.reduce((total, { plants }) => total + noticed(plants), 0),
    unnoticed: contracts.reduce((total, { plants }) => total + plants.unnoticed.length, 0),
    silent: contracts.reduce((total, { plants }) => total + plants.silent.length, 0),
  };
}

/** Returns the page that shows both records, with no level that rests on a file that changed. */
export function page(record, changed, ledger, changedOnLedger) {
  const { contracts, differences, notCopied, compact, seed } = record;
  const own = (contract, paths) => changedFor(contract, contracts, paths);
  const places = [];
  const entries = contracts.flatMap(contract => Object.keys(contract.entries).map(entry => {
    const onLedger = matchedOnLedger(contract, entry, ledger, own(contract, changedOnLedger));
    const shown = row(contract, entry, own(contract, changed), onLedger);
    if (shown[1] === 'same results, ledger') places.push(`${contract.name}.${entry}`);
    return shown;
  }));
  const counts = differences.map(({ name }) => contracts.reduce((sum, contract) =>
    sum + [contract.constructor, ...Object.values(contract.entries)]
      .reduce((count, part) => count + (part.listed[name] ?? 0), 0), 0));
  const all = totals(contracts);
  const others = notCopied.map(({ name, compact: form, instead, reason, source, check }) =>
    [name, form, instead, `${reason} Source: [${source.text}](${source.link}).`,
      `\`${check.entry}\` refuses a wrong secret on both sides with "${check.text}".`]);
  const silent = contracts.flatMap(contract => contract.plants.silent
    .map(({ line, plant, text, reason }) => `- \`${contract.name}\` line ${line}, ${plant} in \`${text}\`: ${reason}`));
  return `# Side by side with Compact

Five usual contracts and one small contract, each written in Compact and in Noctium from the same rules. A program makes the same calls to both and compares every answer. It also writes this page, so change the program and not the page.

**Do not copy \`Token\` and \`Vault\` as they are.** They keep accounts only: they do not check who holds an account and they move no coins, so anyone can take from any account with \`Token.debit\` and \`Vault.withdraw\`.

"Same results, checker" means that both sides gave the same answer to every call in the list, apart from the differences named below. Compact ${compact} ran as the JavaScript that its compiler writes. Noctium ran its source and then its compiled circuit in Midnight's checker. No Compact circuit ran, and this level has no proof and no ledger. The calls are a chosen sample: they do not show that no other call differs.

"Same results, ledger" means that the entry also has the level above, and that a local Midnight node with ledger ${ledger.nodeLedger} finalized or refused each saved Noctium call of it with the same outcome as Compact's JavaScript gave to that call from the same stored state. [What was compared](#on-a-ledger) is below.

The run made ${all.deployments} deployments and ${all.calls} calls on each side. Compact answered all of them in the generated JavaScript. Of the calls, Noctium's checker accepted ${all.accepted} in the circuit and refused ${all.circuit} in the circuit. The host refused ${all.host} before a circuit ran, and ${all.source} were refused by the source only. The program also planted ${all.planted} differences and noticed ${all.noticed}. ${all.unnoticed ? `No call noticed ${all.unnoticed} of them. ` : ''}${all.silent} cannot change an answer.

## The entries

The first nine are the usual ones. \`Pausable\` joins them because it has an entry that returns a value and one that emits an event.

In each pair the first number is Compact's. The refusals are Noctium's:

- By circuit: the source refused, and then the compiled circuit refused in the checker.
- Before it: the host refused while it prepared the call, so no circuit ran. An example is a read of a missing entry.
- By source only: the source refused, and there was no call for the circuit. Examples are an argument outside its type, a sum that does not fit where no \`assert\` refused, and a second vote that an \`assert\` refused before the check for a present entry. These calls say nothing about the circuit.

"Key k" is the exponent Midnight’s default key generator selects for each circuit. The comparison calls the same selector on both compiled circuits without generating keys. A table has 2 to the power k rows. "Model k" is the smallest exponent the row model reports as fitting. "Rows" counts work rows and excludes custom gates and lookups.

${table(['Entry', 'Level', 'Calls', 'Accepted', 'Refused by circuit',
    'Refused before it', 'Refused by source only', 'Key k', 'Model k', 'Rows', 'Noctium form'], entries)}

"Condition repeated" means that the Noctium contract states the condition of an \`assert\` again with \`when\` on a line below it. "Stated once" means that it does not. Compact never needs the repetition.

\`Ballot.compact\` also exports \`opening\`. It is a helper for this test, which uses it to check that both sides hash a vote to the same bytes. It is a pure function: it reads and writes no state, so it is no entry and has no row here.

## On a ledger

${ledgerSection(places, ledger)}

The suite [\`usual-network\`](../development/long-checks.md#the-record-of-usual-network) proves the Noctium calls and sends them to a local node. Then a program gives Compact's JavaScript the state that the node had stored before each call, the same inputs and the time of the block. It compares these parts:

- Finalized or refused. The one refused call is a release that was proved before its deadline and sent after it. Compact must accept it at the first time and refuse it at the second with "${Object.values(PLANNED.refusals).join('", "')}". Any other error in Compact's JavaScript stops the comparison.
- Each public read and write and each event in the finalized transaction, in order. The published arguments are the [listed difference](#differences-on-purpose) of the same name.
- Every stored field after the call, read from the bytes that the node stored. After a refusal they must not change.
- The event that the finalized transaction emits, with its version, type and data.
- The returned value and its type. The node does not show a returned value: it comes from the program that made the call, and the transaction commits to it.

No Compact transaction was sent, so the node judged Noctium's calls only. These are one or two calls for each entry. An entry has the level only when the record holds every call of [the plan](../../scripts/proofs/usual_plan.py). "Sent again" counts a finalized transaction whose same bytes were sent a second time. The node must refuse it. Compact's JavaScript has no transactions, so there is nothing to compare there.

The node has ledger ${ledger.nodeLedger}. Our target is ledger ${ledger.targetLedger}, and no node with it took part. A node gives no text with a refusal, so here only Compact's text is checked. The checker level compares both.

## The contracts

${table(['Contract', 'Sources', 'Seconds to compile', 'Lines', 'Deployments', 'Planted differences noticed'], contracts.map(contractRow))}

Seconds are the middle of three runs on one Apple computer, without keys, and change from run to run. Lines are counted without blank lines and comments.

The Noctium source of \`Pausable\` exists only for this test. The other five are examples of this repository.

## What is compared

After each deployment and each call:

- Accepted or refused, and the text of the \`assert\` that refused.
- Every stored field with every entry of each map, also after a refusal.
- For a read of a missing entry, the map and the key that failed.
- For an accepted call, each public read and write in its order, with the key and the value.
- The returned value, its type in whole bytes, and the field elements that the call commitment hashes for it. The hash holds no type, so a wider type would not show there. Only \`Pausable.balanceOf\` returns one.
- Each event with its kind and content, in its order among the reads and writes, and beside it the event as Midnight's own code decodes it, with its version, its type and its data. Only \`Pausable.pause\` emits one.

"Same results, checker" leaves out what only a proof and a ledger can show: that the ledger accepts the call, which the other level adds for its saved calls, how it orders calls and drops events that are too large, what remains when a later part of a transaction fails, and the call commitment itself, which in Compact holds every argument and in Noctium only those that \`arguments [...]\` selects, here none.

The calls follow fixed rules: each limit, one below and one above it, a missing entry, a second call, each check broken alone, combinations of two such calls, one second around a deadline, each input changed by one and moved to the edge of its type, two inputs of one type swapped, and random calls from the seed ${seed}. A combination takes the inputs of both calls. Where both change the same input the second wins, so it does not always break two checks.

Four more rules look for a wrong key, a number that is too narrow, an edge value that is refused and a repeat that is accepted:

- Another key filled: the call names one account while another account holds something else, once with its own account empty and once with it filled. \`Token\` and \`Pausable\` hold one account, so there the other account is the only one filled. \`Escrow\` credits one account once, so there the account itself is another one.
- Sum past a narrower width: two accounts, or one, bring a stored number past 8 bits, past 16 bits and past one bit less than its type, where the type is wide enough and the contract can reach it. \`Escrow\` and \`Ballot\` have no such sum: they store at most 100 and 2.
- Edge with room for it: each number of a call goes to 0 and to the largest value of its type, in a state that has room for it. The call then runs twice, so an account is also emptied and asked again.
- Repeat with other inputs: a member votes, and then votes again with another salt and another choice.

One thing is not compared: the order in which a constructor writes. Compact's constructor writes field by field, and Noctium's gives only the finished state. A constructor that writes a value and then replaces it looks the same here.

## Differences on purpose

Each other difference in what is compared makes the check fail. The compared answers are those of the listed calls, and the text of each source gives the names of its entries. The names of arguments and what the two compilers write into their files are not compared. A difference counts as listed only in the named entries and for the same argument or the same read or write on both sides. The arguments that Noctium publishes stand in [a reviewed list](../../tests/compact/usual/public.json), not in the program's reading of the source.

${table(['Difference', 'Where', 'Calls and deployments', 'What is still compared', 'Reason'], differences.map(({ name, entries: where, compared, reason }, index) => [name, where.join(', '), counts[index], compared, reason].map(cell => escaped(String(cell)))))}

The secret of a caller is a private argument on both sides. A Compact contract often takes it from a witness instead.

A form of Compact that both sides leave out on purpose:

${table(['Form', 'In Compact', 'Used here instead', 'Reason', 'Test'], others)}

\`Mine\` and \`Pausable\` hash the secret alone, in both languages. Midnight's page hashes a label together with the secret, so that the same secret gives another hash in another application. The next step is to add a label on both sides.

## Planted differences

The program makes one change to the Compact contract at a time: it removes a check or an event, moves a limit by one, emits another event, changes a returned value, swaps two public actions, uses another key in a map, narrows a number, uses another name of the same kind, refuses the smallest or the largest number, accepts a repeat that carries another value, or widens the type of a result. A key is changed for every account and also for one account only. A number in an argument or a cast is narrowed to each of 8, 16 and 32 bits below its type, and by one bit. Each number is replaced by every other number that the compiler takes there, and each 32-byte value by the next one. A stored number is narrowed to 8, 16 and 32 bits together with every write to it, because the compiler refuses one without the other. The comparison must then fail. A removed check, a moved limit or a narrower number must change a verdict or the text of a refusal, a changed event must change the decoded events, and a wider result must change its types.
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

A run takes a few minutes and needs the built compiler, so GitHub does not start it. GitHub checks that this page follows from the record and that the record names the present files, but it cannot prove that a full run took place. The record covers the contracts, the programs of this comparison and the replay program, not the Noctium compiler or the runtime library below them. When one of these files changed after the run, \`node tests/compact/usual/table.mjs\` writes the page again and takes the level away from the entries that depend on it, until the next run.

The ledger level has [its own record](compact-ledger.json). The suite \`usual-network\` ends with the comparison and is red after any difference. To renew the record, download \`usual-live.json\` from a green run of the checked out commit and run \`python3 -B scripts/proofs/compare-usual-ledger.py --write usual-live.json\`, then \`node tests/compact/usual/table.mjs\`. The program refuses the record of another commit. When a file below the record changed after the run, the page gives the entries that depend on it the checker level again.
`;
}

if (import.meta.main) {
  const [record, ledger] = [RECORD, LEDGER].map(path => JSON.parse(readFileSync(path, 'utf8')));
  writeFileSync(PAGE, page(record, changedInputs(record),
    ledger, changedInputs(ledger, ledgerInventory())));
}
