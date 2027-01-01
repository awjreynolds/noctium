import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join, relative } from 'node:path';
import { test } from 'node:test';
import { sequences, swaps } from './calls.mjs';
import { callTwin, deployTwin } from './compact-side.mjs';
import { compare, missedChecks, statedChecks } from './compare.mjs';
import { CONTRACTS } from './contracts.mjs';
import { ROOT, changedInputs, inventory, ledgerInventory } from './inventory.mjs';
import { publishedText, withoutPublished } from './noctium-side.mjs';
import { PLANNED } from './planned.mjs';
import { plants } from './plants.mjs';
import { ledgerValues, publicActions } from './public-actions.mjs';
import { entryNames, form, mapReads, publicArguments, writtenAt } from './source-text.mjs';
import { LEDGER, PAGE, RECORD, changedFor, level, matchedOnLedger, page as shownPage }
  from './table.mjs';
import { valuePlants } from './value-plants.mjs';

const read = path => readFileSync(join(ROOT, path), 'utf8');
const record = JSON.parse(readFileSync(RECORD, 'utf8'));
const ledger = JSON.parse(readFileSync(LEDGER, 'utf8'));
const changedOnLedger = changedInputs(ledger, ledgerInventory());
const page = (shown, changed, ...onLedger) =>
  shownPage(shown, changed, ...onLedger.length ? onLedger : [ledger, changedOnLedger]);
const differences = JSON.parse(read('tests/compact/usual/differences.json'));
const COMMAND = 'run node tests/compact/usual/table.mjs';

const small = { largest: 255n };
const contract = {
  name: 'Small', constructor: { types: { cap: small } },
  entries: { pay: { types: { who: small, amount: small } } },
};
const list = [{ rule: 'limit', deploy: { cap: 1n },
  steps: [{ entry: 'pay', inputs: { who: 1n, amount: 2n } }] }];
const deployed = { accepted: true, state: { sum: '1' } };
const paid = {
  accepted: true, returned: [], state: { sum: '2' }, actions: [['write', 'sum', '2']],
};
const refused = { accepted: false, text: 'closed', state: { sum: '1' }, by: 'circuit' };
const found = (compact, noctium) =>
  compare(contract, list, [[deployed, compact]], [[deployed, noctium]], differences);

test('only the named errors of Compact are a refusal and every other one stops the run', async () => {
  const twinWith = error => {
    const fail = () => { throw error; };
    return { source: '', generated: { ledger: () => ({}),
      Contract: class { initialState = fail; circuits = { pay: fail }; } },
      runtime: { createConstructorContext() {}, dummyContractAddress() {}, createCircuitContext() {} } };
  };
  const both = error => [() => deployTwin(twinWith(error), contract, { cap: 1n }),
    () => callTwin(twinWith(error), contract, {}, list[0].steps[0])];
  const compact = message => Object.assign(new Error(message), { name: 'CompactError' });
  for (const text of ['failed assert: closed', 'type error: pay argument 1',
    'Error: expected a cell, received null',
    'Small.compact line 1 char 2: cast from Field or Uint value to smaller Uint value failed: 9']) {
    for (const run of both(compact(text))) assert.equal((await run()).answer.accepted, false);
  }
  for (const error of [new TypeError('x is not a function'), new Error('failed assert: closed'),
    compact('Version mismatch'), compact('TypeError: x is not a function')]) {
    for (const run of both(error)) await assert.rejects(run, thrown => thrown === error);
  }
});

test('an input that the adapter does not name stops the run before Compact converts it', async () => {
  const typeError = () => { throw Object.assign(new Error('type error: undefined'),
    { name: 'CompactError' }); };
  const twin = { source: '', generated: { ledger: () => ({}),
    Contract: class { initialState = typeError; circuits = { pay: typeError }; } },
    runtime: { createConstructorContext() {}, dummyContractAddress() {}, createCircuitContext() {} } };
  const misspelled = { constructor: { types: { capp: small } },
    entries: { pay: { types: { who: small, amuont: small } } } };
  await assert.rejects(deployTwin(twin, misspelled, { cap: 1n }), { message: 'no value for capp' });
  await assert.rejects(callTwin(twin, misspelled, {}, list[0].steps[0]),
    { message: 'no value for amuont' });
});

test('the page follows from the record and the files of this checkout', () => {
  const changed = changedInputs(record);
  const all = [...new Set([...changed, ...changedOnLedger])];
  const reason = all.length ? ` after changes to ${all.join(', ')}` : '';
  assert.ok(readFileSync(PAGE, 'utf8') === page(record, changed),
    `${relative(ROOT, RECORD)}: ${relative(ROOT, PAGE)} is stale${reason}, ${COMMAND}`);
});

test('the key generator and row model give separate sizes for both circuits', () => {
  const entries = record.contracts.flatMap(contract => Object.values(contract.entries));
  assert.equal(entries.length, 11);
  for (const { k, modelK } of entries) {
    for (const side of ['compact', 'noctium']) {
      assert.ok(Number.isInteger(k[side]) && Number.isInteger(modelK?.[side]));
      assert.ok(k[side] >= modelK[side]);
    }
  }
  const { balanceOf } = record.contracts.find(contract => contract.name === 'Pausable').entries;
  assert.deepEqual(balanceOf.k, { compact: 9, noctium: 9 });
  assert.deepEqual(balanceOf.modelK, { compact: 6, noctium: 6 });
  assert.deepEqual(balanceOf.rows, { compact: 48, noctium: 41 });
  const text = page(record, []);
  assert.match(text, /\| Key k \| Model k \| Rows \|/);
  assert.match(text, /Pausable\.balanceOf.*\| 9 \/ 9 \| 6 \/ 6 \| 48 \/ 41 \|/);
});

test('a changed contract takes the level from its own entries only', () => {
  const [first, second] = record.contracts;
  const names = ({ entries }) => Object.keys(entries)[0];
  const at = (one, changed) =>
    level(one, names(one), changedFor(one, record.contracts, changed));
  assert.equal(at(first, [first.source]), 'none: a file changed after the run');
  assert.equal(at(second, [first.source]), 'same results, checker');
  assert.equal(at(second, ['tests/compact/usual/calls.mjs']),
    'none: a file changed after the run');
});

test('the ledger level needs a match of every planned call and the files of its run', () => {
  const one = record.contracts.find(({ name }) => name === 'Ballot');
  const place = 'Ballot.vote';
  const good = { calls: 2, accepted: 2, refused: 0, sentAgain: 0, different: 0 };
  const shown = (counts, changed = [], checker = []) => page(record, checker,
    { ...ledger, commit: 'c'.repeat(40), entries: counts && { [place]: counts } }, changed);
  const levelOf = text => text.match(new RegExp(`^\\| \`${place}\` \\| ([^|]+) \\|`, 'm'))[1];
  const whole = shown(good);
  assert.equal(levelOf(whole), 'same results, ledger');
  assert.equal(whole.match(/\| same results, ledger \|/g).length, 1);
  assert.ok(whole.includes(`\`${'c'.repeat(40)}\``));
  const other = record.contracts.find(contract => contract !== one);
  assert.equal(levelOf(shown(good, [other.source])), 'same results, ledger');
  for (const changed of [[one.source], [one.twin], ['scripts/proofs/usual_plan.py']]) {
    assert.equal(levelOf(shown(good, changed)), 'same results, checker');
  }
  assert.match(levelOf(shown(good, [], [one.source])), /^none: /);
  for (const counts of [{ ...good, different: 1 }, { ...good, calls: 1, accepted: 1 },
    { ...good, calls: 3 }, {}]) {
    assert.equal(levelOf(shown(counts)), 'same results, checker');
  }
  assert.doesNotMatch(whole, /equivalent/i);
});

test('each entry keeps the ledger level only with its planned counts', () => {
  const places = record.contracts.flatMap(contract => Object.keys(contract.entries)
    .map(entry => [contract, entry, `${contract.name}.${entry}`]));
  assert.deepEqual(Object.keys(PLANNED.counts).sort(), places.map(([, , place]) => place).sort());
  const [twice, late, again] = ['Ballot.vote', 'Escrow.release', 'Mine.mint']
    .map(place => PLANNED.counts[place]);
  assert.deepEqual(twice, { accepted: 2, refused: 0, sentAgain: 0 });
  assert.deepEqual(late, { accepted: 1, refused: 1, sentAgain: 0 });
  assert.deepEqual(again, { accepted: 1, refused: 0, sentAgain: 1 });
  for (const [contract, entry, place] of places) {
    const { accepted, refused, sentAgain } = PLANNED.counts[place];
    const good = { calls: accepted + refused, accepted, refused, sentAgain, different: 0 };
    const holds = counts => matchedOnLedger(contract, entry, { entries: { [place]: counts } }, []);
    assert.ok(holds(good), place);
    assert.ok(!holds(undefined), place);
    assert.ok(!holds({ ...good, sentAgain: sentAgain + 1 }), place);
    for (const kind of ['accepted', 'refused']) {
      for (const change of [-1, 1]) {
        assert.ok(!holds({ ...good, calls: good.calls + change, [kind]: good[kind] + change }), place);
      }
    }
  }
});

test('each missing part of the evidence takes the level away', () => {
  const [whole] = record.contracts;
  const [entry] = Object.keys(whole.entries);
  const evidence = whole.entries[entry];
  const changed = more => ({ ...whole, entries: { [entry]: { ...evidence, ...more } } });
  const incomplete = [
    changed({ accepted: 0 }), changed({ unlisted: 1 }),
    changed({ refused: { circuit: 0, host: 3, source: 3 } }),
    { ...whole, constructor: { ...whole.constructor, unlisted: 1 } },
    { ...whole, uncalledChecks: ['closed'] },
    { ...whole, plants: { ...whole.plants, unnoticed: [{}] } },
    { ...whole, plants: { ...whole.plants, planted: 0 } },
  ];
  assert.equal(level(whole, entry), 'same results, checker');
  for (const one of incomplete) assert.match(level(one, entry), /^none: /);
});

test('each part of an answer is compared', () => {
  assert.deepEqual(found(paid, paid).unlisted, []);
  assert.deepEqual(found(refused, refused).unlisted, []);
  const parts = (compact, noctium) => found(compact, noctium).unlisted.map(row => row.parts);
  assert.deepEqual(parts(paid, refused), [['verdict']]);
  assert.deepEqual(parts(paid, { ...paid, returned: ['1'] }), [['returned']]);
  assert.deepEqual(parts(paid, { ...paid, state: { sum: '3' } }), [['state']]);
  assert.deepEqual(parts(paid, { ...paid, actions: [] }), [['actions']]);
  assert.deepEqual(parts(paid, { ...paid, types: ['Bytes 4'] }), [['types']]);
  assert.deepEqual(parts(paid, { ...paid, output: ['0x01'] }), [['output']]);
  assert.deepEqual(parts(paid, { ...paid, events: [[1, 'paused', '[]']] }), [['events']]);
  assert.deepEqual(parts(refused, { ...refused, text: 'empty' }), [['text']]);
  assert.deepEqual(parts(refused, { ...refused, state: { sum: '2' } }), [['state']]);
  assert.deepEqual(parts(paid, undefined), [['number of answers']]);
});

test('answers that are missing on both sides are a difference', () => {
  const lone = compare(contract, list, [[deployed]], [[deployed]], differences);
  assert.deepEqual(lone.unlisted.map(({ parts }) => parts), [['number of answers']]);
  const [closed] = [{ ...refused, by: 'host' }];
  assert.deepEqual(compare(contract, list, [[closed]], [[closed]], differences).unlisted, []);
});

test('a planted difference that no call noticed is not counted as noticed', () => {
  const [whole, ...rest] = record.contracts;
  const [{ plants: before }] = [whole];
  const plant = { line: 1, plant: 'check removed', text: 'x' };
  const text = page({ ...record, contracts: [
    { ...whole, plants: { ...before, unnoticed: [plant] } }, ...rest] }, []);
  const noticed = before.planted - before.silent.length - 1;
  assert.ok(text.includes(`| ${noticed} of ${before.planted} |`));
  const sum = pick => record.contracts.reduce((total, one) => total + pick(one.plants), 0);
  const all = sum(({ planted }) => planted);
  const silent = sum(one => one.silent.length);
  assert.ok(text.includes(`planted ${all} differences and noticed ${all - silent - 1}.`));
  assert.ok(text.includes('No call noticed 1 of them.'));
  assert.doesNotMatch(page(record, []), /No call noticed/);
});

test('counts that do not add up take the level away', () => {
  const [whole] = record.contracts;
  const [entry] = Object.keys(whole.entries);
  const evidence = whole.entries[entry];
  const { refused: parts } = evidence;
  for (const more of [{ calls: 0 }, { calls: evidence.calls + 1 },
    { accepted: evidence.accepted + 0.5, calls: evidence.calls + 0.5 },
    { refused: { ...parts, host: -1 }, calls: evidence.calls - parts.host - 1 }]) {
    const changed = { ...whole, entries: { [entry]: { ...evidence, ...more } } };
    assert.equal(level(changed, entry), 'none: counts that do not add up');
  }
});

const inventoryOf = contracts => contracts.map(({ name, source, twin, entries }) =>
  [name, source, twin, Object.keys(entries)]);
const wanted = inventoryOf(CONTRACTS.map(one => ({ ...one, source: one.noctium,
  twin: `tests/compact/usual/${one.twin ?? one.name}.compact` })));

test('the record holds exactly the contracts and entries of the comparison', () => {
  assert.deepEqual(inventoryOf(record.contracts), wanted);
});

test('the page claims a secret and a comparison only where there is one', () => {
  const [{ instead }] = JSON.parse(read('tests/compact/usual/not-copied.json'));
  for (const one of CONTRACTS.filter(({ name }) => ['Mine', 'Pausable'].includes(name))) {
    for (const entry of Object.keys(one.entries)) {
      const [sentence] = instead.split('. ').filter(text => text.includes(`${one.name}.${entry}`));
      assert.equal(/secret|checks/.test(sentence), 'secret' in one.entries[entry].types);
    }
  }
  assert.match(page(record, []), /Each other difference in what is compared makes the check fail/);
});

test('each source has exactly the entries that are called', () => {
  for (const [name, source, twin, entries] of wanted) {
    for (const path of [source, twin]) assert.deepEqual(entryNames(read(path)), entries, name);
  }
  const more = '\nexport circuit unpause(): [] {\n  paused = false;\n}\n';
  assert.deepEqual(entryNames(`${read('tests/compact/usual/Pausable.compact')}${more}`),
    ['balanceOf', 'pause', 'unpause']);
});

const read9 = { read: 'balances', key: '09' };
const missingRead = [
  { ...refused, text: 'expected a cell, received null', failed: read9 },
  { ...refused, text: 'missingKey', failed: read9 }];
const named = (name, entry, inputs) => ({
  one: { ...contract, name, entries: { [entry]: contract.entries.pay } },
  lists: [{ ...list[0], steps: [{ entry, inputs }] }],
});
const judged = ({ one, lists }, compact, noctium) =>
  compare(one, lists, [[deployed, compact]], [[deployed, noctium]], differences);

test('a failed read is listed only for its entries, its map and its key', () => {
  const [compact, noctium] = missingRead;
  const withdraw = named('Vault', 'withdraw', { who: 9n, amount: 1n });
  const { counts, unlisted } = judged(withdraw, compact, noctium);
  assert.deepEqual([unlisted, counts.withdraw.listed], [[], { 'read of a missing entry': 1 }]);
  const parts = (...answers) => judged(withdraw, ...answers).unlisted[0].parts;
  assert.deepEqual(parts(compact, { ...noctium, state: {} }), ['state']);
  assert.deepEqual(parts(noctium, compact), ['text']);
  for (const wrong of [{ ...read9, key: '0a' }, { ...read9, read: 'names' }]) {
    assert.deepEqual(parts({ ...compact, failed: wrong }, noctium), ['failed']);
  }
  const bare = missingRead.map(answer => ({ ...answer, failed: undefined }));
  assert.deepEqual(parts(...bare), ['text']);
  assert.deepEqual(judged(named('Vault', 'deposit', { who: 9n, amount: 1n }), compact, noctium)
    .unlisted[0].parts, ['text']);
});

test('an argument outside its type is listed only for the same call and argument', () => {
  const type = (entry, argument) => ({ ...refused,
    text: `type error: ${entry} argument ${argument} (argument 2 as invoked from Typescript)` });
  const input = (phase, argument, name) => (
    { ...refused, text: `${phase} input ${argument} '${name}': use a UInt` });
  const pay = named('Small', 'pay', { who: 1n, amount: 256n });
  const parts = (...answers) => judged(pay, ...answers).unlisted.map(row => row.parts);
  assert.deepEqual(parts(type('pay', 2), input('call', 2, 'amount')), []);
  for (const wrong of [
    [type('pay', 1), input('call', 2, 'amount')], [type('pay', 2), input('call', 1, 'who')],
    [type('pay', 1), input('call', 1, 'who')], [type('vote', 2), input('call', 2, 'amount')],
    [type('pay', 2), input('constructor', 2, 'amount')],
    [type('Contract state constructor', 2), input('call', 2, 'amount')],
    [type('pay', 2), input('call', 2, 'who')],
  ]) assert.deepEqual(parts(...wrong), [['text']]);
  const sound = named('Small', 'pay', { who: 1n, amount: 255n });
  assert.equal(
    judged(sound, type('pay', 2), input('call', 2, 'amount')).unlisted.length, 1);
  const deployment = [[type('Contract state constructor', 1)], [input('constructor', 1, 'cap')]];
  const wide = [{ ...list[0], deploy: { cap: 256n }, steps: [] }];
  assert.deepEqual(
    compare(contract, wide, ...deployment.map(one => [one]), differences).unlisted, []);
});

test('a sum that does not fit is listed only at the same write of the same entry', () => {
  const failed = { entry: 'deposit', write: 'balances' };
  const compact = { ...refused, failed, text: 'Vault.compact line 21 char 24: ' +
    'cast from Field or Uint value to smaller Uint value failed: 65540 is greater than 65535' };
  const noctium = { ...refused, failed,
    text: 'A cast, sum or product exceeds its type’s range. Assert first.\n  deposit(account=7)' };
  const inputs = { who: 1n, amount: 2n };
  const parts = (one, ...answers) => judged(one, ...answers).unlisted.map(row => row.parts);
  assert.deepEqual(parts(named('Vault', 'deposit', inputs), compact, noctium), []);
  assert.deepEqual(parts(named('Ballot', 'vote', inputs), compact, noctium), [['text']]);
  assert.deepEqual(parts(named('Vault', 'deposit', inputs), compact,
    { ...noctium, failed: { ...failed, write: 'total' } }), [['failed']]);
  assert.deepEqual(parts(named('Vault', 'deposit', inputs), compact,
    { ...noctium, text: noctium.text.replace('deposit', 'withdraw') }), [['text']]);
});

test('a public argument that is not shown or not listed fails', () => {
  const shown = { ...paid, published: true };
  assert.deepEqual(found(paid, shown).unlisted, []);
  assert.deepEqual(found(paid, { ...shown, actions: [] }).unlisted[0].parts, ['actions']);
  assert.deepEqual(
    found(paid, { ...paid, published: false }).unlisted[0].parts, ['published arguments']);
  const secret = ['read', publishedText(7n), publishedText(7n)];
  const extra = withoutPublished([secret, ...paid.actions], []);
  assert.deepEqual(found(paid, { ...paid, ...extra }).unlisted[0].parts, ['actions']);
});

test('the reviewed list names exactly the arguments that each source marks public', () => {
  const reviewed = JSON.parse(read('tests/compact/usual/public.json'));
  const marked = CONTRACTS.flatMap(({ name, noctium, entries }) => Object.keys(entries)
    .map(entry => [`${name}.${entry}`, publicArguments(read(noctium), entry)]));
  assert.deepEqual(reviewed, Object.fromEntries(marked));
});

test('a file that the record does not name, or names too much, counts as changed', () => {
  const present = inventory();
  for (const path of ['tests/compact/usual/table.mjs', 'tests/compact/usual/public.json',
    'tests/compact/usual/Pausable/Contract.lean', 'tests/compact/usual-contracts.mjs',
    'examples/Token/Contract.lean', 'runtime/src/bin/noctium-replay.rs',
    'runtime/src/bin/noctium-replay/failure.rs']) {
    const { [path]: digest, ...rest } = present;
    assert.match(digest, /^[0-9a-f]{64}$/, path);
    assert.deepEqual(changedInputs({ inputs: rest }), [path]);
    assert.deepEqual(changedInputs({ inputs: { ...present, [path]: 'old' } }), [path]);
  }
  assert.deepEqual(changedInputs({ inputs: { ...present, 'gone.mjs': 'old' } }), ['gone.mjs']);
  assert.deepEqual(changedInputs({ inputs: present }), []);
});

test('a failed operation is found in both sources', () => {
  const [compact, noctium] = ['tests/compact/usual/Vault.compact', 'examples/Vault/Contract.lean']
    .map(read);
  const at = (source, text) =>
    writtenAt(source, source.split('\n').findIndex(line => line.includes(text)) + 1);
  const cast = { entry: 'deposit', write: 'balances' };
  assert.deepEqual([at(compact, '(old + added)'), at(noctium, 'add(old, amount)')], [cast, cast]);
  assert.deepEqual(at(compact, 'total = sum - taken'), { entry: 'withdraw', write: 'total' });
  assert.deepEqual(at(noctium, 'write total := sum'), { entry: 'withdraw', write: 'total' });
  assert.deepEqual(mapReads(read('examples/Ballot/Contract.lean'), 'tally'),
    [['votes', 'left'], ['votes', 'right']]);
  assert.deepEqual(mapReads(noctium, 'withdraw'), [['balances', 'account']]);
});

test('each entry that uses a key is called while another key is filled', () => {
  for (const one of CONTRACTS) {
    const twin = read(`tests/compact/usual/${one.twin ?? one.name}.compact`);
    const lists = sequences(one).filter(({ rule }) => rule === 'another key filled');
    for (const [, entry, body] of twin.matchAll(/^export circuit (\w+)([\s\S]*?)^}/gm)) {
      const keyed = /\.(lookup|member|insert)\(/.test(body);
      assert.equal(lists.some(({ entry: called }) => called === entry), keyed, entry);
    }
  }
});

test('each key and each number of a twin gives its plants', () => {
  const source = ['constructor(cap: Uint<16>) {', '}',
    'export pure circuit help(a: Uint<16>): Uint<16> {', '}',
    'export circuit pay(who: Uint<8>,', '    amount: Uint<32>): Uint<32> {',
    '  names.insert(who, (old + amount) as Uint<16>);', '}'].join('\n');
  const keys = { missing: 'M', other: 'O' };
  const changed = plants(source, keys)
    .filter(({ plant }) => /key|number/.test(plant)).map(({ line, plant, source: text }) =>
      [line, plant, text.split('\n')[line - 1].trim()]);
  assert.deepEqual(changed, [
    [1, 'number in cap narrowed to 8 bits', 'constructor(cap: Uint<8>) {'],
    [1, 'number in cap narrowed to 15 bits', 'constructor(cap: Uint<15>) {'],
    [5, 'number in who narrowed to 7 bits', 'export circuit pay(who: Uint<7>,'],
    [6, 'number in amount narrowed to 8 bits', 'amount: Uint<8>): Uint<32> {'],
    [6, 'number in amount narrowed to 16 bits', 'amount: Uint<16>): Uint<32> {'],
    [6, 'number in amount narrowed to 31 bits', 'amount: Uint<31>): Uint<32> {'],
    [7, 'number in a cast narrowed to 8 bits', 'names.insert(who, (old + amount) as Uint<8>);'],
    [7, 'number in a cast narrowed to 15 bits', 'names.insert(who, (old + amount) as Uint<15>);'],
    [7, 'wrong key in insert', 'names.insert(O, (old + amount) as Uint<16>);'],
    [7, 'wrong key for one account in insert',
      'names.insert((who == M ? O : who), (old + amount) as Uint<16>);'],
  ]);
});

test('only the declared public arguments are taken off, in order and with their values', () => {
  const shows = value => ['read', publishedText(value), publishedText(value)];
  const [who, amount] = ['0a'.repeat(31) + '00', 256n];
  const rest = [['read', 'state', 'Bytes 1 0x']];
  assert.deepEqual(shows(who)[1], `Bytes 32 0x${'0a'.repeat(31)}`);
  assert.deepEqual([shows(amount)[1], shows(0n)[1]], ['field 0x0001', 'field 0x']);
  const all = [shows(who), shows(amount), ...rest];
  assert.deepEqual(withoutPublished(all, [who, amount]), { published: true, actions: rest });
  assert.equal(
    withoutPublished([['read', 'state', shows(who)[2]], ...rest], [who]).published, false);
  assert.deepEqual(withoutPublished(all, []), { actions: all });
  for (const wrong of [[amount, who], [who, 257n], [who, amount, 1n]]) {
    assert.deepEqual(withoutPublished(all, wrong), { published: false, actions: all });
  }
  assert.deepEqual(withoutPublished(all, [who]).actions, [shows(amount), ...rest]);
});

test('public reads and writes name the path, the key and the value in their order', () => {
  const cell = (byte, tag = { tag: 'bytes', length: 1 }) =>
    ({ value: [[byte]], alignment: [{ tag: 'atom', value: tag }] });
  const key = byte => ({ tag: 'value', value: cell(byte) });
  const push = byte => ({ push: { storage: true, value: { tag: 'cell', content: cell(byte) } } });
  const program = [
    { dup: { n: 0 } }, { idx: { cached: false, pushPath: false, path: [key(1)] } },
    { popeq: { cached: false, result: cell(5) } },
    { idx: { cached: false, pushPath: true, path: [key(2)] } },
    push(1), push(6), { ins: { cached: false, n: 2 } },
  ];
  assert.deepEqual(publicActions(program), [
    ['read', 'state / Bytes 1 0x01', 'Bytes 1 0x05'],
    ['write', 'state / Bytes 1 0x02 / Bytes 1 0x01', 'Bytes 1 0x06'],
  ]);
  const parts = [3, 4].map(byte => ({ tag: 'cell', content: cell(byte) }));
  const event = { push: { storage: false, value: { tag: 'array', content: parts } } };
  assert.deepEqual(publicActions([event, 'log']), [['event', '[Bytes 1 0x03; Bytes 1 0x04]']]);
  assert.throws(() => publicActions(['concat']), /cannot name the operation concat/);
});

test('a call that should break one check must be refused with its text', () => {
  const expecting = [{ ...list[0], expected: { answer: 1, text: 'closed' } }];
  assert.deepEqual(missedChecks(contract, expecting, [[deployed, refused]]), []);
  assert.equal(missedChecks(contract, expecting, [[deployed, paid]]).length, 1);
});

test('both sources state the same checks and each has a call that breaks it', () => {
  const changed = changedInputs(record);
  for (const one of CONTRACTS) {
    const { twin, source } = record.contracts.find(({ name }) => name === one.name);
    if (changed.includes(source)) continue;
    const checks = statedChecks(read(source));
    assert.deepEqual(statedChecks(read(twin)), checks);
    const called = sequences(one).map(({ expected }) => expected?.text);
    assert.deepEqual(checks.filter(text => !called.includes(text)), []);
  }
});

test('each check gives a removed and a moved plant and each pair of writes a swap', () => {
  const source = [
    'export circuit pay(amount: Uint<8>): [] {', '  assert(amount <= limit, "too much");',
    '  assert(blockTimeLt(end), "late");', '  assert(open, "closed");', '  sum = amount;',
    '  names.insert(1, amount);', '  assert(amount > 5, "few");', '  emit(Paused {});',
    '  return sum;', '}'].join('\n');
  const others = /key|number|refused in|in place of|widened|repeat/;
  const changed = plants(source, {}).filter(({ plant }) => !others.test(plant))
    .map(({ line, plant, source: text }) =>
    [line, plant, text.split('\n')[line - 1].trim()]);
  assert.deepEqual(changed, [
    [2, 'check removed', ''],
    [2, 'limit one higher', 'assert(amount <= limit + 1, "too much");'],
    [2, 'limit one lower', 'assert(amount + 1 <= limit, "too much");'],
    [3, 'check removed', ''],
    [3, 'limit one higher', 'assert(blockTimeLt(end + 1 as Uint<64>), "late");'],
    [3, 'limit one lower', 'assert(blockTimeLt(end - 1 as Uint<64>), "late");'],
    [4, 'check removed', ''],
    [5, 'two writes swapped', 'names.insert(1, amount);'],
    [7, 'check removed', ''],
    [7, 'limit one higher', 'assert(amount > 6, "few");'],
    [7, 'limit one lower', 'assert(amount > 4, "few");'],
    [8, 'event removed', ''],
    [8, 'other event', 'emit(Unpaused {});'],
    [9, 'result changed', 'return (sum + 1) as Uint<32>;'],
  ]);
});

test('a returned value keeps its type and an event its version, type and data', () => {
  const typed = (length, byte) => ({ value: [Uint8Array.of(byte)],
    alignment: [{ tag: 'atom', value: { tag: 'bytes', length } }] });
  const result = (length, more) => ledgerValues({ output: typed(length, 49), events: [], ...more });
  assert.deepEqual(result(4), { types: ['Bytes 4'], output: ['0x31'], events: [] });
  assert.deepEqual(result(8).types, ['Bytes 8']);
  assert.deepEqual(result(8, { types: ['Bytes 4'] }).types, ['Bytes 4']);
  assert.throws(() => result(32), /several field elements/);
  const event = (version, eventType, byte) => ledgerValues({ output: typed(1, 0), events: [
    { version, eventType, data: { tag: 'cell', content: typed(1, byte) } }] }).events;
  assert.deepEqual(event(1, 'paused', 2), [[1, 'paused', 'Bytes 1 0x02']]);
});

test('names, edges, repeats, fields and results give their plants', () => {
  const source = [
    'export ledger cap: Uint<8>;', 'export ledger sums: Map<Uint<8>, Uint<32>>;',
    'export circuit pay(who: Uint<8>, amount: Uint<32>, more: Uint<32>): Uint<32> {',
    '  const key = disclose(who);', '  const paid = disclose(amount);', '  const sum = cap;',
    '  assert(!sums.member(key), "paid");', '  sums.insert(key, paid);', '  return paid;',
    '}'];
  const lineOf = ({ line, source: text }) => text.split('\n')[line - 1].trim();
  const found = valuePlants(source).map(plant => [plant.plant, lineOf(plant)]);
  assert.deepEqual(found, [
    ['stored number narrowed to 8 bits', 'export ledger sums: Map<Uint<8>, Uint<8>>;'],
    ['stored number narrowed to 16 bits', 'export ledger sums: Map<Uint<8>, Uint<16>>;'],
    ['result type widened', source[2].replace(/32> \{$/, '64> {')],
    ['more in place of amount', 'const paid = disclose(more);'],
    ['sum in place of key', 'assert(!sums.member(sum), "paid");'],
    ['sum in place of key', 'sums.insert(sum, paid);'],
    ['zero refused in who', 'assert(disclose(who) != 0, "edge refused");'],
    ['the largest value refused in who', 'assert(disclose(who) != 255, "edge refused");'],
    ['zero refused in amount', 'assert(disclose(amount) != 0, "edge refused");'],
    ['the largest value refused in amount',
      'assert(disclose(amount) != 4294967295, "edge refused");'],
    ['zero refused in more', 'assert(disclose(more) != 0, "edge refused");'],
    ['the largest value refused in more',
      'assert(disclose(more) != 4294967295, "edge refused");'],
    ['repeat accepted with another value',
      'assert((sums.member(key) ? sums.lookup(key) != paid : true), "paid");'],
  ]);
  const [narrow] = valuePlants(source);
  assert.match(narrow.source, /sums\.insert\(key, \(paid\) as Uint<8>\);/);
});

test('a changed event must show in the events and a wider result in its types', () => {
  const source = ['export circuit ask(): Uint<32> {', '  emit(Paused {});', '  return 1;', '}'];
  const shown = Object.fromEntries(plants(source.join('\n'), {})
    .map(({ plant, shows }) => [plant, shows]));
  assert.deepEqual(shown['event removed'], ['events']);
  assert.deepEqual(shown['other event'], ['events']);
  assert.deepEqual(shown['result changed'], ['returned']);
  assert.deepEqual(shown['result type widened'], ['types']);
});

test('each number of a call reaches both edges in a state with room for it', () => {
  for (const one of CONTRACTS) {
    const lists = sequences(one).filter(({ rule }) => rule === 'edge with room for it');
    for (const [entry, { types, holds }] of Object.entries(one.entries)) {
      const names = holds ? Object.keys(types).filter(name => types[name].largest) : [];
      const reached = lists.filter(list => list.entry === entry)
        .map(({ steps }) => steps.at(-1).inputs);
      assert.equal(reached.length, 2 * names.length);
      for (const name of names) {
        assert.ok(reached.some(inputs => inputs[name] === 0n), `${entry} ${name} 0`);
        assert.ok(reached.some(inputs => inputs[name] === types[name].largest));
      }
    }
  }
});

test('only arguments of the same type are swapped', () => {
  const [small, large, bytes] = [{ largest: 255n }, { largest: 65535n }, { length: 32 }];
  assert.deepEqual(swaps({ a: small, b: bytes, c: { ...small }, d: large },
    { a: 1n, b: '00', c: 2n, d: 3n }), [{ a: 2n, c: 1n }]);
});

test('no contract uses a form that is left out, and a call holds its replacement', () => {
  const forms = JSON.parse(read('tests/compact/usual/not-copied.json'));
  for (const { pattern, check } of forms) {
    for (const { twin, source } of record.contracts) {
      assert.ok(!`${read(twin)}${read(source)}`.includes(pattern), `${twin}: ${pattern}`);
    }
    const [name, entry] = check.entry.split('.');
    const lists = sequences(CONTRACTS.find(one => one.name === name));
    assert.ok(lists.some(list => list.entry === entry && list.expected?.text === check.text));
  }
});

test('the form of an entry is read from its source', () => {
  const source = last => ['  entry pay uses args where', '    when known read sum as old',
    '    assert amount <= old, "too much"', `    ${last}`, '  end'].join('\n');
  assert.equal(form(source('when amount <= old write sum := amount'), 'pay'),
    'condition repeated');
  assert.equal(form(source('when amount < old write sum := amount'), 'pay'), 'stated once');
  assert.equal(form(source('write sum := amount'), 'pay'), 'stated once');
});
