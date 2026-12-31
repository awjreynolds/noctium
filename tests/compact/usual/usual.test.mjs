import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { sequences, swaps } from './calls.mjs';
import { compare, missedChecks, statedChecks } from './compare.mjs';
import { CONTRACTS } from './contracts.mjs';
import { publishedText, withoutPublished } from './noctium-side.mjs';
import { plants } from './plants.mjs';
import { publicActions } from './public-actions.mjs';
import { form, publicArguments } from './source-text.mjs';
import { PAGE, RECORD, ROOT, changedFor, changedInputs, level, page } from './table.mjs';

const read = path => readFileSync(join(ROOT, path), 'utf8');
const record = JSON.parse(readFileSync(RECORD, 'utf8'));
const differences = JSON.parse(read('tests/compact/usual/differences.json'));
const COMMAND = 'run node tests/compact/usual/table.mjs';

const contract = { name: 'Small', entries: { pay: {} } };
const list = [{ rule: 'limit', steps: [{ entry: 'pay' }] }];
const deployed = { accepted: true, state: { sum: '1' } };
const paid = {
  accepted: true, returned: [], state: { sum: '2' }, actions: [['write', 'sum', '2']],
};
const refused = { accepted: false, text: 'closed', state: { sum: '1' }, by: 'circuit' };
const found = (compact, noctium) =>
  compare(contract, list, [[deployed, compact]], [[deployed, noctium]], differences);

test('the page follows from the record and the files of this checkout', () => {
  assert.equal(readFileSync(PAGE, 'utf8'), page(record, changedInputs(record)), COMMAND);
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
  assert.deepEqual(parts(refused, { ...refused, text: 'empty' }), [['text']]);
  assert.deepEqual(parts(refused, { ...refused, state: { sum: '2' } }), [['state']]);
  assert.deepEqual(parts(paid, undefined), [['number of answers']]);
});

test('a listed difference still compares the other parts', () => {
  const [compact, noctium] = [
    { ...refused, text: 'expected a cell, received null' }, { ...refused, text: 'missingKey' }];
  const { counts, unlisted } = found(compact, noctium);
  assert.deepEqual([unlisted, counts.pay.listed], [[], { 'read of a missing entry': 1 }]);
  assert.deepEqual(found(compact, { ...noctium, state: {} }).unlisted[0].parts, ['state']);
  assert.deepEqual(found(noctium, compact).unlisted[0].parts, ['text']);
  assert.deepEqual(
    found(paid, { ...paid, published: true, actions: [] }).unlisted[0].parts, ['actions']);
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
  for (const wrong of [[amount, who], [who, 257n], [who, amount, 1n], []]) {
    assert.deepEqual(withoutPublished(all, wrong), { published: false, actions: all });
  }
  assert.deepEqual(withoutPublished(all, [who]).actions, [shows(amount), ...rest]);
  const ballot = read('examples/Ballot/Contract.lean');
  assert.deepEqual(publicArguments(ballot, 'vote'), ['voter', 'sibling', 'commitment']);
  assert.deepEqual(publicArguments(read('examples/Escrow/Contract.lean'), 'refund'), []);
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
  const changed = plants(source).map(({ line, plant, source: text }) =>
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
