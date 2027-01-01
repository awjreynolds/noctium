import assert from 'node:assert/strict';
import { test } from 'node:test';
import { callTwin } from './compact-side.mjs';
import { CONTRACTS } from './contracts.mjs';
import { claimProblems, judgeLedger, ledgerCalls } from './ledger.mjs';
import { PLANNED } from './planned.mjs';

const HASH = '11'.repeat(32);
const SECRET = { kind: 'bytes', values: Array(32).fill(0x22) };
const hashed = { kind: 'bytes', values: Array(32).fill(0x11) };
const unit = { type: 'unit', atoms: [], outputWords: [] };
const at = (height, time = 100) => ({ height, time });

const cell = (index, size, bytes) => [
  { idx: { cached: false, pushPath: false, path: [{ tag: 'value', value: {
    value: [new Uint8Array([index])], alignment: [{ tag: 'atom', value: { tag: 'bytes', length: 1 } }] } }] } },
  { popeq: { cached: true, result: {
    value: [new Uint8Array(bytes)], alignment: [{ tag: 'atom', value: { tag: 'bytes', length: size } }] } } },
];

const step = (id, contract, entry, inputs) => ({ id, lane: id.split('.')[0], contract, entry, inputs });
const STEPS = [
  step('P', 'Pausable', '', { guardianHash: hashed, holder: '7', supply: '300' }),
  step('P.pause', 'Pausable', 'pause', { secret: SECRET }),
  { ...step('P.again', 'Pausable', 'pause', { secret: SECRET }) },
  step('E', 'Escrow', '', { b: hashed, s: hashed, a: hashed, d: '150' }),
  step('E.release', 'Escrow', 'release', { secret: SECRET }),
];

const paused = value => ({ guardian: hashed, paused: value, balances: [['7', '300']] });
const escrow = { deadline: '150', locked: '100', credits: [] };
const event = { version: 1, tag: 8, payload: '' };
const pauseProgram = ['dup', ...cell(0, 32, Array(32).fill(0x11))].map(
  one => one === 'dup' ? { dup: { n: 0 } } : one);
const releaseProgram = [{ dup: { n: 0 } }, ...cell(4, 1, [100])];
const refusal = { before: at(9, 160) };

function rows() {
  const pause = { id: 'P.pause', sealed: { id: 'tx2', program: pauseProgram }, host: unit, event,
    state: paused(true), stateSha256: 's2', inclusion: at(4), receipt: { contractState: [2] } };
  const { receipt: _, inclusion: __, event: ___, ...sent } = pause;
  return [
    { id: 'P', sealed: { id: 'tx1', program: null }, host: null, event: null,
      state: paused(false), stateSha256: 's1', inclusion: at(2), receipt: { contractState: [1] } },
    pause,
    { ...sent, id: 'P.again', refusal: { before: at(6) } },
    { id: 'E', sealed: { id: 'tx3', program: null }, host: null, event: null,
      state: escrow, stateSha256: 's3', inclusion: at(8), receipt: { contractState: [3] } },
    { id: 'E.release', sealed: { id: 'tx4', program: releaseProgram }, host: unit, proof: at(7, 140),
      state: escrow, stateSha256: 's3', refusal },
  ];
}

const plainPaused = value => (
  { balances: [['7', '300']], guardian: HASH, paused: value });
const plainEscrow = { credits: [], deadline: '150', locked: '100' };
const done = { accepted: true, returned: [], types: [], output: [] };
const ANSWERS = [
  { answer: { accepted: true, state: plainPaused('false') }, installed: plainPaused('false') },
  { answer: { ...done, events: [[1, 'paused', 'Bytes 0 0x']], state: plainPaused('true'),
    actions: [['read', 'state / Bytes 1 0x00', `Bytes 32 0x${HASH}`]] },
  installed: plainPaused('true') },
  { installed: plainPaused('true') },
  { answer: { accepted: true, state: plainEscrow }, installed: plainEscrow },
  { answer: { accepted: false, asserted: true, text: 'release expired', state: plainEscrow },
    installed: plainEscrow,
    proved: { ...done, events: [], state: { ...plainEscrow, locked: '0' },
      actions: [['read', 'state / Bytes 1 0x04', 'Bytes 1 0x64']] } },
];

const judged = (saved, answers = ANSWERS) => judgeLedger(ledgerCalls(STEPS, saved, { 'E.release': 'release expired' }), answers);
const unmet = ({ problems }) =>
  problems.filter(text => !text.endsWith('no saved call that the ledger accepted'));

function changed(id, change) {
  const saved = rows().map(row => structuredClone(row));
  change(saved.find(row => row.id === id));
  return judged(saved);
}

function refuses(id, change, parts, place) {
  const result = changed(id, change);
  const [problem] = unmet(result);
  assert.ok(problem?.startsWith(`${id}: ${parts}\n`), problem ?? `${id}: nothing found`);
  assert.equal(unmet(result).length, 1);
  if (place) assert.equal(result.entries[place].different, 1);
}

test('a saved run with the answers of Compact has no difference', () => {
  const { entries, problems } = judged(rows());
  assert.deepEqual(unmet({ problems }), []);
  assert.deepEqual(entries['Pausable.pause'],
    { calls: 1, accepted: 1, refused: 0, sentAgain: 1, different: 0 });
  assert.deepEqual(entries['Escrow.release'],
    { calls: 1, accepted: 0, refused: 1, sentAgain: 0, different: 0 });
  assert.ok(problems.includes('Token.debit: no saved call that the ledger accepted'));
  assert.ok(problems.includes('Escrow.release: no saved call that the ledger accepted'));
});

test('a changed result, state, event or public action is found in its entry', () => {
  const pause = 'Pausable.pause';
  refuses('P.pause', row => { row.host = { type: 'UInt32', atoms: ['01'], outputWords: ['1'] }; },
    'returned, types, output', pause);
  refuses('P.pause', row => { row.state.paused = false; }, 'state, stored bytes: state', pause);
  refuses('P.pause', row => { row.state.balances[0][1] = '299'; },
    'state, stored bytes: state', pause);
  refuses('P.pause', row => { row.event = null; }, 'events', pause);
  refuses('P.pause', row => { row.event.tag = 7; }, 'events', pause);
  refuses('P.pause', row => { row.event.version = 2; }, 'events', pause);
  refuses('P.pause', row => { row.sealed.program = []; row.sealed.id = 'tx2'; }, 'actions', pause);
});

test('the padding of a branch not taken is no public action, and hides none', () => {
  const padding = { noop: { n: 13 } };
  assert.deepEqual(unmet(changed('P.pause', row => { row.sealed.program.push(padding); })), []);
  refuses('P.pause', row => { row.sealed.program = [padding]; }, 'actions', 'Pausable.pause');
});

test('a changed deployment is found in each entry of its contract', () => {
  const { entries } = changed('P', row => { row.state.balances = []; });
  assert.equal(entries['Pausable.pause'].different, 1);
  assert.equal(entries['Pausable.balanceOf'].different, 1);
  assert.equal(entries['Token.debit'].different, 0);
});

test('stored bytes that hold another state than the record says are found', () => {
  const answers = structuredClone(ANSWERS);
  answers[1].installed.paused = 'false';
  assert.match(unmet(judged(rows(), answers))[0], /^P.pause: stored bytes: state\n/);
});

test('a transaction that the ledger accepts twice is found', () => {
  refuses('P.again', row => { Object.assign(row, { receipt: { contractState: [2] }, inclusion: at(7) }); },
    'one transaction accepted twice', 'Pausable.pause');
});

test('a refused call must be refused by Compact, as it was proved before, and change nothing', () => {
  const release = 'Escrow.release';
  refuses('E.release', row => {
    Object.assign(row, { receipt: { contractState: [3] }, inclusion: at(10, 160), event: null });
  }, 'verdict', release);
  refuses('E.release', row => { row.stateSha256 = 's4'; }, 'state after a refusal', release);
  refuses('P.again', row => { row.stateSha256 = 's1'; }, 'state after a refusal');
  refuses('E.release', row => { row.sealed.program = []; }, 'as proved: actions', release);
  const answers = structuredClone(ANSWERS);
  answers[4].proved = { accepted: false, asserted: true, text: 'release expired', state: plainEscrow };
  assert.match(unmet(judged(rows(), answers))[0], /^E.release: as proved: verdict\n/);
});

test('a missing, added or renamed saved call is refused', () => {
  const [first, ...rest] = rows();
  for (const saved of [rest, [...rows(), rows()[1]], [{ ...first, id: 'Q' }, ...rest]]) {
    assert.throws(() => judged(saved), /other saved calls/);
  }
});

test('a kept result of the same files must be the result of this run', () => {
  const inputs = { 'a.mjs': '1' };
  const entries = { 'Token.debit': { calls: 1, different: 0 } };
  const other = { 'Token.debit': { calls: 1, different: 1 } };
  assert.deepEqual(claimProblems({ inputs, entries }, inputs, entries), []);
  assert.match(claimProblems({ inputs, entries }, inputs, other)[0], /claims another result$/);
  assert.deepEqual(claimProblems({ inputs, entries }, { 'a.mjs': '2' }, other), []);
});

test('an error in Compact that is not the expected assertion stops the comparison', () => {
  const stops = (index, part, answer, text) => {
    const answers = structuredClone(ANSWERS);
    answers[index][part] = { accepted: false, state: plainEscrow, ...answer };
    assert.throws(() => judged(rows(), answers), { message: text });
  };
  const broken = { asserted: false, text: 'x.at is not a function' };
  stops(4, 'answer', broken, 'E.release: Compact\'s JavaScript stopped with ' +
    'the error "x.at is not a function", expected the assertion "release expired"');
  stops(4, 'proved', broken, /^E\.release: .*"x\.at is not a function"/);
  stops(4, 'answer', { asserted: false, text: 'release expired' }, /^E\.release: /);
  stops(4, 'answer', { asserted: true, text: 'wrong releaser' }, /"wrong releaser"/);
  stops(1, 'answer', { asserted: true, text: 'release expired' }, /^P\.pause: .*no refusal$/);
  stops(0, 'answer', broken, /^P: .*expected no refusal$/);
});

test('the one planned refusal names an assertion that the checker level also breaks', () => {
  assert.deepEqual(PLANNED.refusals, { 'R.delay': 'release expired' });
  const { entries } = CONTRACTS.find(({ name }) => name === 'Escrow');
  assert.ok(Object.hasOwn(entries.release.breaks, PLANNED.refusals['R.delay']));
});

test('an assertion and a broken program are told apart where Compact runs', async () => {
  const answerOf = async error => {
    const generated = { ledger: () => ({}), Contract: class {
      circuits = { pay: () => { throw error; } };
    } };
    const runtime = { createCircuitContext: () => ({}), dummyContractAddress: () => '' };
    const { answer } = await callTwin({ generated, runtime, source: '' },
      { entries: { pay: { types: {} } } }, {}, { entry: 'pay', inputs: {}, time: 1 });
    return [answer.asserted, answer.text];
  };
  const compact = message => Object.assign(new Error(message), { name: 'CompactError' });
  assert.deepEqual(await answerOf(compact('failed assert: closed')), [true, 'closed']);
  assert.deepEqual(await answerOf(compact('type error: pay')), [false, 'type error: pay']);
  await assert.rejects(answerOf(new TypeError('closed')), { name: 'TypeError', message: 'closed' });
});
