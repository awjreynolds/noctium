import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as ledger from '@midnight-ntwrk/ledger-v9';

const [reportPath] = process.argv.slice(2);
if (!reportPath || process.argv.length !== 3) {
  throw Error('Usage: node check-layout-migration.mjs REPORT');
}
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnight-ntwrk/ledger-v9/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.2');

const report = JSON.parse(await readFile(reportPath, 'utf8'));
assert.equal(report.releaseCredit, false, 'development evidence only');
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
const verifiers = {
  prior: {
    store: 'b43fbecfe412f09fa23add2bb69b30ff78566c602619c88eee59cdbb9557810e',
    total: 'bba1e182750879438d9ecc504f263fc31bf6664c0f4c90977f24731f79560b69',
  },
  migration: { migrate: '09b005a254ca45a8a82c6dd01664ffe412547c49827b22b576b939908828c365' },
  next: {
    increase: 'e063b53916810a4f548d4c40d7deb83cb77bd1cea95279c68b385d4139f397a0',
    total: '833783abc9e5f0429af6528b5933e784a0453debbe29db17beeca79a291843eb',
  },
};
const { prior, next } = verifiers;
const both = { ...verifiers.migration, ...next };
// Event, installed verifiers, authority counter and the two raw slots after each transaction.
const expected = [
  ['Deploy', prior, 0n, [0n, 0n]],
  ['Call', prior, 0n, [44n, 1n]],
  ['Call', prior, 0n, [44n, 1n]],
  ['Maintain', both, 1n, [44n, 1n]],
  ['Call', both, 1n, [300n, 512n]],
  ['Call', both, 1n, [300n, 512n]],
  ['Call', both, 1n, [350n, 512n]],
  ['Maintain', next, 2n, [350n, 512n]],
  ['Call', next, 2n, [355n, 512n]],
];
const receipts = report.receipts;
assert.equal(receipts.length, expected.length, 'receipt count');
const address = receipts[0].contractAddress;
let owner;
for (const [i, [event, installed, counter, slots]] of expected.entries()) {
  const row = receipts[i];
  assert.equal(row.event, event, `receipt ${i} event`);
  assert.equal(row.contractAddress, address, `receipt ${i} address`);
  const bytes = Buffer.from(row.contractStateHex, 'hex');
  assert.equal(row.contractStateHex, bytes.toString('hex'), `receipt ${i} state hex`);
  assert.equal(row.contractStateBytes, bytes.length, `receipt ${i} state length`);
  assert.equal(row.contractStateSha256, sha256(bytes), `receipt ${i} state digest`);
  const state = ledger.ContractState.deserialize(bytes);
  assert.ok(bytes.equals(state.serialize()), `receipt ${i} canonical state`);
  assert.deepEqual([...state.operations()].sort(), Object.keys(installed).sort(), `receipt ${i} operations`);
  for (const [name, verifier] of Object.entries(installed)) {
    assert.equal(sha256(state.operation(name).verifierKey), verifier, `receipt ${i} ${name} verifier`);
  }
  const authority = state.maintenanceAuthority;
  assert.equal(authority.counter, counter, `receipt ${i} counter`);
  if (counter < 2n) {
    assert.equal(authority.threshold, 1, `receipt ${i} threshold`);
    assert.equal(authority.committee.length, 1, `receipt ${i} owner count`);
    owner ??= JSON.stringify(authority.committee[0]);
    assert.ok(owner && owner !== '{}', 'missing owner');
    assert.equal(JSON.stringify(authority.committee[0]), owner, `receipt ${i} owner changed`);
  } else {
    assert.ok(authority.committee.length === 0 && authority.threshold > 0, `receipt ${i} lock`);
  }
  assert.equal(state.balance.size, 0, `receipt ${i} balance`);
  const cells = state.data.state.asArray();
  assert.equal(cells?.length, 2, `receipt ${i} slot count`);
  assert.deepEqual(cells.map((cell) => ledger.valueToBigInt(cell.asCell().value)), slots, `receipt ${i} slots`);
}

function action(name, row) {
  const extrinsic = Buffer.from(report.extrinsics[name], 'hex');
  const start = extrinsic.indexOf(Buffer.from('midnight:transaction'));
  assert.ok(start >= 0, `${name} transaction`);
  const transaction = ledger.Transaction.deserialize('signature', 'proof', 'binding', extrinsic.subarray(start));
  assert.equal(transaction.transactionHash(), row.transactionId, `${name} transaction ID`);
  const actions = [...transaction.intents.values()].flatMap((intent) => intent.actions);
  assert.equal(actions.length, 1, `${name} actions`);
  assert.equal(actions[0].address, address, `${name} address`);
  return actions[0];
}
const text = (name) => (typeof name === 'string' ? name : Buffer.from(name).toString());
function updates(name, index) {
  const change = action(name, receipts[index]);
  assert.ok(change instanceof ledger.MaintenanceUpdate, `${name} action`);
  assert.equal(change.counter, expected[index][2] - 1n, `${name} counter`);
  return change.updates.map((update) => {
    if (update instanceof ledger.VerifierKeyRemove) return `remove ${text(update.operation)}`;
    if (update instanceof ledger.VerifierKeyInsert) return `insert ${text(update.operation)}`;
    if (update instanceof ledger.ReplaceAuthority) return `authority ${update.authority.committee.length}`;
    throw Error(`${name} has an unexpected update`);
  });
}
// One signed update carries the whole verifier change. It has no field for contract data.
const upgrade = updates('upgrade', 3);
assert.deepEqual(upgrade.slice(0, 2).sort(), ['remove store', 'remove total'], 'upgrade removals');
assert.deepEqual(upgrade.slice(2).sort(), ['insert increase', 'insert migrate', 'insert total'], 'upgrade insertions');
assert.deepEqual(updates('retirement', 7), ['remove migrate', 'authority 0'], 'retirement updates');
const migration = action('migration', receipts[4]);
assert.ok(migration instanceof ledger.ContractCall, 'migration action');
assert.equal(text(migration.entryPoint), 'migrate', 'migration entrypoint');
console.log(JSON.stringify({ ledgerPackageVersion: packageInfo.version, contractAddress: address, checkedReceipts: receipts.length, verifiers }));
