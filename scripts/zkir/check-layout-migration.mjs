import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [reportPath] = process.argv.slice(2);
if (!reportPath || process.argv.length !== 3) {
  throw Error('Usage: node check-layout-migration.mjs REPORT');
}
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');

const report = JSON.parse(await readFile(reportPath, 'utf8'));
assert.equal(report.releaseCredit, false, 'development evidence only');
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
assert.ok(report.manifests && report.pins, 'the record holds no bundle manifests');
function verifierKey(bundle) {
  const manifest = report.manifests[bundle];
  assert.equal(sha256(manifest), report.pins[bundle], `${bundle} manifest`);
  const keys = JSON.parse(manifest).entries.filter(({ role }) => role === 'verifierKey');
  assert.equal(keys.length, 1, `${bundle} verifier key`);
  return keys[0].sha256;
}
const verifiers = {
  prior: { store: verifierKey('prior-store'), total: verifierKey('prior-total') },
  migration: { migrate: verifierKey('migration-migrate') },
  next: { increase: verifierKey('next-increase'), total: verifierKey('next-total') },
};
const { prior, next } = verifiers;
const both = { ...verifiers.migration, ...next };
const expected = [
  ['Deploy', prior, 0n, [0n, 0n], 1],
  ['Call', prior, 0n, [44n, 1n], 1],
  ['Call', prior, 0n, [44n, 1n], 1],
  ['Maintain', both, 1n, [44n, 1n], 1],
  ['Call', both, 1n, [300n, 512n], 2],
  ['Call', both, 1n, [300n, 512n], 2],
  ['Call', both, 1n, [350n, 512n], 2],
  ['Maintain', next, 2n, [350n, 512n], 2],
  ['Call', next, 2n, [355n, 512n], 2],
];
const receipts = report.receipts;
assert.equal(receipts.length, expected.length, 'receipt count');
const address = receipts[0].contractAddress;
let owner;
function checkReceipt(i, row, [event, installed, counter, slots, slotBytes], address) {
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
  const storedForm = [{ tag: 'atom', value: { tag: 'bytes', length: slotBytes } }];
  for (const cell of cells) {
    assert.deepEqual(cell.asCell().alignment, storedForm, `receipt ${i} stored form`);
  }
}
for (const [i, facts] of expected.entries()) checkReceipt(i, receipts[i], facts, address);

function decode(name, hex, row) {
  const extrinsic = Buffer.from(hex, 'hex');
  const start = extrinsic.indexOf(Buffer.from('midnight:transaction'));
  assert.ok(start >= 0, `${name} transaction`);
  const transaction = ledger.Transaction.deserialize('signature', 'proof', 'binding', extrinsic.subarray(start));
  assert.equal(transaction.transactionHash(), row.transactionId, `${name} transaction ID`);
  return transaction;
}
function action(name, row) {
  const transaction = decode(name, report.extrinsics[name], row);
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

// A second funded wallet raced the owner on another contract.
const { competition } = report;
const rival = competition.retirement.contractAddress;
assert.notEqual(rival, address, 'competing contract');
checkReceipt('retirement', competition.retirement, ['Maintain', next, 2n, [350n, 512n], 2], rival);
const contractIntent = (transaction) => transaction.intents.get(1);
const intentHash = (intent) => intent.eraseProofs().eraseSignatures().intentHash(1);
const competing = (name, row) => decode(name, competition.extrinsics[name], row);
const { stranger, owner: late } = competition.upgrade;
const copied = contractIntent(competing('copiedUpgrade', stranger));
const signed = contractIntent(competing('ownerUpgrade', late));
for (const intent of [copied, signed]) {
  assert.equal(intent.actions.length, 1, 'competing upgrade actions');
  assert.ok(intent.actions[0] instanceof ledger.MaintenanceUpdate, 'competing upgrade');
  assert.equal(intent.actions[0].address, rival, 'competing upgrade address');
}
// The stranger's intent is another one, with the owner's update and signature inside.
assert.equal(copied.actions[0].toString(), signed.actions[0].toString(), 'copied update');
assert.deepEqual(copied.actions[0].signatures, signed.actions[0].signatures, 'copied signature');
assert.equal(signed.actions[0].signatures.length, 1, 'owner signature');
assert.notEqual(intentHash(copied), intentHash(signed), 'copied intent');
const { merged, ownerIntentId, ownerTransactionId } = competition.increase;
const combined = competing('mergedIncrease', merged);
assert.notEqual(combined.transactionHash(), ownerTransactionId, 'merged transaction ID');
assert.deepEqual([...combined.intents.keys()].sort(), [1, 2, 3], 'merged segments');
const kept = contractIntent(combined);
assert.equal(intentHash(kept), ownerIntentId, 'the owner\'s intent inside the merged transaction');
assert.ok(kept.actions.length === 1 && kept.actions[0] instanceof ledger.ContractCall, 'merged call');
assert.equal(kept.actions[0].address, rival, 'merged call address');
assert.equal(text(kept.actions[0].entryPoint), 'increase', 'merged entrypoint');
console.log(JSON.stringify({ ledgerPackageVersion: packageInfo.version, contractAddress: address, checkedReceipts: receipts.length, verifiers }));
