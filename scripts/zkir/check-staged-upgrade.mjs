import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [reportPath] = process.argv.slice(2);
if (!reportPath || process.argv.length !== 3) {
  throw Error('Usage: node check-staged-upgrade.mjs REPORT');
}
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');

const report = JSON.parse(await readFile(reportPath, 'utf8'));
assert.equal(report.releaseCredit, false, 'development evidence only');
const receipts = report.receipts;
assert.ok(Array.isArray(receipts), 'receipts must be an array');
assert.equal(receipts.length, 5, 'expected five finalized states');

const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
const pins = {
  prior: '8a2e42da66f62f55e4b7ff05edf81445bd541e2158c6420a51f8a8510058618d',
  replacement: 'bb02375ba9eb3854aaef6b7b0235a51c377138ebee39df28e8770e484ac21e88',
  sibling: 'a376621c6915f53ad3276a5231976c1bda7d192f1b8f4f03e96c1eba5e578f15',
};
const events = ['Deploy', 'Call', 'Maintain', 'Call', 'Maintain'];
const counters = [0n, 0n, 1n, 1n, 2n];
const saved = [0n, 14n, 14n, 15n, 15n];
let owner;
let address;
for (const [i, row] of receipts.entries()) {
  assert.equal(row.event, events[i], `receipt ${i} event`);
  assert.match(row.contractAddress, /^[0-9a-f]{64}$/, `receipt ${i} address`);
  address ??= row.contractAddress;
  assert.equal(row.contractAddress, address, `receipt ${i} address changed`);
  assert.match(row.contractStateHex, /^(?:[0-9a-f]{2})+$/, `receipt ${i} state hex`);
  const bytes = Buffer.from(row.contractStateHex, 'hex');
  assert.equal(row.contractStateBytes, bytes.length, `receipt ${i} state length`);
  assert.equal(row.contractStateSha256, sha256(bytes), `receipt ${i} state digest`);
  const state = ledger.ContractState.deserialize(bytes);
  assert.ok(bytes.equals(state.serialize()), `receipt ${i} canonical state`);
  assert.deepEqual([...state.operations()].sort(), ['readValue', 'updateValue'].sort(), `receipt ${i} operations`);
  assert.equal(sha256(state.operation('updateValue').verifierKey), i < 2 ? pins.prior : pins.replacement, `receipt ${i} verifier`);
  assert.equal(sha256(state.operation('readValue').verifierKey), pins.sibling, `receipt ${i} sibling verifier`);
  const authority = state.maintenanceAuthority;
  assert.equal(authority.counter, counters[i], `receipt ${i} counter`);
  if (i < 4) {
    assert.equal(authority.threshold, 1, `receipt ${i} threshold`);
    assert.equal(authority.committee.length, 1, `receipt ${i} owner count`);
    const currentOwner = JSON.stringify(authority.committee[0]);
    assert.ok(currentOwner && currentOwner !== '{}' && currentOwner !== 'null', 'missing owner');
    owner ??= currentOwner;
    assert.equal(currentOwner, owner, `receipt ${i} owner changed`);
  } else {
    assert.equal(authority.committee.length, 0, 'final authority unlocked');
    assert.ok(authority.threshold > authority.committee.length, 'final authority not locked');
  }
  assert.equal(state.balance.size, 0, `receipt ${i} balance`);
  const slots = state.data.state.asArray();
  assert.ok(slots && slots.length === 1, `receipt ${i} data shape`);
  const cell = slots[0].asCell();
  assert.equal(ledger.valueToBigInt(cell.value), saved[i], `receipt ${i} saved cell`);
}

// Decode each finalized maintenance transaction and compare it with what the owner was shown.
const tag = Buffer.from('midnight:transaction');
const proposals = report.recoveries?.filter(({ proposal }) => proposal) ?? [];
if (proposals.length) assert.equal(proposals.length, 2, 'expected two proposals');
for (const [i, { proposal, extrinsicHex }] of proposals.entries()) {
  const row = receipts[2 * i + 2];
  const extrinsic = Buffer.from(extrinsicHex, 'hex');
  const start = extrinsic.indexOf(tag);
  assert.ok(start >= 0, `proposal ${i} transaction`);
  const transaction = ledger.Transaction.deserialize('signature', 'proof', 'binding', extrinsic.subarray(start));
  assert.equal(transaction.transactionHash(), row.transactionId, `proposal ${i} transaction ID`);
  const intents = [...transaction.intents.values()].filter(({ actions }) => actions.length);
  assert.equal(intents.length, 1, `proposal ${i} intents`);
  const [{ ttl, actions }] = intents;
  assert.equal(actions.length, 1, `proposal ${i} actions`);
  assert.ok(actions[0] instanceof ledger.MaintenanceUpdate, `proposal ${i} action`);
  assert.equal(BigInt(ttl.getTime()), BigInt(proposal.ttl) * 1000n, `proposal ${i} finalized TTL`);
  assert.equal(actions[0].counter, BigInt(proposal.counter), `proposal ${i} counter`);
  assert.equal(Buffer.from(actions[0].dataToSign).toString('hex'), proposal.signingBytesHex, `proposal ${i} signing bytes`);
  assert.equal(sha256(actions[0].dataToSign), proposal.signingBytesSha256, `proposal ${i} signing digest`);
}
console.log(JSON.stringify({ checkedProposals: proposals.length, ledgerPackageVersion: packageInfo.version, contractAddress: address, checkedReceipts: receipts.length, verifierPins: pins }));
