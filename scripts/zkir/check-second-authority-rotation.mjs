import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as ledger from '@midnight-ntwrk/ledger-v9';

const [fixturePath] = process.argv.slice(2);
if (!fixturePath) {
  throw Error('Usage: node check-second-authority-rotation.mjs FUNDED_FIXTURE');
}
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnight-ntwrk/ledger-v9/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.2');
const record = JSON.parse(await readFile(fixturePath, 'utf8'));
assert.equal(record.schemaVersion, 1);
assert.equal(record.profile, 'midnight-ledger-9-zkir-3.2.1');
const fixture = record.authorityStateFixture;
assert.ok(fixture);
assert.deepEqual(fixture.pins, {
  replacement: 'c025a235e11891977a51e71e7005e99360affe936c6d9bef32d54ca4fbcee5e4',
  sibling: '03612c8dae507f1673bed24d896b524718f7614ed1b5d0007aa169b9ee118310',
});
assert.equal(fixture.entrypoint, 'updateValue');
assert.equal(fixture.sibling, 'readValue');
assert.equal(fixture.retiredSignerRejectedBeforeSubmission, true);
assert.equal(fixture.bothRetiredSignersRejectedBeforeSubmission, true);
assert.equal(fixture.retiredBTransactionRejectedAtAdmission, true);
assert.equal(fixture.secondStaleCounterRejectedWithoutMutation, true);

const keys = [29, 30, 31].map((value) =>
  ledger.signatureVerifyingKey(ledger.signingKeyFromBip340(new Uint8Array(32).fill(value))));
const receipts = [fixture.deployment, fixture.installed, fixture.rotation, fixture.secondRotation];
const address = fixture.secondRotation.contractAddress;
for (const [index, receipt] of receipts.entries()) {
  assert.equal(receipt.chain.genesis, '823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d');
  assert.equal(receipt.chain.profile, record.profile);
  assert.equal(receipt.contractAddress, address);
  assert.equal(receipt.blockHash, receipt.finalizedHash);
  assert.equal(receipt.height, receipt.finalizedHeight);
  assert.match(receipt.transactionId, /^[0-9a-f]{64}$/);
  assert.match(receipt.finalizedHash, /^[0-9a-f]{64}$/);
  assert.match(receipt.contractStateHex, /^(?:[0-9a-f]{2})+$/);
  assert.equal(receipt.event, index === 0 ? 'Deploy' : 'Maintain');
  if (index > 0) assert.ok(receipts[index - 1].finalizedHeight < receipt.finalizedHeight);
}

const states = receipts.slice(1).map((receipt) => {
  const bytes = Buffer.from(receipt.contractStateHex, 'hex');
  const state = ledger.ContractState.deserialize(bytes);
  assert.deepEqual(Buffer.from(state.serialize()), bytes);
  return state;
});
const names = states[0].operations().sort();
assert.deepEqual(names, ['readValue', 'updateValue']);
for (const [index, state] of states.entries()) {
  assert.deepEqual(state.operations().sort(), names);
  assert.deepEqual(state.maintenanceAuthority.committee, [keys[index]]);
  assert.equal(state.maintenanceAuthority.threshold, 1);
  assert.equal(state.maintenanceAuthority.counter, BigInt(index + 1));
  for (const name of names) {
    assert.deepEqual(
      Buffer.from(state.operation(name).serialize()),
      Buffer.from(states[0].operation(name).serialize()),
      `rotation changed ${name}`,
    );
  }
  assert.equal(state.data.toString(), states[0].data.toString());
  assert.deepEqual(state.balance, states[0].balance);
}

const signed = [
  [fixture.dataToSignHex, fixture.signatureHex, keys[0], keys[1], 1n, 2n],
  [fixture.secondDataToSignHex, fixture.secondSignatureHex, keys[1], keys[2], 2n, 3n],
];
for (const [hex, signatureHex, signerKey, nextKey, counter, nextCounter] of signed) {
  const update = new ledger.MaintenanceUpdate(
    address,
    [new ledger.ReplaceAuthority(new ledger.ContractMaintenanceAuthority([nextKey], 1, nextCounter))],
    counter,
  );
  assert.equal(update.updates[0].constructor.name, 'ReplaceAuthority');
  const bytes = Buffer.from(hex, 'hex');
  assert.equal(bytes.length, 139);
  assert.deepEqual(Buffer.from(update.dataToSign), bytes);
  const signature = { tag: 'schnorr', value: signatureHex };
  assert.equal(ledger.verifySignature(signerKey, bytes, signature), true);
  assert.equal(ledger.verifySignature(nextKey, bytes, signature), false);
  const stale = new ledger.MaintenanceUpdate(address, update.updates, counter + 1n);
  assert.notDeepEqual(Buffer.from(stale.dataToSign), bytes);
  assert.equal(ledger.verifySignature(signerKey, stale.dataToSign, signature), false);
}
assert.equal(ledger.verifySignature(keys[0], Buffer.from(fixture.secondDataToSignHex, 'hex'),
  { tag: 'schnorr', value: fixture.secondSignatureHex }), false);

console.log(JSON.stringify({
  ledgerWasmVersion: packageInfo.version,
  contractAddress: address,
  operationNames: names,
  counters: states.map((state) => Number(state.maintenanceAuthority.counter)),
  signedUpdateSha256: signed.map(([hex]) => createHash('sha256').update(Buffer.from(hex, 'hex')).digest('hex')),
  receipts: receipts.map((receipt) => ({
    transactionId: receipt.transactionId,
    finalizedHash: receipt.finalizedHash,
    finalizedHeight: receipt.finalizedHeight,
    contractStateSha256: createHash('sha256').update(Buffer.from(receipt.contractStateHex, 'hex')).digest('hex'),
  })),
  verifierMapAndDataUnchanged: true,
  retiredAndStaleRejected: true,
}, null, 2));
