import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [fixturePath] = process.argv.slice(2);
if (!fixturePath) {
  throw Error('Usage: node check-second-authority-rotation.mjs FUNDED_FIXTURE');
}
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');
const record = JSON.parse(await readFile(fixturePath, 'utf8'));
assert.equal(record.target, 'midnight-ledger-10-zkir-4.0.0-rc.2');
assert.equal(record.network.genesis, '1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf');
const fixture = record.authorityStateFixture;
assert.ok(fixture);
assert.equal(fixture.entrypoint, 'updateValue');
assert.equal(fixture.sibling, 'readValue');

const receipts = [fixture.deployment, fixture.replacement, fixture.rotation, fixture.secondRotation];
const address = fixture.secondRotation.contractAddress;
for (const [index, receipt] of receipts.entries()) {
  assert.equal(receipt.chain.genesis, record.network.genesis);
  assert.equal(receipt.chain.profile, record.target);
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
const keys = states.map((state) => {
  assert.equal(state.maintenanceAuthority.committee.length, 1);
  return state.maintenanceAuthority.committee[0];
});
assert.equal(new Set(keys.map(({ value }) => value)).size, 3);
const names = states[0].operations().sort();
assert.deepEqual(names, ['readValue', 'updateValue']);
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
for (const [name, bundle] of [['updateValue', 'replacement'], ['readValue', 'sibling']]) {
  assert.equal(sha256(Buffer.from(states[0].operation(name).verifierKey)), record.artifacts[bundle].verifierKeySha256);
}
for (const [index, state] of states.entries()) {
  assert.deepEqual(state.operations().sort(), names);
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

const bindingMismatch = /^noctium_proof_BindingMismatch$/;
const otherVerifier = /^regeneration_failed: the deployed contract does not hold the verifier key/;
const refusals = {
  'the first authority after its replacement': bindingMismatch,
  'the first authority after both rotations': bindingMismatch,
  'the second authority after both rotations': bindingMismatch,
  'the second rotation again under the third authority': /^InvalidCommitteeSignature \{/,
  'the third authority with an old counter': /^ReplayCounterMismatch\(/,
  'the prover key of the operation before its insertion': otherVerifier,
  'the prover key of the operation that was replaced': otherVerifier,
};
assert.deepEqual(Object.keys(fixture.refused ?? {}).sort(), Object.keys(refusals).sort());
for (const [name, reason] of Object.entries(refusals)) assert.match(fixture.refused[name], reason, name);

console.log(JSON.stringify({
  ledgerWasmVersion: packageInfo.version,
  contractAddress: address,
  operationNames: names,
  counters: states.map((state) => Number(state.maintenanceAuthority.counter)),
  signedUpdateSha256: signed.map(([hex]) => sha256(Buffer.from(hex, 'hex'))),
  receipts: receipts.map((receipt) => ({
    transactionId: receipt.transactionId,
    finalizedHash: receipt.finalizedHash,
    finalizedHeight: receipt.finalizedHeight,
    contractStateSha256: sha256(Buffer.from(receipt.contractStateHex, 'hex')),
  })),
  verifierMapAndDataUnchanged: true,
  refused: fixture.refused,
}, null, 2));
