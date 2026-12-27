import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [rustLogPath, evidencePath, fundedFixturePath] = process.argv.slice(2);
if (!rustLogPath || !evidencePath || !fundedFixturePath) {
  throw Error('Usage: node check-authority-rotation.mjs RUST_TEST_LOG NATIVE_EVIDENCE FUNDED_FIXTURE');
}

const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');
const lines = (await readFile(rustLogPath, 'utf8')).split('\n');
const fixture = lines.map((line) => {
  try { return JSON.parse(line).authorityRotationAbiFixture; } catch { return undefined; }
}).find(Boolean);
assert.ok(fixture, 'Rust did not emit the authority rotation fixture');
const native = JSON.parse(await readFile(evidencePath, 'utf8'));
assert.equal(native.profile, 'midnight-ledger-10-zkir-4.0.0-rc.2');
assert.equal(fixture.address, native.contract.address);

const signer = ledger.signingKeyFromBip340(new Uint8Array(32).fill(29));
const successor = ledger.signingKeyFromBip340(new Uint8Array(32).fill(30));
const signerKey = ledger.signatureVerifyingKey(signer);
const nextKey = ledger.signatureVerifyingKey(successor);
assert.deepEqual(signerKey, {tag: 'schnorr', value: fixture.signerKeyHex});
assert.deepEqual(nextKey, {tag: 'schnorr', value: fixture.nextKeyHex});
const authority = new ledger.ContractMaintenanceAuthority([nextKey], fixture.threshold, BigInt(fixture.nextCounter));
const update = new ledger.MaintenanceUpdate(
  fixture.address, [new ledger.ReplaceAuthority(authority)], BigInt(fixture.counter),
);
assert.equal(update.updates.length, 1);
assert.equal(update.updates[0].constructor.name, fixture.tag);
assert.deepEqual(update.updates[0].authority.committee, [nextKey]);
assert.equal(update.updates[0].authority.threshold, 1);
assert.equal(update.updates[0].authority.counter, 2n);
assert.equal(update.counter, 1n);
assert.equal(fixture.tag, 'ReplaceAuthority');
assert.equal(fixture.counter, 1);
assert.equal(fixture.nextCounter, 2);
const bytes = Buffer.from(fixture.dataToSignHex, 'hex');
assert.equal(bytes.length, 139);
const signature = {tag: 'schnorr', value: fixture.signatureHex};
assert.deepEqual(Buffer.from(update.dataToSign), bytes, 'Rust and Ledger WASM signed different bytes');
assert.equal(ledger.verifySignature(signerKey, bytes, signature), true);
assert.equal(ledger.verifySignature(nextKey, bytes, signature), false);

const stale = new ledger.MaintenanceUpdate(fixture.address, [new ledger.ReplaceAuthority(authority)], 2n);
assert.notDeepEqual(Buffer.from(stale.dataToSign), bytes);
assert.equal(ledger.verifySignature(signerKey, stale.dataToSign, signature), false);
const wrongAddress = `${fixture.address.slice(0, -2)}00`;
assert.notEqual(wrongAddress, fixture.address);
const wrongContract = new ledger.MaintenanceUpdate(wrongAddress, [new ledger.ReplaceAuthority(authority)], 1n);
assert.notDeepEqual(Buffer.from(wrongContract.dataToSign), bytes);
assert.equal(ledger.verifySignature(signerKey, wrongContract.dataToSign, signature), false);

const stages = native.authoritySequence;
assert.equal(stages.installRemainingVerifiers.counterAfter, 1);
assert.equal(stages.rotateAuthority.counterBefore, fixture.counter);
assert.equal(stages.rotateAuthority.counterAfter, fixture.nextCounter);
assert.equal(stages.rotateAuthority.currentAuthority, 'A');
assert.equal(stages.rotateAuthority.nextAuthority, 'B');
assert.equal(native.contract.finalOperationCount, 16);
assert.equal(native.contract.operationNames.length, 16);
assert.equal(native.contract.operationMapUnchangedAfterInstallationAndRotation, true);
assert.equal(stages.staleAuthorityProbe.stateTokenRetained, true);
assert.equal(stages.staleAuthorityProbe.transactionSubmitted, false);
assert.equal(stages.lockMaintenance.counterBefore, 2);
assert.equal(stages.lockMaintenance.counterAfter, 3);
assert.equal(stages.lockMaintenance.committeeEmpty, true);
assert.equal(stages.lockMaintenance.operationCount, 16);

const rotationReceipt = stages.rotateAuthority.receipt.receipt;
assert.equal(rotationReceipt.event, 'Maintain');
assert.equal(rotationReceipt.contractAddress, fixture.address);
assert.equal(rotationReceipt.transactionId, '9936f3a9792c655a4408de0cede330398fd2f56b6d936b1ce71001a6cb9986aa');
assert.equal(rotationReceipt.finalizedHash, '6a75f4e6e169c6e4276cd2a480920e59785cb0e28c0963c69474fe87f0b5697d');
assert.equal(rotationReceipt.blockHash, rotationReceipt.finalizedHash);
assert.equal(rotationReceipt.finalizedHeight, '51');
assert.equal(rotationReceipt.contractStateSha256, '3cc52ba9ac44fd024704d13139c62bb8c1a2921faa5f7309bf3697d416a1ce08');
const lockReceipt = stages.lockMaintenance.receipt.receipt;
assert.equal(lockReceipt.event, 'Maintain');
assert.equal(lockReceipt.contractAddress, fixture.address);
assert.equal(lockReceipt.transactionId, '7019ad918aedc8f52cb9ce92ca439cdeb14023acd0f97d6c718e8dbbc80d2126');
assert.equal(lockReceipt.finalizedHash, '6e6d1dac07e3d02f97bf0df4009150f29f4c3ed076ea408ed22fc796b1cc9e52');
assert.equal(lockReceipt.blockHash, lockReceipt.finalizedHash);
assert.equal(lockReceipt.finalizedHeight, '54');
assert.equal(lockReceipt.contractStateSha256, 'c56d910aaeff961fcc31ec147dda1e46421597d970cc9991c5f9038604a7fc19');

const fundedRecord = JSON.parse(await readFile(fundedFixturePath, 'utf8'));
assert.equal(fundedRecord.schemaVersion, 1);
assert.equal(fundedRecord.profile, native.profile);
const funded = fundedRecord.authorityStateFixture;
assert.ok(funded, 'Rust did not emit the funded authority state fixture');
assert.equal(funded.entrypoint, 'updateValue');
assert.equal(funded.sibling, 'readValue');
assert.equal(funded.retiredSignerRejectedBeforeSubmission, true);
assert.equal(funded.deployment.event, 'Deploy');
assert.equal(funded.deployment.chain.genesis, native.network.genesis);
assert.equal(funded.installed.chain.genesis, native.network.genesis);
assert.equal(funded.rotation.chain.genesis, native.network.genesis);
assert.ok(funded.deployment.finalizedHeight < funded.installed.finalizedHeight);
assert.ok(funded.installed.finalizedHeight < funded.rotation.finalizedHeight);
const receiptBytes = (receipt) => {
  assert.equal(receipt.event, 'Maintain');
  assert.equal(receipt.contractAddress, funded.rotation.contractAddress);
  assert.equal(receipt.height, receipt.finalizedHeight);
  assert.equal(receipt.blockHash, receipt.finalizedHash);
  assert.match(receipt.transactionId, /^[0-9a-f]{64}$/);
  assert.match(receipt.contractStateHex, /^(?:[0-9a-f]{2})+$/);
  return Uint8Array.from(Buffer.from(receipt.contractStateHex, 'hex'));
};
const installedBytes = receiptBytes(funded.installed);
const rotatedBytes = receiptBytes(funded.rotation);
const installedState = ledger.ContractState.deserialize(installedBytes);
const rotatedState = ledger.ContractState.deserialize(rotatedBytes);
assert.deepEqual(Buffer.from(installedState.serialize()), Buffer.from(installedBytes));
assert.deepEqual(Buffer.from(rotatedState.serialize()), Buffer.from(rotatedBytes));
const installedNames = installedState.operations().sort();
const rotatedNames = rotatedState.operations().sort();
assert.deepEqual(installedNames, ['readValue', 'updateValue']);
assert.deepEqual(rotatedNames, installedNames);
for (const name of installedNames) {
  assert.deepEqual(
    Buffer.from(rotatedState.operation(name).verifierKey),
    Buffer.from(installedState.operation(name).verifierKey),
    `rotation changed ${name}'s verifier key`,
  );
}
assert.deepEqual(installedState.maintenanceAuthority.committee, [signerKey]);
assert.equal(installedState.maintenanceAuthority.threshold, 1);
assert.equal(installedState.maintenanceAuthority.counter, 1n);
assert.deepEqual(rotatedState.maintenanceAuthority.committee, [nextKey]);
assert.equal(rotatedState.maintenanceAuthority.threshold, 1);
assert.equal(rotatedState.maintenanceAuthority.counter, 2n);
const fundedUpdate = new ledger.MaintenanceUpdate(
  funded.rotation.contractAddress,
  [new ledger.ReplaceAuthority(new ledger.ContractMaintenanceAuthority([nextKey], 1, 2n))],
  1n,
);
const fundedSignedBytes = Buffer.from(funded.dataToSignHex, 'hex');
assert.deepEqual(Buffer.from(fundedUpdate.dataToSign), fundedSignedBytes);
assert.equal(fundedSignedBytes.length, 139);
const fundedSignature = {tag: 'schnorr', value: funded.signatureHex};
assert.equal(ledger.verifySignature(signerKey, fundedSignedBytes, fundedSignature), true);
assert.equal(ledger.verifySignature(nextKey, fundedSignedBytes, fundedSignature), false);
const fundedStale = new ledger.MaintenanceUpdate(
  funded.rotation.contractAddress, fundedUpdate.updates, 2n,
);
assert.equal(ledger.verifySignature(signerKey, fundedStale.dataToSign, fundedSignature), false);
const fundedWrongAddress = `${funded.rotation.contractAddress.slice(0, -2)}00`;
assert.notEqual(fundedWrongAddress, funded.rotation.contractAddress);
const fundedWrongContract = new ledger.MaintenanceUpdate(
  fundedWrongAddress, fundedUpdate.updates, 1n,
);
assert.equal(ledger.verifySignature(signerKey, fundedWrongContract.dataToSign, fundedSignature), false);
assert.equal(funded.rotation.contractAddress, funded.installed.contractAddress);
assert.notDeepEqual(Buffer.from(installedBytes), Buffer.from(rotatedBytes));
const fundedRotationStateSha256 = createHash('sha256').update(rotatedBytes).digest('hex');

console.log(JSON.stringify({
  ledgerWasmVersion: packageInfo.version,
  operationTag: fixture.tag,
  signerAuthority: fixture.signerKeyHex,
  nextAuthority: fixture.nextKeyHex,
  counter: [fixture.counter, fixture.nextCounter],
  signedUpdateSha256: createHash('sha256').update(bytes).digest('hex'),
  rustSignedBytesMatchLedgerWasm: true,
  retiredSignerRejectedByNewAuthority: true,
  staleCounterAndWrongContractInvalidateSignature: true,
  operationNames: native.contract.operationNames,
  nativeRotationReceipt: rotationReceipt,
  nativeLockReceipt: lockReceipt,
  funded: {
    contractAddress: funded.rotation.contractAddress,
    installedTransactionId: funded.installed.transactionId,
    rotationTransactionId: funded.rotation.transactionId,
    rotationFinalizedHeight: funded.rotation.finalizedHeight,
    rotationFinalizedHash: funded.rotation.finalizedHash,
    rotationStateSha256: fundedRotationStateSha256,
    signedUpdateSha256: createHash('sha256').update(fundedSignedBytes).digest('hex'),
    operationNames: rotatedNames,
    verifierKeysUnchanged: true,
    authorityRotated: true,
    retiredSignerRejectedBeforeSubmission: true,
    staleCounterAndWrongContractInvalidateSignature: true,
  },
}, null, 2));
