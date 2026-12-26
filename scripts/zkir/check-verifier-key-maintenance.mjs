import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [logPath, priorPath, replacementPath, siblingPath] = process.argv.slice(2);
if (!logPath || !priorPath || !replacementPath || !siblingPath) {
  throw Error('Usage: node check-verifier-key-maintenance.mjs LOCALNET_LOG PRIOR_VK REPLACEMENT_VK SIBLING_VK');
}

const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');
const lines = (await readFile(logPath, 'utf8')).split('\n');
const run = lines.map((line) => {
  try { return JSON.parse(line); } catch { return null; }
}).find((value) => value?.deployment && value?.replacement && value?.call && value?.dataToSignHex);
assert.ok(run, 'missing completed localnet result');

const prior = await readFile(priorPath);
const replacement = await readFile(replacementPath);
const sibling = await readFile(siblingPath);
const bytes = (value) => Buffer.from(value);
const sha256 = (value) => createHash('sha256').update(value).digest('hex');
const states = Object.fromEntries(['deployment', 'replacement', 'call'].map((step) => [
  step, ledger.ContractState.deserialize(Uint8Array.from(run[step].contractState)),
]));
for (const step of ['deployment', 'replacement', 'call']) {
  assert.equal(run[step].contractAddress, run.deployment.contractAddress);
  assert.deepEqual(states[step].operations().sort(), [run.entrypoint, run.sibling].sort());
  assert.deepEqual(bytes(states[step].operation(run.sibling).verifierKey), sibling);
}
assert.deepEqual(bytes(states.deployment.operation(run.entrypoint).verifierKey), prior);
for (const step of ['replacement', 'call']) {
  assert.deepEqual(bytes(states[step].operation(run.entrypoint).verifierKey), replacement);
}
assert.equal(states.deployment.maintenanceAuthority.counter, 0n);
assert.equal(states.replacement.maintenanceAuthority.counter, 1n);
assert.equal(states.call.maintenanceAuthority.counter, 1n);
assert.equal(run.deployment.event, 'Deploy');
assert.equal(run.replacement.event, 'Maintain');
assert.equal(run.call.event, 'Call');
assert.equal(run.oldProofRejected, true);
assert.equal(run.staleCounterRejected, true);

const remove = new ledger.VerifierKeyRemove(run.entrypoint, new ledger.ContractOperationVersion('v5'));
const insert = new ledger.VerifierKeyInsert(run.entrypoint, new ledger.ContractOperationVersionedVerifierKey('v5', replacement));
const update = new ledger.MaintenanceUpdate(run.deployment.contractAddress, [remove, insert], 0n);
const signedBytes = Buffer.from(run.dataToSignHex, 'hex');
assert.deepEqual(bytes(update.dataToSign), signedBytes, 'Rust and Ledger WASM encoded different signed updates');
const reversed = new ledger.MaintenanceUpdate(run.deployment.contractAddress, [insert, remove], 0n);
assert.notDeepEqual(bytes(reversed.dataToSign), signedBytes, 'update order was not bound');
const stale = new ledger.MaintenanceUpdate(run.deployment.contractAddress, [remove, insert], 1n);
assert.notDeepEqual(bytes(stale.dataToSign), signedBytes, 'authority counter was not bound');

const receipt = (step) => {
  const item = run[step];
  return {
    transactionId: item.transactionId,
    blockHash: item.blockHash,
    finalizedHash: item.finalizedHash,
    finalizedHeight: item.finalizedHeight,
    contractStateSha256: sha256(bytes(item.contractState)),
  };
};
console.log(JSON.stringify({
  ledgerPackageVersion: packageInfo.version,
  contractAddress: run.deployment.contractAddress,
  entrypoint: run.entrypoint,
  sibling: run.sibling,
  priorVerifierSha256: sha256(prior),
  replacementVerifierSha256: sha256(replacement),
  siblingVerifierSha256: sha256(sibling),
  signedUpdateSha256: sha256(signedBytes),
  signedUpdateMatchesLedgerWasm: true,
  updateOrderAndCounterBound: true,
  oldProofRejected: true,
  staleCounterRejected: true,
  receipts: Object.fromEntries(['deployment', 'replacement', 'call'].map((step) => [step, receipt(step)])),
}, null, 2));
