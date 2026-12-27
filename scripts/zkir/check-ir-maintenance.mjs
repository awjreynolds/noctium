import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import * as ledger from '@midnightntwrk/ledger-v10';

const [rustLogPath, localnetLogPath] = process.argv.slice(2);
if (!rustLogPath) throw Error('Usage: node check-ir-maintenance.mjs RUST_TEST_LOG [LOCALNET_LOG]');
const packageInfo = JSON.parse(await readFile(new URL('./node_modules/@midnightntwrk/ledger-v10/package.json', import.meta.url)));
assert.equal(packageInfo.version, '1.0.0-rc.2');
// Rust prints a test's name before its first output, on the same line.
const reported = async (path, key) => (await readFile(path, 'utf8')).split('\n').map((line) => {
  try { return JSON.parse(line.slice(line.indexOf('{')))[key]; } catch { return undefined; }
}).find(Boolean);
const fixture = await reported(rustLogPath, 'irMaintenanceAbiFixture');
assert.ok(fixture, 'Rust did not emit the IR maintenance fixture');

const bytes = (hex) => Buffer.from(hex, 'hex');
const hash = (value) => createHash('sha256').update(value).digest('hex');
const states = fixture.statesHex.map((hex) => ledger.ContractState.deserialize(bytes(hex)));
assert.deepEqual(states.map((state) => state.maintenanceAuthority.counter), [0n, 1n, 2n]);
for (const state of states) {
  assert.deepEqual(state.operations().sort(), [fixture.operation, fixture.sibling].sort());
}
const operationBytes = states.map((state) => Buffer.from(state.operation(fixture.operation).serialize()));
const siblingBytes = states.map((state) => Buffer.from(state.operation(fixture.sibling).serialize()));
assert.deepEqual(operationBytes[0], operationBytes[2], 'removal did not restore the operation');
assert.notDeepEqual(operationBytes[0], operationBytes[1], 'insertion did not change the operation');
assert.deepEqual(siblingBytes[0], siblingBytes[1]);
assert.deepEqual(siblingBytes[1], siblingBytes[2]);
assert.deepEqual(states[0].operation(fixture.operation).verifierKey, states[1].operation(fixture.operation).verifierKey);
assert.deepEqual(states[1].operation(fixture.operation).verifierKey, states[2].operation(fixture.operation).verifierKey);

const ir = bytes(fixture.irHex);
const insert = new ledger.MaintenanceUpdate(fixture.address, [new ledger.IrInsert(fixture.operation, ir)], 0n);
const remove = new ledger.MaintenanceUpdate(fixture.address, [new ledger.IrRemove(fixture.operation)], 1n);
assert.equal(insert.updates[0].constructor.name, 'IrInsert');
assert.equal(remove.updates[0].constructor.name, 'IrRemove');
assert.deepEqual(Buffer.from(insert.dataToSign), bytes(fixture.insertDataToSignHex));
assert.deepEqual(Buffer.from(remove.dataToSign), bytes(fixture.removeDataToSignHex));
assert.notDeepEqual(Buffer.from(new ledger.MaintenanceUpdate(fixture.address, [new ledger.IrInsert(fixture.sibling, ir)], 0n).dataToSign), bytes(fixture.insertDataToSignHex));
assert.notDeepEqual(Buffer.from(new ledger.MaintenanceUpdate(fixture.address, [new ledger.IrRemove(fixture.operation)], 0n).dataToSign), bytes(fixture.removeDataToSignHex));
assert.equal(fixture.staleCounterRejected, true);

let localnetReceipts;
let liveIrSha256;
if (localnetLogPath) {
  const run = await reported(localnetLogPath, 'irMaintenanceLocalnet');
  assert.ok(run, 'missing finalized localnet IR maintenance result');
  assert.equal(run.operation, fixture.operation);
  assert.equal(run.sibling, fixture.sibling);
  assert.equal(run.staleCounterRejected, true);
  const liveReceipts = [run.deployment, run.insertion, run.removal];
  for (const receipt of liveReceipts) {
    assert.equal(receipt.contractAddress, run.address);
    assert.equal(receipt.blockHash, receipt.finalizedHash);
  }
  const liveStates = liveReceipts.map((receipt) =>
    ledger.ContractState.deserialize(Uint8Array.from(receipt.contractState)));
  assert.deepEqual(liveStates.map((state) => state.maintenanceAuthority.counter), [0n, 1n, 2n]);
  for (const state of liveStates) assert.deepEqual(state.operations().sort(), [fixture.operation, fixture.sibling].sort());
  assert.deepEqual(Buffer.from(liveStates[0].operation(fixture.operation).serialize()), Buffer.from(liveStates[2].operation(fixture.operation).serialize()));
  assert.deepEqual(Buffer.from(liveStates[0].operation(fixture.sibling).serialize()), Buffer.from(liveStates[1].operation(fixture.sibling).serialize()));
  assert.deepEqual(Buffer.from(liveStates[1].operation(fixture.sibling).serialize()), Buffer.from(liveStates[2].operation(fixture.sibling).serialize()));
  const liveIr = bytes(run.irHex);
  assert.equal(hash(liveIr), run.irSha256);
  const liveInsert = new ledger.MaintenanceUpdate(run.address, [new ledger.IrInsert(run.operation, liveIr)], 0n);
  const liveRemove = new ledger.MaintenanceUpdate(run.address, [new ledger.IrRemove(run.operation)], 1n);
  assert.equal(liveInsert.updates[0].constructor.name, 'IrInsert');
  assert.equal(liveRemove.updates[0].constructor.name, 'IrRemove');
  assert.deepEqual(Buffer.from(liveInsert.dataToSign), bytes(run.insertDataToSignHex));
  assert.deepEqual(Buffer.from(liveRemove.dataToSign), bytes(run.removeDataToSignHex));
  assert.deepEqual(liveReceipts.map((receipt) => receipt.event), ['Deploy', 'Maintain', 'Maintain']);
  const receipt = (entry) => ({
    transactionId: entry.transactionId,
    blockHash: entry.blockHash,
    finalizedHash: entry.finalizedHash,
    finalizedHeight: entry.finalizedHeight,
    contractStateSha256: hash(Buffer.from(entry.contractState)),
  });
  liveIrSha256 = run.irSha256;
  localnetReceipts = {
    deployment: receipt(run.deployment),
    insertion: receipt(run.insertion),
    removal: receipt(run.removal),
  };
}

console.log(JSON.stringify({
  ledgerWasmVersion: packageInfo.version,
  operation: fixture.operation,
  sibling: fixture.sibling,
  counters: [0, 1, 2],
  irSha256: hash(ir),
  insertSignedSha256: hash(bytes(fixture.insertDataToSignHex)),
  removeSignedSha256: hash(bytes(fixture.removeDataToSignHex)),
  stateSha256: fixture.statesHex.map((hex) => hash(bytes(hex))),
  signedBytesMatchLedgerWasm: true,
  siblingAndVerifierUnchanged: true,
  staleCounterRejected: true,
  ...(localnetReceipts ? {liveIrSha256, localnetReceipts} : {}),
}, null, 2));
