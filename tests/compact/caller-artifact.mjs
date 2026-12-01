import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const [nativeDirectory, receiptPath, bundleDirectory] = process.argv.slice(2);
assert.ok(nativeDirectory && receiptPath && bundleDirectory,
  'usage: node tests/compact/caller-artifact.mjs NATIVE_DIRECTORY RECEIPT BUNDLE');
const read = (path) => readFileSync(path);
const json = (path) => JSON.parse(read(path));
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
const fixture = 'tests/fixtures/caller-artifact';
const compactInfo = json(join(fixture, 'compact-contract-info.json'));
const compactIrPath = join(fixture, 'compact-lookup.zkir');
const compact = json(compactIrPath);
const nativeIrPath = join(nativeDirectory, 'NativeCaller.lookup.zkir');
const nativePlanPath = join(nativeDirectory, 'NativeCaller.lookup.impact.json');
const native = json(nativeIrPath);
const plan = json(nativePlanPath);
const receipt = json(receiptPath);
const manifestPath = join(bundleDirectory, 'manifest.json');
const manifest = json(manifestPath);

assert.equal(compactInfo['compiler-version'], '0.36.1');
assert.equal(compactInfo['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
assert.equal(compactInfo.circuits[0].name, 'lookup');
assert.deepEqual(compactInfo.circuits[0].arguments,
  [{ name: 'enabled', type: { 'type-name': 'Boolean' } }]);
const maybe = compactInfo.circuits[0]['result-type'];
assert.equal(maybe.name, 'Maybe');
assert.deepEqual(maybe.elements.map(({ name }) => name), ['is_some', 'value']);
assert.equal(maybe.elements[1].type.name, 'Either');
assert.deepEqual(maybe.elements[1].type.elements.map(({ name }) => name),
  ['is_left', 'left', 'right']);
assert.equal(maybe.elements[1].type.elements[1].type.name, 'ContractAddress');
assert.equal(maybe.elements[1].type.elements[2].type.name, 'UserAddress');
assert.deepEqual(compact.version, { major: 3, minor: 1 });
assert.equal(compact.do_communications_commitment, true);
assert.deepEqual(compact.outputs, Array(6).fill('Scalar<BLS12-381>'));
assert.deepEqual(compact.instructions.filter((step) => step.op === 'public_input')
  .map((step) => [step.output, step.guard]),
  Array.from({ length: 6 }, (_, index) => [`%caller.${index + 1}`, '%enabled.0']));
assert.ok(compact.instructions.some((step) => step.op === 'impact'
  && step.guard === '%enabled.0' && step.inputs[0] === '0x0d'));

assert.deepEqual(native.version, { major: 3, minor: 2 });
assert.equal(native.do_communications_commitment, true);
assert.deepEqual(native.outputs, Array(6).fill('Scalar<BLS12-381>'));
assert.deepEqual(native.instructions.filter((step) => step.op === 'public_input')
  .map((step) => [step.output, step.guard]), [
    ['%input_enabled', null],
    ['%input_present', '%input_enabled'],
    ['%input_isContract', '%input_enabled'],
    ['%input__noctium_bytes_contractId_0', '%input_enabled'],
    ['%input__noctium_bytes_contractId_1', '%input_enabled'],
    ['%input__noctium_bytes_userId_0', '%input_enabled'],
    ['%input__noctium_bytes_userId_1', '%input_enabled'],
  ]);
assert.equal(plan.targetProfile.zkir, '3.2.1');
assert.equal(plan.entrypoint, 'lookup');
assert.deepEqual(plan.circuit.inputs,
  [{ visibility: 'public', type: 'Bool', name: 'enabled' }]);
assert.deepEqual(plan.reads.map(({ name }) => name),
  ['enabled', 'present', 'isContract', 'contractId', 'userId']);
assert.deepEqual(plan.returns.map(({ name }) => name),
  ['hasCaller', 'contractCaller', 'callerContract', 'callerUser']);
const caller = plan.operations.filter((operation) => operation.op === 'guarded'
  && operation.operation.op === 'readCaller');
assert.equal(caller.length, 1);
assert.deepEqual(caller[0].guard, { name: 'enabled', tag: 'reference' });
assert.deepEqual(['present', 'isContract', 'contractAddress', 'userAddress']
  .map((name) => caller[0].operation[name]),
  ['present', 'isContract', 'contractId', 'userId']);

assert.equal(sha256(read('tests/compact/Caller.compact')), receipt.compactSourceSha256);
assert.equal(sha256(read(compactIrPath)), receipt.compactCircuitSha256);
assert.equal(sha256(read('tests/NativeCaller.lean')), receipt.sourceSha256);
assert.equal(sha256(read(nativeIrPath)), receipt.circuitSha256);
assert.equal(sha256(read(nativePlanPath)), receipt.planSha256);
assert.equal(receipt.profile, 'midnight-ledger-9-zkir-3.2.1');
assert.equal(manifest.profile, receipt.profile);
assert.equal(manifest.compiler.sourceRevision, receipt.compilerRevision);
assert.equal(sha256(read(manifestPath)), receipt.manifestSha256);
for (const entry of manifest.entries) {
  assert.equal(sha256(read(join(bundleDirectory, entry.path))), entry.sha256, entry.role);
}
const roleHash = (role) => manifest.entries.find((entry) => entry.role === role)?.sha256;
assert.equal(roleHash('source'), receipt.sourceSha256);
assert.equal(roleHash('circuit'), receipt.circuitSha256);
assert.equal(roleHash('plan'), receipt.planSha256);
assert.equal(roleHash('verifierKey'), receipt.verifierKeySha256);
assert.equal(roleHash('profile'), receipt.profileSha256);
assert.equal(receipt.entrypoint, 'lookup');
for (const name of ['deployedVerifierMatchesBundle', 'checkerAccepted',
  'wrongCallerRejected', 'alteredPinRejected', 'changedStatementRejected']) {
  assert.equal(receipt[name], true, name);
}
assert.equal(receipt.caller, 'absent');
assert.equal(receipt.recordedBeforeCall, true);
assert.equal(receipt.recordedAfterCall, false);
assert.ok(receipt.call.height > receipt.deployment.height);
assert.notEqual(receipt.call.stateSha256, receipt.deployment.stateSha256);

console.log(JSON.stringify({
  compactCircuitSha256: receipt.compactCircuitSha256,
  nativeCircuitSha256: receipt.circuitSha256,
  manifestSha256: receipt.manifestSha256,
  callTransactionId: receipt.call.transactionId,
}));
