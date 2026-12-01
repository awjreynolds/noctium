import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const [noctiumOutput, receiptPath, bundlePath] = process.argv.slice(2);
assert.ok(noctiumOutput && receiptPath && bundlePath, 'usage: node tests/compact/checkpoint-artifact.mjs NOCTIUM_OUTPUT RECEIPT BUNDLE');
const read = (path) => readFileSync(path);
const json = (path) => JSON.parse(read(path));
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex');
const fixture = 'tests/fixtures/checkpoint-artifact';
const compactSource = read('tests/compact/Checkpoint.compact');
const compactInfo = json(join(fixture, 'compact-contract-info.json'));
const compact = json(join(fixture, 'compact-apply.zkir'));
const nativeSource = read('tests/NativeCheckpoint.lean');
const nativeIrPath = join(noctiumOutput, 'NativeCheckpoint.apply.zkir');
const nativePlanPath = join(noctiumOutput, 'NativeCheckpoint.apply.impact.json');
const native = json(nativeIrPath);
const plan = json(nativePlanPath);
const receipt = json(receiptPath);
const manifestPath = join(bundlePath, 'manifest.json');
const manifest = json(manifestPath);

assert.equal(compactInfo['compiler-version'], '0.36.1');
assert.equal(compactInfo['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
assert.equal(digest(compactSource), '38babddd3b317ee651a171cb29d2255961aec3a284106065fd72865a823141be');
assert.equal(digest(read(join(fixture, 'compact-apply.zkir'))), '743640102b4ad7e07fd44ad4a2719e1fd58b3b5b36a328d996edbae99c471099');
assert.equal(compactInfo.circuits[0].name, 'apply');
assert.deepEqual(compactInfo.circuits[0].arguments, [{ name: 'enabled', type: { 'type-name': 'Boolean' } }]);
assert.equal(compactInfo.circuits[0]['result-type']['type-name'], 'Field');
assert.deepEqual(compact.version, { major: 3, minor: 1 });
assert.equal(compact.do_communications_commitment, true);
assert.deepEqual(compact.inputs, [{ name: '%enabled.0', type: 'Scalar<BLS12-381>' }]);
assert.deepEqual(compact.outputs, ['Scalar<BLS12-381>']);
assert.equal(compact.instructions.filter((step) => step.op === 'public_input').length, 1);
assert.equal(compact.instructions.filter((step) => step.op === 'impact' && step.inputs[0] === '0xff').length, 1);
assert.equal(compact.instructions.find((step) => step.op === 'impact' && step.inputs[0] === '0xff').guard, '%enabled.0');

assert.deepEqual(native.version, { major: 3, minor: 2 });
assert.equal(native.do_communications_commitment, true);
assert.deepEqual(native.outputs, ['Scalar<BLS12-381>']);
assert.deepEqual(native.inputs, []);
assert.deepEqual(native.instructions.filter((step) => step.op === 'public_input').map((step) => step.output), ['%input_enabled', '%input_result']);
assert.equal(native.instructions.filter((step) => step.op === 'impact' && step.inputs[0] === '0xff').length, 1);
assert.equal(native.instructions.find((step) => step.op === 'impact' && step.inputs[0] === '0xff').guard, '%input_enabled');
assert.equal(plan.targetProfile.zkir, '3.2.1');
assert.equal(plan.entrypoint, 'apply');
assert.equal(plan.nativeCircuitFile, 'NativeCheckpoint.apply.zkir');
assert.deepEqual(plan.circuit.inputs, [{ visibility: 'public', type: 'Bool', name: 'enabled' }]);
assert.deepEqual(plan.returns.map(({ name, visibility, type }) => ({ name, visibility, type })), [{ name: 'current', visibility: 'public', type: 'Native' }]);
assert.equal(plan.operations.filter((step) => step.op === 'guarded' && step.operation.op === 'checkpoint').length, 1);

assert.equal(digest(nativeSource), receipt.sourceSha256);
assert.equal(digest(read(nativeIrPath)), receipt.circuitSha256);
assert.equal(digest(read(nativePlanPath)), receipt.planSha256);
assert.equal(receipt.profile, 'midnight-ledger-9-zkir-3.2.1');
assert.equal(manifest.profile, receipt.profile);
assert.equal(manifest.compiler.sourceRevision, receipt.compilerRevision);
assert.equal(digest(read(manifestPath)), receipt.manifestSha256);
for (const entry of manifest.entries) {
  assert.equal(digest(read(join(bundlePath, entry.path))), entry.sha256, entry.role);
}
const roleHash = (role) => manifest.entries.find((entry) => entry.role === role)?.sha256;
assert.equal(roleHash('source'), receipt.sourceSha256);
assert.equal(roleHash('circuit'), receipt.circuitSha256);
assert.equal(roleHash('plan'), receipt.planSha256);
assert.equal(roleHash('verifierKey'), receipt.verifierKeySha256);
assert.equal(roleHash('profile'), receipt.profileSha256);
assert.equal(receipt.entrypoint, 'apply');
assert.equal(receipt.checkerAccepted, true);
assert.equal(receipt.deployedVerifierMatchesBundle, true);
for (const key of ['otherOperationKeyRejected', 'wrongProfileRejected', 'changedStatementRejected']) {
  assert.equal(receipt[key], true, key);
}
assert.ok(receipt.call.height > receipt.deployment.height);
assert.notEqual(receipt.call.stateSha256, receipt.deployment.stateSha256);

console.log(JSON.stringify({
  compactSourceSha256: digest(compactSource),
  compactIrSha256: digest(read(join(fixture, 'compact-apply.zkir'))),
  compactIr: '3.1',
  nativeIr: '3.2.1',
  nativeManifestSha256: receipt.manifestSha256,
  finalizedCall: receipt.call.transactionId,
}));
