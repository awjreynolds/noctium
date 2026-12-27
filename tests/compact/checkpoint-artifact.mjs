import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { finalizedCall, profile, sha256 } from './support/finalized-call.mjs';

const [noctiumOutput, recordPath] = process.argv.slice(2);
assert.ok(noctiumOutput && recordPath, 'usage: node tests/compact/checkpoint-artifact.mjs NOCTIUM_OUTPUT RECORD');
const json = (path) => JSON.parse(readFileSync(path));
const fixture = 'tests/fixtures/checkpoint-artifact';
const compactSource = 'tests/compact/Checkpoint.compact';
const compactIrPath = join(fixture, 'compact-apply.zkir');
const compactInfo = json(join(fixture, 'compact-contract-info.json'));
const compact = json(compactIrPath);
const nativeIrPath = join(noctiumOutput, 'NativeCheckpoint.apply.zkir');
const nativePlanPath = join(noctiumOutput, 'NativeCheckpoint.apply.impact.json');
const native = json(nativeIrPath);
const plan = json(nativePlanPath);

assert.equal(compactInfo['compiler-version'], '0.38.0');
assert.equal(compactInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
assert.equal(sha256(compactSource), 'd5c895eb3c25b043df8fae0f5a4742428b45ddf7bb98a3868e22e3393585c4b7');
assert.equal(sha256(compactIrPath), 'b4412636e9a434d932d5907e400476558ae62e497aa75afecc1c779b880d625a');
assert.equal(compactInfo.circuits[0].name, 'apply');
assert.deepEqual(compactInfo.circuits[0].arguments, [{ name: 'enabled', type: { 'type-name': 'Boolean' } }]);
assert.equal(compactInfo.circuits[0]['result-type']['type-name'], 'Field');
assert.deepEqual(compact.version, { major: 4, minor: 0 });
assert.equal(compact.do_communications_commitment, true);
assert.deepEqual(compact.inputs, [{ name: '%enabled.0', type: 'Scalar<BLS12-381>' }]);
assert.deepEqual(compact.outputs, ['Scalar<BLS12-381>']);
assert.equal(compact.instructions.filter((step) => step.op === 'public_input').length, 1);
assert.equal(compact.instructions.filter((step) => step.op === 'impact' && step.inputs[0] === '0xff').length, 1);
assert.equal(compact.instructions.find((step) => step.op === 'impact' && step.inputs[0] === '0xff').guard, '%enabled.0');

assert.deepEqual(native.version, { major: 4, minor: 0 });
assert.equal(native.do_communications_commitment, true);
assert.deepEqual(native.outputs, ['Scalar<BLS12-381>']);
assert.deepEqual(native.inputs, []);
assert.deepEqual(native.instructions.filter((step) => step.op === 'public_input').map((step) => step.output), ['%input_enabled', '%input_result']);
assert.equal(native.instructions.filter((step) => step.op === 'impact' && step.inputs[0] === '0xff').length, 1);
assert.equal(native.instructions.find((step) => step.op === 'impact' && step.inputs[0] === '0xff').guard, '%input_enabled');
assert.equal(plan.target, profile);
assert.equal(plan.entrypoint, 'apply');
assert.equal(plan.nativeCircuitFile, 'NativeCheckpoint.apply.zkir');
assert.deepEqual(plan.circuit.inputs, [{ visibility: 'public', type: 'Bool', name: 'enabled' }]);
assert.deepEqual(plan.returns.map(({ name, visibility, type }) => ({ name, visibility, type })), [{ name: 'current', visibility: 'public', type: 'Native' }]);
assert.equal(plan.operations.filter((step) => step.op === 'guarded' && step.operation.op === 'checkpoint').length, 1);

const call = finalizedCall(recordPath, {
  label: 'apply', entrypoint: 'NativeCheckpoint.apply', source: 'tests/NativeCheckpoint.lean',
  circuit: nativeIrPath, plan: nativePlanPath,
});

console.log(JSON.stringify({
  compactSourceSha256: sha256(compactSource),
  compactIrSha256: sha256(compactIrPath),
  nativeCircuitSha256: sha256(nativeIrPath),
  manifestSha256: call.manifestSha256,
  callTransactionId: call.transactionId,
}));
