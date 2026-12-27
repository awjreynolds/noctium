import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { finalizedCall, profile, sha256 } from './support/finalized-call.mjs';

const [nativeDirectory, recordPath] = process.argv.slice(2);
assert.ok(nativeDirectory && recordPath,
  'usage: node tests/compact/caller-artifact.mjs NATIVE_DIRECTORY RECORD');
const json = (path) => JSON.parse(readFileSync(path));
const fixture = 'tests/fixtures/caller-artifact';
const compactInfo = json(join(fixture, 'compact-contract-info.json'));
const compactIrPath = join(fixture, 'compact-lookup.zkir');
const compact = json(compactIrPath);
const nativeIrPath = join(nativeDirectory, 'NativeCaller.lookup.zkir');
const nativePlanPath = join(nativeDirectory, 'NativeCaller.lookup.impact.json');
const native = json(nativeIrPath);
const plan = json(nativePlanPath);

assert.equal(compactInfo['compiler-version'], '0.38.0');
assert.equal(compactInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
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
assert.deepEqual(compact.version, { major: 4, minor: 0 });
assert.equal(compact.do_communications_commitment, true);
assert.deepEqual(compact.outputs, Array(6).fill('Scalar<BLS12-381>'));
assert.deepEqual(compact.instructions.filter((step) => step.op === 'public_input')
  .map((step) => [step.output, step.guard]),
  Array.from({ length: 6 }, (_, index) => [`%caller.${index + 1}`, '%enabled.0']));
assert.ok(compact.instructions.some((step) => step.op === 'impact'
  && step.guard === '%enabled.0' && step.inputs[0] === '0x0d'));

assert.deepEqual(native.version, { major: 4, minor: 0 });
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
assert.equal(plan.target, profile);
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

assert.equal(sha256('tests/compact/Caller.compact'),
  '1a0135ad2acd518ed61c1b52b9f54ff1c041faa788e6027dda9fb9f4d2bd7724');
assert.equal(sha256(compactIrPath),
  '3847d724640afe83f8e9645cca4dc00091675ac66f0db5a2f05bd4f522e83312');
const call = finalizedCall(recordPath, {
  label: 'lookup', entrypoint: 'NativeCaller.lookup', source: 'tests/NativeCaller.lean',
  circuit: nativeIrPath, plan: nativePlanPath,
});

console.log(JSON.stringify({
  compactCircuitSha256: sha256(compactIrPath),
  nativeCircuitSha256: sha256(nativeIrPath),
  manifestSha256: call.manifestSha256,
  callTransactionId: call.transactionId,
}));
