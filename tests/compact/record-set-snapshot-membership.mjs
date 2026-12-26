import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory,
  'pass generated Compact directory and set NOCTIUM_COMPACT_RUNTIME_DIR');
const runtimePackage = JSON.parse(readFileSync(resolve(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');
const runtime = await import(pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.23.0');
const { Contract, ledger } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);

const contract = new Contract({});
const wallet = '00'.repeat(32);
const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
const empty = initial.currentContractState.data;
async function update(state, active, amount, adding, removing) {
  const context = runtime.createCircuitContext({
    circuitId: 'updateRecordMember',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  });
  const result = await contract.circuits.updateRecordMember(
    context, active, amount, adding, removing,
  );
  return [result.result, result.context.callContext.currentQueryContext.state];
}

const keys = [
  { active: false, amount: 513n },
  { active: true, amount: 513n },
  { active: true, amount: 514n },
  { active: false, amount: 514n },
];
const members = (state) => keys.map((key) => ledger(state).recordMembers.member(key));
const emptyMembers = members(empty);
assert.deepEqual(emptyMembers, [false, false, false, false]);

let populated = empty;
for (const key of keys.slice(0, 3)) {
  const [result, next] = await update(populated, key.active, key.amount, true, false);
  assert.equal(result[0], true);
  populated = next;
}
const populatedMembers = members(populated);
assert.deepEqual(populatedMembers, [true, true, true, false]);

const [removedResult, removed] = await update(populated, false, 513n, false, true);
assert.equal(removedResult[0], false);
const removedMembers = members(removed);
assert.deepEqual(removedMembers, [false, true, true, false]);

await assert.rejects(() => update(populated, true, 65536n, true, false), (error) => {
  assert.match(error.message, /type error: updateRecordMember argument 2 .*argument 3 as invoked from Typescript/);
  assert.match(error.message, /Uint<0\.\.65536>/);
  assert.match(error.message, /received 65536n/);
  return true;
});
assert.deepEqual(members(populated), populatedMembers, 'rejected input changed the state');

console.log(JSON.stringify({
  runtime: runtimePackage.version,
  keys: keys.map(({ active, amount }) => ({ active, amount: amount.toString() })),
  empty: emptyMembers,
  populated: populatedMembers,
  removed: removedMembers,
  invalidAmountRejected: true,
}));
