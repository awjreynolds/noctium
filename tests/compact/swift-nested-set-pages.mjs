import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory);
const { createCircuitContext, createConstructorContext, dummyContractAddress, versionString } =
  await import(pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href);
assert.equal(versionString, '0.21.0');
const { Contract, ledger } =
  await import(pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href);
const contract = new Contract({});
const walletKey = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
const parent = (suffix) => {
  const bytes = new Uint8Array(32).fill(7);
  bytes[31] = suffix;
  return bytes;
};
const first = parent(1);
const second = parent(2);
const missing = parent(3);
const member = (value) => new Uint8Array(32).fill(value);
const selected = (state, owner) =>
  [...ledger(state).nestedMembers.lookup(owner)].sort((left, right) => Buffer.compare(left, right));
const call = async (state, entrypoint, ...args) => {
  const context = createCircuitContext({
    circuitId: entrypoint,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const result = await contract.circuits[entrypoint](context, ...args);
  return result.context.callContext.currentQueryContext.state;
};

let state = currentContractState.data;
state = await call(state, 'init', first);
state = await call(state, 'init', second);
assert.deepEqual(selected(state, first), []);
assert.deepEqual(selected(state, second), []);
assert.equal(ledger(state).nestedMembers.member(missing), false);

for (const value of [9, 1, 4]) state = await call(state, 'add', first, member(value));
for (const value of [5, 2]) state = await call(state, 'add', second, member(value));
assert.deepEqual(selected(state, first), [1, 4, 9].map(member));
assert.deepEqual(selected(state, second), [2, 5].map(member));

state = await call(state, 'remove', first, member(4));
assert.deepEqual(selected(state, first), [1, 9].map(member));
assert.deepEqual(selected(state, second), [2, 5].map(member));
console.log('Compact 0.36.1 / Runtime 0.21.0 matched nested Set empty, insert and remove contents');
