import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generated] = process.argv.slice(2);
const runtime = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generated && runtime, 'pass compiler output and set NOCTIUM_COMPACT_RUNTIME_DIR');
const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
  pathToFileURL(resolve(runtime, 'dist/index.js')).href,
);
const { Contract, ledger } = await import(pathToFileURL(resolve(generated, 'contract/index.js')).href);

const contract = new Contract({});
const key = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, key));
const context = (circuitId, contractState) => createCircuitContext({
  circuitId, contractState, privateState: null,
  contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: key,
});
const stateBytes = (state) => {
  const snapshot = new ContractState();
  snapshot.data = state;
  return Buffer.from(snapshot.serialize());
};
const defaults = { issued: 0n, spent: 0n };
const seed = { issued: 5n, spent: 42n };
assert.deepEqual(ledger(currentContractState.data).counters, defaults);
const seeded = await contract.circuits.seed(context('seed', currentContractState.data));
const state = seeded.context.callContext.currentQueryContext.state;
assert.deepEqual(ledger(state).counters, seed);
for (const enabled of [false, true]) {
  const before = stateBytes(state);
  const call = await contract.circuits.guardedClear(context('guardedClear', state), enabled);
  const returnedState = call.context.callContext.currentQueryContext.state;
  if (enabled) {
    assert.notDeepEqual(stateBytes(returnedState), before, 'enabled reset must change ledger bytes');
  } else {
    assert.deepEqual(stateBytes(state), before, 'skipped reset changed the predecessor state');
    assert.deepEqual(stateBytes(returnedState), before, 'skipped reset returned different ledger bytes');
  }
  const after = ledger(returnedState);
  assert.equal(after.marker, 37n);
  assert.deepEqual(after.counters, enabled ? defaults : seed);
}
console.log('Compact 0.36.1 matched active and inactive flat record Cell reset');
