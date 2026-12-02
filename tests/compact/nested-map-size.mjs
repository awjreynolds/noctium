import assert from 'node:assert/strict';
import {
  createCircuitContext, createConstructorContext, dummyContractAddress, versionString,
} from '@midnight-ntwrk/compact-runtime';
import { Contract, ledger } from './compact/contract/index.js';

const compactVersion = process.argv[2];
assert.match(compactVersion, /^0\.36\.1 \(7fa3a117c/);
assert.equal(versionString, '0.21.0');
const selected = new Uint8Array(32).fill(1);
const sibling = new Uint8Array(32).fill(2);
const missing = new Uint8Array(32).fill(3);
const walletKey = '00'.repeat(32);
const contract = new Contract({});
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
let state = currentContractState.data;
const invoke = (name, ...args) => contract.circuits[name](createCircuitContext({
  circuitId: name, contractAddress: dummyContractAddress(),
  coinPublicKeyOrZswapState: walletKey, contractState: state, privateState: null,
}), ...args);
const update = async (name, ...args) => {
  const { context } = await invoke(name, ...args);
  state = context.callContext.currentQueryContext.state;
};
const count = async (owner, active) => String((await invoke('count', owner, active)).result);
const contents = (owner) => [...ledger(state).flags.lookup(owner)]
  .map(([key, value]) => [String(key), value]).sort();

await update('initializeOwner', selected);
await update('initializeOwner', sibling);
await update('put', sibling, 2n, false);
const observations = [];
const observe = async (stage, size, entries) => {
  const observation = {
    stage, size: await count(selected, true),
    isEmpty: ledger(state).flags.lookup(selected).isEmpty(),
    entries: contents(selected),
    siblingSize: await count(sibling, true),
    siblingEmpty: ledger(state).flags.lookup(sibling).isEmpty(),
    siblingEntries: contents(sibling),
  };
  assert.deepEqual(observation, {
    stage, size, isEmpty: size === '0', entries,
    siblingSize: '1', siblingEmpty: false, siblingEntries: [['2', false]],
  });
  observations.push(observation);
};
await observe('initializedEmpty', '0', []);
await update('put', selected, 2n, true);
await update('put', selected, 3n, false);

for (const [stage, size, entries] of [
  ['insert', '2', [['2', true], ['3', false]]],
  ['overwrite', '2', [['2', false], ['3', false]]],
  ['remove', '1', [['2', false]]],
]) {
  await observe(stage, size, entries);
  if (stage === 'insert') await update('put', selected, 2n, false);
  if (stage === 'overwrite') await update('dropKey', selected, 3n);
}
await update('dropKey', selected, 2n);
await observe('emptyAfterRemove', '0', []);
const inactive = await count(missing, false);
assert.equal(inactive, '0');
await assert.rejects(async () => invoke('count', missing, true));
console.log(JSON.stringify({compactVersion, runtime: versionString,
  observations, inactive, missingRejected: true}));
