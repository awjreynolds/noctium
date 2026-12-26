import assert from 'node:assert/strict';
import {
  ContractState, createCircuitContext, createConstructorContext, dummyContractAddress,
} from '@midnightntwrk/compact-runtime-v2';
import { Contract, ledger } from './compact/contract/index.js';

const contract = new Contract({});
const wallet = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
let state = currentContractState.data;

const contextFor = (circuitId, predecessor) => createCircuitContext({
  circuitId, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
  contractState: predecessor, privateState: null,
});
const stateBytes = data => {
  const snapshot = new ContractState();
  snapshot.data = data;
  return Buffer.from(snapshot.serialize());
};

async function check(circuitId, value, shared, distinct) {
  const { context } = await contract.circuits[circuitId](contextFor(circuitId, state), value);
  state = context.callContext.currentQueryContext.state;
  const cells = ledger(state);
  assert.deepEqual([cells.first_balance, cells.again_balance, cells.different_balance],
    [shared, shared, distinct]);
}

await check('first_update', 11n, 11n, 0n);
await check('againRead', 11n, 11n, 0n);
const beforeAliasUpdate = stateBytes(state);
await check('again_update', 23n, 23n, 0n);
assert.notDeepEqual(stateBytes(state), beforeAliasUpdate, 'the accepted alias update must change the ledger');
await check('different_update', 7n, 23n, 7n);

const predecessor = state;
const beforeRejected = stateBytes(predecessor);
const submitted = contextFor('againRead', predecessor);
await assert.rejects(async () => contract.circuits.againRead(submitted, 22n), /wrong shared balance/);
assert.deepEqual(stateBytes(predecessor), beforeRejected, 'the rejected read changed the predecessor ledger');
assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected,
  'the rejected read changed the submitted ledger');
console.log('Compact module oracle passed: shared 23, distinct 7');
