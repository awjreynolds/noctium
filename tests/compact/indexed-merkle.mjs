import assert from 'node:assert/strict';
import {
  ContractState, createCircuitContext, createConstructorContext, dummyContractAddress,
} from '@midnightntwrk/compact-runtime-v2';
import { Contract, ledger } from './compact/contract/index.js';

const contract = new Contract({});
const wallet = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
let state = currentContractState.data;
const contextFor = (entry, predecessor) => createCircuitContext({
  circuitId: entry, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
  contractState: predecessor, privateState: null,
});
const stateBytes = data => {
  const snapshot = new ContractState();
  snapshot.data = data;
  return Buffer.from(snapshot.serialize());
};
const digest = byte => new Uint8Array(32).fill(byte);
const rows = [];
for (const [entry, index, value, cursor] of [
  ['writeHashIndex', 2n, digest(1), 3n],
  ['writeFieldIndex', 0n, 256n, 3n],
  ['writeHashIndex', 3n, digest(2), 4n],
  ['writeFieldIndex', 2n, 52435875175126190479447740508185965837690552500527637822603658699938581184512n, 4n],
  ['writeFieldIndex', 0n, 0n, 4n],
]) {
  const beforeWrite = stateBytes(state);
  const updated = await contract.circuits[entry](contextFor(entry, state), index, value);
  state = updated.context.callContext.currentQueryContext.state;
  if (entry === 'writeHashIndex' && index === 3n) {
    assert.notDeepEqual(stateBytes(state), beforeWrite, 'the accepted index-3 write must change the ledger');
  }
  const tree = ledger(state).claims;
  assert.equal(tree.firstFree(), cursor);
  assert.equal(updated.result, cursor === 4n);
  rows.push({ cursor: Number(cursor), root: tree.root().field.toString() });
}
for (const index of [4n, (1n << 64n) - 1n]) {
  const predecessor = state;
  const beforeWrite = stateBytes(predecessor);
  const submitted = contextFor('writeHashIndex', predecessor);
  await assert.rejects(async () => contract.circuits.writeHashIndex(submitted, index, digest(3)),
    /exceeded structure bounds/);
  assert.deepEqual(stateBytes(predecessor), beforeWrite, `index ${index} changed the predecessor ledger`);
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeWrite,
    `index ${index} changed the submitted ledger`);
}
console.log(JSON.stringify(rows));
