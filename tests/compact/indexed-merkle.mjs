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
assert.deepEqual(rows.map(({ root }) => root), [
  '51991420613583242718883085486858320823211002246065564903180331239782599797141',
  '35353483718869055914222302344647120627768057225804816879361904442332651631283',
  '15993209544944421617169220437185678647295688860149730429255710766206171374113',
  '47033499625330606981492581121965573308439173789648377028248552381297333663326',
  '52111365062746240321013939218221021836800885542874228729907370631401335031010',
]);
console.log(JSON.stringify(rows));
