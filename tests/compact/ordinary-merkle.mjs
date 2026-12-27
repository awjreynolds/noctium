import assert from 'node:assert/strict';
import {ContractState, createCircuitContext, createConstructorContext, dummyContractAddress} from '@midnightntwrk/compact-runtime-v2';
import {Contract, ledger} from './compact/contract/index.js';

const contract = new Contract({});
const wallet = '00'.repeat(32);
const {currentContractState} = await contract.initialState(createConstructorContext(null, wallet));
let state = currentContractState.data;
const invoke = (entry, ...args) => contract.circuits[entry](createCircuitContext({
  circuitId: entry, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
  contractState: state, privateState: null,
}), ...args);
const stateBytes = (data) => {
  const contractState = new ContractState();
  contractState.data = data;
  return Buffer.from(contractState.serialize());
};
assert.equal((await invoke('checkCurrent', true, {field: 0n})).result, true);
assert.equal((await invoke('checkCurrent', true, {field: 1n})).result, false);
assert.equal((await invoke('checkCurrent', false, {field: 0n})).result, false);
const roots = [];
for (let index = 0; index <= 4; index++) {
  const tree = ledger(state).claims;
  assert.equal(tree.firstFree(), BigInt(index));
  assert.equal((await invoke('fullStatus')).result, index === 4);
  roots.push(tree.root().field.toString());
  if (index < 4) {
    const beforeAppend = stateBytes(state);
    const append = await invoke('append', new Uint8Array(32).fill(index + 1));
    assert.equal(append.result, index === 3);
    state = append.context.callContext.currentQueryContext.state;
    if (index === 3) {
      assert.notDeepEqual(stateBytes(state), beforeAppend, 'fourth append must change the ledger encoding');
    }
  }
}
const atCapacity = stateBytes(state);
await assert.rejects(async () => invoke('append', new Uint8Array(32).fill(5)));
assert.deepEqual(stateBytes(state), atCapacity, 'rejected fifth append changed the predecessor ledger state');
const reset = await invoke('resetAndCheck');
assert.equal(reset.result, false);
const cleared = ledger(reset.context.callContext.currentQueryContext.state).claims;
assert.equal(cleared.firstFree(), 0n);
assert.equal(cleared.root().field.toString(), roots[0]);
state = currentContractState.data;
const leaf = new Uint8Array(32).fill(1);
const inserted = await invoke('appendAndCheck', leaf, {field: BigInt(roots[1])});
assert.equal(inserted.result, true);
assert.equal((await invoke('appendAndCheck', leaf, {field: 0n})).result, false);
state = inserted.context.callContext.currentQueryContext.state;
assert.equal((await invoke('checkCurrent', true, {field: BigInt(roots[1])})).result, true);
assert.equal((await invoke('checkCurrent', true, {field: 0n})).result, false);
assert.equal((await invoke('checkCurrent', false, {field: BigInt(roots[1])})).result, false);
assert.deepEqual(roots, [
  '0',
  '17029979906787068148615464077443109129720490673751283300379954364685288014954',
  '45137749480565895385758122683212244915529195091359138341472597836969923504049',
  '25117124299835895250907896203532552792670032528542297288772531067357116679580',
  '47912772248769352372635417155431636398353714911972954164866311838310133535619',
]);
console.log(JSON.stringify(roots));
