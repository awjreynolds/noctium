import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { createCircuitContext, createConstructorContext, dummyContractAddress } from '@midnightntwrk/compact-runtime-v2';
import { Contract, ledger } from './compact/contract/index.js';

const contract = new Contract({});
const wallet = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
let state = currentContractState.data;
const invoke = (entry, ...args) => contract.circuits[entry](createCircuitContext({
  circuitId: entry, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
  contractState: state, privateState: null,
}), ...args);
const stateDigest = value => createHash('sha256').update(value.toString()).digest('hex');
const snapshot = () => ({
  root: ledger(state).claims.root().field.toString(),
  cursor: ledger(state).claims.firstFree().toString(),
  stateSha256: stateDigest(state),
});
const initial = snapshot();
assert.equal(initial.cursor, '0');
assert.equal(initial.stateSha256, 'e85e03a9af71af26ba99e1c845eabdb0ccfff3305041219c569f6bf288717443');
assert.equal((await invoke('fullStatus')).result, false);
assert.equal((await invoke('checkCurrent', {field: BigInt(initial.root)})).result, true);

const hash = new Uint8Array(32).fill(7);
const write = await invoke('writeHashIndex', (1n << 32n) - 1n, hash);
assert.equal(write.result, true);
state = write.context.callContext.currentQueryContext.state;
const full = snapshot();
assert.equal(full.cursor, (1n << 32n).toString());
assert.equal(full.root, '19077718745605806572905452015122295515188945295115612528740143227908455995381');
assert.equal(full.stateSha256, '3b6fcef2c1986b50aad5d0103a7516aaafad2536aee9d9f4e9f67c3463a67871');
assert.notEqual(full.root, initial.root);
assert.equal((await invoke('fullStatus')).result, true);
assert.equal((await invoke('checkCurrent', {field: BigInt(full.root)})).result, true);
assert.equal((await invoke('checkCurrent', {field: BigInt(initial.root)})).result, false);
const beforeRejection = stateDigest(state);
await assert.rejects(() => invoke('writeHashIndex', 1n << 32n, hash));
assert.equal(stateDigest(state), beforeRejection);
console.log(JSON.stringify({ initial, full, rejectedIndex: (1n << 32n).toString() }));
