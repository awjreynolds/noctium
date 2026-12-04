import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory, runtimeDirectory] = process.argv.slice(2);
assert.ok(generatedDirectory && runtimeDirectory, 'pass pinned Compact output and runtime package paths');
const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } =
  await import(pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href);
const { Contract, ledger } = await import(pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href);

const wallet = '00'.repeat(32);
const initial = { total: 0n };
for (const invalid of [false, true]) {
  const trace = [];
  const contract = new Contract({
    containerBytes: ({ privateState }) => {
      trace.push('bytes');
      return [privateState, Uint8Array.from([4, 5])];
    },
    emptyContainer: ({ privateState }) => {
      trace.push('empty');
      return [privateState, new Uint8Array(0)];
    },
    previous: ({ privateState }) => {
      trace.push(`read:${privateState.total}`);
      return [privateState, privateState.total];
    },
    containerStep: ({ privateState }, item, before) => {
      trace.push(`step:${item}:${before}`);
      const next = item + before - (invalid && item === 5n ? 1n : 0n);
      return [{ ...privateState, total: next }, next];
    },
  });
  const { currentContractState } = await contract.initialState(createConstructorContext(initial, wallet));
  const context = createCircuitContext({
    circuitId: 'update', contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: initial,
  });
  const run = () => contract.circuits.update(context, 9n);
  const beforeEmpty = ['bytes', 'read:0', 'step:4:0', 'read:4', 'step:5:4'];
  if (invalid) {
    await assert.rejects(async () => run(), /invalid step/);
    assert.deepEqual(trace, beforeEmpty);
    continue;
  }
  const { result, context: next } = await run();
  const total = ledger(next.callContext.currentQueryContext.state).total;
  assert.equal(result, 9n);
  assert.equal(total, 9n);
  assert.equal(next.callContext.currentPrivateState.total, 9n);
  assert.deepEqual(trace, [...beforeEmpty, 'empty', 'read:9']);
  console.log(JSON.stringify({ result: String(result), total: String(total), trace }));
}

const trace = [];
const contract = new Contract({
  containerBytes: ({ privateState }) => {
    trace.push('bytes');
    return [privateState, Uint8Array.from([4, 5])];
  },
  emptyContainer: ({ privateState }) => {
    trace.push('empty');
    return [privateState, new Uint8Array(0)];
  },
  previous: ({ privateState }) => {
    trace.push(`read:${privateState.total}`);
    return [privateState, privateState.total];
  },
  containerStep: ({ privateState }, item, before) => {
    trace.push(`step:${item}:${before}`);
    const total = item + before;
    return [{ ...privateState, total }, total];
  },
});
const { currentContractState } = await contract.initialState(createConstructorContext(initial, wallet));
const originalLedger = currentContractState.data;
const originalLedgerBytes = () => {
  const state = new ContractState();
  state.data = originalLedger;
  return Buffer.from(state.serialize());
};
const beforeBytes = originalLedgerBytes();
const expectedTrace = ['bytes', 'read:0', 'step:4:0', 'read:4', 'step:5:4', 'empty', 'read:9'];
const run = (expected) => contract.circuits.update(createCircuitContext({
  circuitId: 'update', contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
  contractState: originalLedger, privateState: initial,
}), expected);

let failureDiagnostic;
await assert.rejects(() => run(8n), (error) => {
  assert.match(String(error), /failed assert: invalid final private state/);
  failureDiagnostic = String(error).split('\n')[0];
  return true;
});
assert.deepEqual(trace, expectedTrace);
assert.equal(trace.filter((call) => call.startsWith('step:')).length, 2);
assert.equal(ledger(originalLedger).total, 0n);
assert.equal(initial.total, 0n);
assert.deepEqual(originalLedgerBytes(), beforeBytes);
const failedTrace = [...trace];
trace.length = 0;

const { result, context: next } = await run(9n);
assert.deepEqual(trace, expectedTrace);
assert.equal(result, 9n);
assert.equal(ledger(next.callContext.currentQueryContext.state).total, 9n);
assert.equal(next.callContext.currentPrivateState.total, 9n);
assert.equal(ledger(originalLedger).total, 0n);
assert.equal(initial.total, 0n);
assert.deepEqual(originalLedgerBytes(), beforeBytes);
console.log(JSON.stringify({
  failedFinal: { expected: '8', diagnostic: failureDiagnostic, trace: failedTrace,
    originalLedger: '0', originalPrivate: '0',
    originalLedgerBytesPreserved: true },
  retry: { expected: '9', trace, result: '9', ledger: '9', private: '9' },
  emptyBodyCallbacks: 0,
}));
