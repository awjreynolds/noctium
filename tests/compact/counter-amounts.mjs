import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory, 'pass compiler output and set NOCTIUM_COMPACT_RUNTIME_DIR');
const runtime = await import(
  pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href,
);
const { createCircuitContext, createConstructorContext, dummyContractAddress } = runtime;
const { Contract, ledger } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);

const contract = new Contract({});
const walletKey = '00'.repeat(32);
const owner = new Uint8Array(32).fill(4);
const spender = new Uint8Array(32).fill(7);
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
const initial = currentContractState.data;
const invoke = async (name, state, ...args) => {
  const context = createCircuitContext({
    circuitId: name,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const call = await contract.circuits[name](context, ...args);
  return [call.result, call.context.callContext.currentQueryContext.state];
};

const [, seeded] = await invoke('seed', initial);
const [zero, same] = await invoke('apply', seeded, owner, spender, 0n);
assert.deepEqual(zero, [10n, 0n]);
const [increased, increasedState] = await invoke('apply', same, owner, spender, 3n);
assert.deepEqual(increased, [13n, 3n]);
const [reduced] = await invoke('reduce', increasedState, owner, spender, 2n);
assert.deepEqual(reduced, [11n, 1n]);
const [maximum] = await invoke('apply', initial, owner, spender, 65_535n);
assert.deepEqual(maximum, [65_535n, 65_535n]);
await assert.rejects(invoke('apply', initial, owner, spender, 65_536n));
await assert.rejects(invoke('reduce', initial, owner, spender, 1n));
const [, skipped] = await invoke('guarded', initial, owner, spender, 7n, false);
assert.equal(ledger(skipped).total, 0n);
assert.equal(ledger(skipped).epochs.member(owner), false);
await assert.rejects(invoke('guarded', initial, owner, spender, 7n, true));

const sibling = new Uint8Array(32).fill(9);
const normalize = value => {
  if (typeof value === 'bigint') return value.toString();
  if (value instanceof Uint8Array) return Array.from(value);
  if (Array.isArray(value)) return value.map(normalize);
  if (value instanceof Map) return [...value.entries()].map(([key, entry]) => [normalize(key), normalize(entry)]);
  if (value && typeof value === 'object') {
    return Object.fromEntries(Object.entries(value).map(([key, entry]) => [key, normalize(entry)]));
  }
  return value;
};
const stateFrame = state => JSON.stringify(normalize(state.state.encode()));
const nestedState = async (selectedAmount, siblingAmount) => {
  const [, withSibling] = await invoke('apply', initial, owner, sibling, siblingAmount);
  const [, withSelected] = await invoke('apply', withSibling, owner, spender, selectedAmount);
  assert.equal(ledger(withSelected).total, 10n);
  assert.equal(ledger(withSelected).epochs.lookup(owner).lookup(spender).read(), selectedAmount);
  assert.equal(ledger(withSelected).epochs.lookup(owner).lookup(sibling).read(), siblingAmount);
  return withSelected;
};

const underflowState = await nestedState(0n, 10n);
const beforeUnderflow = stateFrame(underflowState);
let underflowError;
await assert.rejects(invoke('reduce', underflowState, owner, spender, 1n), error => {
  underflowError = error;
  return true;
});
assert.match(underflowError.message, /arithmetic overflow/);
assert.equal(stateFrame(underflowState), beforeUnderflow,
  'selected nested underflow must preserve the entire prior Compact state');
assert.equal(ledger(underflowState).total, 10n);
assert.equal(ledger(underflowState).epochs.lookup(owner).lookup(spender).read(), 0n);
assert.equal(ledger(underflowState).epochs.lookup(owner).lookup(sibling).read(), 10n);

const selectedOne = await nestedState(1n, 9n);
const [toZero, afterToZero] = await invoke('reduce', selectedOne, owner, spender, 1n);
assert.deepEqual(toZero, [9n, 0n]);
assert.equal(ledger(afterToZero).total, 9n);
assert.equal(ledger(afterToZero).epochs.lookup(owner).lookup(spender).read(), 0n);
assert.equal(ledger(afterToZero).epochs.lookup(owner).lookup(sibling).read(), 9n);
const maximumCounter = (1n << 64n) - 1n;
const bytes32 = new runtime.CompactTypeBytes(32);
const uint64 = new runtime.CompactTypeUnsignedInteger(maximumCounter, 8);
const aligned = (descriptor, value) => ({
  value: descriptor.toValue(value), alignment: descriptor.alignment(),
});
const counter = value => runtime.StateValue.newCell(aligned(uint64, value));
const seededLimit = selected => {
  const nested = new runtime.StateMap()
    .insert(aligned(bytes32, spender), counter(selected))
    .insert(aligned(bytes32, sibling), counter(9n));
  const owners = new runtime.StateMap()
    .insert(aligned(bytes32, owner), runtime.StateValue.newMap(nested));
  const state = runtime.StateValue.newArray()
    .arrayPush(counter(10n))
    .arrayPush(runtime.StateValue.newMap(owners));
  return new runtime.ChargedState(state);
};
const nearLimit = seededLimit(maximumCounter - 1n);
const [atLimitResult, atLimit] = await invoke('apply', nearLimit, owner, spender, 1n);
assert.deepEqual(atLimitResult, [11n, maximumCounter]);
assert.equal(ledger(atLimit).total, 11n);
assert.equal(ledger(atLimit).epochs.lookup(owner).lookup(spender).read(), maximumCounter);
assert.equal(ledger(atLimit).epochs.lookup(owner).lookup(sibling).read(), 9n);

const overflowState = seededLimit(maximumCounter);
const beforeOverflow = stateFrame(overflowState);
let overflowError;
await assert.rejects(invoke('apply', overflowState, owner, spender, 1n), error => {
  overflowError = error;
  return true;
});
assert.equal(overflowError.message, 'Error: arithmetic overflow');
assert.equal(stateFrame(overflowState), beforeOverflow,
  'selected nested overflow must preserve the entire prior Compact state');
assert.equal(ledger(overflowState).total, 10n);
assert.equal(ledger(overflowState).epochs.lookup(owner).lookup(spender).read(), maximumCounter);
assert.equal(ledger(overflowState).epochs.lookup(owner).lookup(sibling).read(), 9n);
console.log(JSON.stringify({
  compiler: 'Compact 0.36.1',
  nestedOverflow: { before: { total: '10', selected: maximumCounter.toString(), sibling: '9' },
    accepted: { total: '11', selected: maximumCounter.toString(), sibling: '9' },
    rejected: true, diagnostic: overflowError.message, completeStatePreserved: true },
  nestedUnderflow: { before: { total: '10', selected: '0', sibling: '10' },
    rejected: true, diagnostic: underflowError.message, completeStatePreserved: true },
  nestedToZero: { before: { total: '10', selected: '1', sibling: '9' },
    after: { total: '9', selected: '0', sibling: '9' }, result: ['9', '0'] },
}));
