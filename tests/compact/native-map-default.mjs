import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory, 'pass compiler output and set NOCTIUM_COMPACT_RUNTIME_DIR');
const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
  pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href,
);
const { Contract, ledger } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);

const contract = new Contract({});
const walletKey = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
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

let [result, state] = await invoke('insertDefault', currentContractState.data, 1n);
assert.deepEqual(result, [true, 1n, 0n]);
[result, state] = await invoke('seed', state, 2n, 19n);
assert.deepEqual(result, [true, 2n, 19n]);
[result, state] = await invoke('insertDefault', state, 2n);
assert.deepEqual(result, [true, 2n, 0n]);
const [afterClear, clearedState] = await invoke('clear', state, 1n);
assert.deepEqual(afterClear, [false, 0n]);
const clearedValues = ledger(clearedState).values;
assert.equal(clearedValues.size(), 0n);
assert.equal(clearedValues.member(1n), false);
assert.equal(clearedValues.member(2n), false);
console.log('Compact 0.36.1 matched populated Map reset, default insertion, membership and size');

const modulus = 52435875175126190479447740508185965837690552500527637822603658699938581184513n;
const largest = modulus - 1n;
const serialized = (data) => {
  const snapshot = new ContractState();
  snapshot.data = data;
  return Buffer.from(snapshot.serialize());
};
let [zeroSeed, boundaryState] = await invoke('seed', currentContractState.data, 0n, 29n);
assert.deepEqual(zeroSeed, [true, 1n, 29n]);
let [largestSeed, priorSnapshot] = await invoke('seed', boundaryState, largest, 19n);
assert.deepEqual(largestSeed, [true, 2n, 19n]);
const priorValues = ledger(priorSnapshot).values;
assert.equal(priorValues.size(), 2n);
assert.equal(priorValues.lookup(0n), 29n);
assert.equal(priorValues.lookup(largest), 19n);
const priorBytes = serialized(priorSnapshot);

const [largestDefault, afterDefault] = await invoke('insertDefault', priorSnapshot, largest);
assert.deepEqual(largestDefault, [true, 2n, 0n]);
const afterValues = ledger(afterDefault).values;
assert.equal(afterValues.size(), 2n);
assert.equal(afterValues.lookup(0n), 29n);
assert.equal(afterValues.lookup(largest), 0n);
assert.equal(priorValues.lookup(largest), 19n);
assert.deepEqual(serialized(priorSnapshot), priorBytes);

let modulusDiagnostic;
try {
  await invoke('insertDefault', priorSnapshot, modulus);
  assert.fail('noncanonical Field modulus must reject at typed argument 1');
} catch (error) {
  assert.match(String(error), /insertDefault argument 1.*expected value of type Field/s);
  modulusDiagnostic = String(error).split(' but received ')[0];
}
assert.deepEqual(serialized(priorSnapshot), priorBytes);
assert.equal(priorValues.lookup(0n), 29n);
assert.equal(priorValues.lookup(largest), 19n);
console.log(JSON.stringify({
  modulus: modulus.toString(), largest: largest.toString(),
  seeds: { zero: zeroSeed.map(String), largest: largestSeed.map(String) },
  prior: { size: priorValues.size().toString(), zero: priorValues.lookup(0n).toString(),
    largest: priorValues.lookup(largest).toString() },
  default: { result: largestDefault.map(String), size: afterValues.size().toString(),
    zero: afterValues.lookup(0n).toString(), largest: afterValues.lookup(largest).toString() },
  rejected: { modulusDiagnostic, originalStatePreserved: true },
}));
