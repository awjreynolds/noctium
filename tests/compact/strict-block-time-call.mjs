import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory);
const runtimePackage = JSON.parse(readFileSync(resolve(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.21.0');
const runtime = await import(pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href);
const { Contract } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);
const contract = new Contract({});
const wallet = '00'.repeat(32);
const { currentContractState } = await contract.initialState(
  runtime.createConstructorContext(null, wallet),
);
const cases = [];
for (const [label, time, enabled, expected] of [
  ['below', 9, true, [true, false]],
  ['at', 10, true, [false, false]],
  ['above', 11, true, [false, true]],
  ['inactive', 11, false, [false, false]],
]) {
  const context = runtime.createCircuitContext({
    circuitId: 'observe', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null, time,
  });
  const { result } = await contract.circuits.observe(context, 10n, enabled);
  assert.deepEqual(result, expected, label);
  cases.push({ label, time, cutoff: '10', enabled, result });
}
console.log(JSON.stringify({ compiler: 'Compact 0.36.1', runtime: runtimePackage.version,
  circuit: 'observe', cases }, null, 2));
