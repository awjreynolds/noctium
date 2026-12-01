import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory, 'pass compiled Compact output and runtime 0.21.0');
const runtimePackage = JSON.parse(readFileSync(resolve(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.21.0');
const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
  pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href,
);
const { Contract, ledger } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);

const contract = new Contract({});
const key = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, key));
const context = (time) => createCircuitContext({
  circuitId: 'apply', contractAddress: dummyContractAddress(),
  coinPublicKeyOrZswapState: key, contractState: currentContractState.data,
  privateState: null, time,
});

const { result, context: after } = await contract.circuits.apply(context(9), 10n);
assert.equal(result, 128n);
const completed = ledger(after.callContext.currentQueryContext.state);
assert.equal(completed.firstMark, 1n);
assert.equal(completed.secondMark, 128n);
const transcript = after.callProofDataTrace.at(-1).publicTranscript;
assert.equal(transcript.filter((value) => value === 'ckpt').length, 1);

await assert.rejects(contract.circuits.apply(context(11), 10n), /checkpoint cutoff expired/);
console.log(JSON.stringify({
  compiler: 'Compact 0.36.1', runtime: runtimePackage.version,
  beforeCutoff: { firstMark: '1', secondMark: '128', checkpointCount: 1 },
  afterCutoff: 'source execution rejected before returning a context',
}));
