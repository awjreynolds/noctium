import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-record-cell.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-record-cell-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtures, 'NestedRecordCell.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet), 241n, 513n, true);
  let state = currentContractState.data;

  const contextFor = circuitId => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  });
  async function invoke(circuitId, ...args) {
    const call = await contract.circuits[circuitId](contextFor(circuitId), ...args);
    state = call.context.callContext.currentQueryContext.state;
    return call.result;
  }
  const stateBytes = data => {
    const contractState = new runtime.ContractState();
    contractState.data = data;
    return Buffer.from(contractState.serialize());
  };

  assert.deepEqual(await invoke('inspect'), [241n, 513n, true]);
  const beforeReplace = stateBytes(state);
  await invoke('replacePosition', 19n, 97n, false);
  assert.notDeepEqual(stateBytes(state), beforeReplace, 'valid replacement must change ledger bytes');
  assert.deepEqual(await invoke('inspect'), [19n, 97n, false]);
  const beforeRejected = stateBytes(state);
  const submitted = contextFor('replacePosition');
  await assert.rejects(async () => contract.circuits.replacePosition(submitted, 19n, 65536n, false),
    /type error: replacePosition argument 2 .*expected value of type Uint<0\.\.65536> but received 65536n/);
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected);
  assert.deepEqual(stateBytes(state), beforeRejected);
  assert.deepEqual(ledger(state).position, { total: 19n, details: { count: 97n, active: false } });
  console.log('Compact nested record Cell matched both values and rejected UInt16 overflow.');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
