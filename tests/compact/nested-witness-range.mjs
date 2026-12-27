import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-witness-range.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-witness-range-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtures, 'NestedWitnessRange.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const expected = [[0n, 0n], [0n, 2n], [1n, 1n]];
  const calls = [];
  const contract = new Contract({ visit: ({ privateState }, row, column) => {
    calls.push([row, column]);
    return [privateState, row * 10n + column + 1n];
  }});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext({ total: 0n }, wallet));
  const contextFor = (circuitId) => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });

  const selected = await contract.circuits.selected(contextFor('selected'));
  assert.deepEqual(calls, expected, 'selected pair callbacks must run once in row-major order');
  assert.equal(selected.result, 16n);
  assert.equal(ledger(selected.context.callContext.currentQueryContext.state).total, 16n);

  calls.length = 0;
  const empty = await contract.circuits.emptyInner(contextFor('emptyInner'));
  assert.deepEqual(calls, [], 'empty inner range must make no callback');
  assert.equal(empty.result, 0n);
  assert.equal(ledger(empty.context.callContext.currentQueryContext.state).total, 0n);

  const badCalls = [];
  const badContract = new Contract({ visit: ({ privateState }, row, column) => {
    badCalls.push([row, column]);
    return [privateState, 99n];
  }});
  await assert.rejects(() => badContract.circuits.selected(contextFor('selected')),
    /wrong nested witness result/);
  assert.deepEqual(badCalls, [[0n, 0n]], 'first active bad result must stop the loop');
  console.log('nested witness range: ordered pairs, final total, empty inner range, first bad result');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
