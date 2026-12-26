import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/event-assertion-rollback.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'))).version, '0.23.0');
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
const projectRoot = fileURLToPath(new URL('../..', import.meta.url));
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1925-event-assertion-'));
try {
  const source = fileURLToPath(new URL('./EventAssertionRollback.compact', import.meta.url));
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const contextFor = () => runtime.createCircuitContext({
    circuitId: 'pauseThenAssert', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });
  assert.equal(ledger(currentContractState.data).count, 0n);
  const failed = contextFor();
  await assert.rejects(() => contract.circuits.pauseThenAssert(failed, false), /stopped after pause/);
  assert.equal(ledger(failed.callContext.currentQueryContext.state).count, 0n);
  assert.deepEqual(failed.events, []);

  const accepted = await contract.circuits.pauseThenAssert(contextFor(), true);
  assert.equal(ledger(accepted.context.callContext.currentQueryContext.state).count, 1n);
  assert.deepEqual(accepted.context.events.map(event => event.eventType), ['paused', 'unpaused']);
  assert.deepEqual(accepted.context.events.map(event => event.version), [1, 1]);
  assert.equal(ledger(currentContractState.data).count, 0n);

  const retried = await contract.circuits.pauseThenAssert(contextFor(), true);
  assert.equal(ledger(retried.context.callContext.currentQueryContext.state).count, 1n);
  assert.deepEqual(retried.context.events.map(event => event.eventType), ['paused', 'unpaused']);
  console.log('Compact assertion failure preserved count 0 and no events; accepted retry wrote 1 and Paused/Unpaused');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
