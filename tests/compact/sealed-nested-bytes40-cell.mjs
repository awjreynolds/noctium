import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/sealed-nested-bytes40-cell.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'sealed-nested-bytes40-cell-'));
try {
  const source = join(fixtures, 'SealedNestedBytes40Cell.compact');
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const payload = Uint8Array.from([
    ...Array.from({ length: 35 }, (_, index) => index + 1),
    0, 0, 0, 0, 0,
  ]);
  const marker = 0x123456789abcdefn;
  const count = 18_446_744_073_709_551_615n;
  const expected = { nested: { payload, marker }, count };
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet), payload, marker, count);
  const initial = currentContractState.data;
  const invoke = (circuitId, state) => contract.circuits[circuitId](runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  }));
  assert.deepEqual(ledger(initial).record, expected);
  assert.equal(ledger(initial).neighbor, 0n);
  assert.deepEqual((await invoke('inspect', initial)).result, [payload, marker, count]);

  const touched = await invoke('touch', initial);
  const after = touched.context.callContext.currentQueryContext.state;
  assert.deepEqual(ledger(after).record, expected);
  assert.equal(ledger(after).neighbor, 37n);
  assert.deepEqual((await invoke('inspect', after)).result, [payload, marker, count]);

  const invalid = join(scratch, 'mutated.compact');
  writeFileSync(invalid, readFileSync(source, 'utf8') + `
export circuit overwrite(): [] {
  record = record;
}
`);
  const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalid, join(scratch, 'rejected')],
    { encoding: 'utf8' });
  assert.ok(rejected.status !== null && rejected.status !== 0,
    'sealed record mutation should reject');
  assert.match(`${rejected.stderr}\n${rejected.stdout}`,
    /\bsealed\b.*\b(record|ledger|field)\b|\brecord\b.*\bsealed\b/i);
  console.log('Compact sealed nested Bytes40 state, trailing zeros and neighbor write match; direct write rejected.');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
