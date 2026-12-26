import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/partially-positional-record.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/PartiallyPositionalRecord.compact');
const duplicateSource = join(root, 'tests/compact/PartiallyPositionalRecordDuplicate.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1779-positional-record-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const calls = [];
  const contract = new Contract({
    observeA: ({ privateState }, marker) => {
      calls.push(['a', marker]);
      return [privateState, 13n];
    },
    observeB: ({ privateState }, marker) => {
      calls.push(['b', marker]);
      return [privateState, true];
    },
    observeC: ({ privateState }, marker) => {
      calls.push(['c', marker]);
      return [privateState, 17n];
    },
  });
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext([], wallet));
  const context = runtime.createCircuitContext({
    circuitId: 'inspect',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const { result } = await contract.circuits.inspect(context, 7n);
  assert.deepEqual(calls, [['a', 8n], ['c', 10n], ['b', 9n]]);
  assert.deepEqual(result, { a: 13n, b: true, c: 17n });

  const negative = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', duplicateSource, join(scratch, 'duplicate')], { encoding: 'utf8' });
  assert.notEqual(negative.status, 0);
  assert.match(negative.stderr || negative.stdout,
    /Duplicate\.compact line 11 char \d+:[\s\S]*field a is already specified positionally/);

  const sha256 = path => createHash('sha256').update(readFileSync(path)).digest('hex');
  console.log(JSON.stringify({
    compact,
    runtime: runtimePackage.version,
    sourceSha256: sha256(source),
    duplicateSourceSha256: sha256(duplicateSource),
    calls: calls.map(([name, marker]) => [name, marker.toString()]),
    result: { a: result.a.toString(), b: result.b, c: result.c.toString() },
    duplicateDiagnostic: (negative.stderr || negative.stdout).trim(),
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
