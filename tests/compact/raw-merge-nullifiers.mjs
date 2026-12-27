import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/raw-merge-nullifiers.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'raw-merge-nullifiers-'));
const digest = (byte) => new Uint8Array(32).fill(byte);
const hex = (byte) => byte.toString(16).padStart(2, '0').repeat(32);

try {
  const generated = join(scratch, 'compact');
  const result = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/RawMergeNullifiers.compact'), generated],
    { encoding: 'utf8' });
  assert.equal(result.status, 0, `Compact compilation failed:\n${result.stderr || result.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const invoke = async (first, second, enabled) => {
    const context = runtime.createCircuitContext({
      circuitId: 'probeRaw', contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
      privateState: null,
    });
    const call = await contract.circuits.probeRaw(context, digest(first), digest(second), enabled);
    const effects = call.context.callContext.currentQueryContext.effects;
    assert.deepEqual([...effects.claimedShieldedSpends], []);
    assert.deepEqual([...effects.claimedShieldedReceives], []);
    return [...effects.claimedNullifiers].sort();
  };
  const distinct = await invoke(0x41, 0x42, true);
  assert.deepEqual(distinct, [hex(0x41), hex(0x42)]);
  await assert.rejects(() => invoke(0x41, 0x41, true),
    error => error?.isCompactError === true, 'one nullifier was claimed twice');
  const inactive = await invoke(0x41, 0x42, false);
  assert.deepEqual(inactive, []);
  const changed = await invoke(0x41, 0x43, true);
  assert.deepEqual(changed, [hex(0x41), hex(0x43)]);
  console.log(JSON.stringify({ fixture: 'raw-merge-nullifiers', compiler,
    runtime: runtime.versionString, distinct, repeatedRejected: true, inactive, changed }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
