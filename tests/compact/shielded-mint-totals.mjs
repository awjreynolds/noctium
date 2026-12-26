import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdir, mkdtemp, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/shielded-mint-totals.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')));
assert.equal(runtime.versionString, '0.23.0');

const scratch = await mkdtemp(join(tmpdir(), 'noctium-shielded-mint-totals-'));
try {
  const generated = join(scratch, 'compact');
  const source = fileURLToPath(new URL('./ShieldedMintTotals.compact', import.meta.url));
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  await mkdir(dirname(runtimeLink), { recursive: true });
  await symlink(runtimeDirectory, runtimeLink, 'dir');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')));
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const own = '09'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const domain = new Uint8Array(32).fill(3);
  const otherDomain = new Uint8Array(32).fill(4);
  const hex = (value) => Buffer.from(value).toString('hex');
  const contextFor = () => runtime.createCircuitContext({
    circuitId: 'mintTotals', contractAddress: own, coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data, privateState: null,
  });
  const run = (first, second, other, enableFirst, enableOther) => contract.circuits.mintTotals(
    contextFor(), domain, otherDomain, first, second, other, enableFirst, enableOther,
  );
  for (const [first, second, other, enableFirst, enableOther, expected] of [
    [17n, 2n, 3n, true, true, [[hex(domain), 19n], [hex(otherDomain), 3n]]],
    [17n, 2n, 3n, false, true, [[hex(domain), 2n], [hex(otherDomain), 3n]]],
    [(1n << 64n) - 1n, 0n, 3n, true, true,
      [[hex(domain), (1n << 64n) - 1n], [hex(otherDomain), 3n]]],
    [17n, 2n, 3n, true, false, [[hex(domain), 19n]]],
  ]) {
    const { context } = await run(first, second, other, enableFirst, enableOther);
    const effects = context.callContext.currentQueryContext.effects;
    assert.deepEqual([...effects.shieldedMints].sort(([a], [b]) => a.localeCompare(b)), expected);
    assert.deepEqual([...effects.unshieldedMints], []);
    assert.deepEqual(effects.claimedShieldedSpends, []);
    assert.deepEqual(context.callContext.currentZswapLocalState.outputs, []);
  }
  await assert.rejects(run((1n << 64n) - 1n, 1n, 3n, true, true), /overflow/i);
  console.log(JSON.stringify({ fixture: 'shielded-mint-totals',
    domain: hex(domain), otherDomain: hex(otherDomain), totals: ['19+3', '2+3', 'max64+3', '19'],
    overflow: 'rejected' }));
} finally {
  await rm(scratch, { recursive: true, force: true });
}
