import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/tagged-accumulation.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'tagged-accumulation-'));
try {
  const generated = join(scratch, 'compact');
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(root, 'tests/compact/TaggedAccumulation.compact'), generated], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr || result.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const color = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const raw = Buffer.from(color).toString('hex');
  const max64 = (1n << 64n) - 1n;
  const max128 = (1n << 128n) - 1n;
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const token = tag => ({ tag, raw });
  function call(name, amount, second, other, isUnshielded, addSecond, addOther) {
    const context = runtime.createCircuitContext({
      circuitId: name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: null,
    });
    return contract.circuits[name](context, color, amount, second, other,
      isUnshielded, addSecond, addOther);
  }
  const effects = async (...args) => (await call(...args)).context.callContext.currentQueryContext.effects;

  const inputs = await effects('inputsOnly', 17n, 5n, 3n, true, true, true);
  assert.deepEqual([...inputs.unshieldedInputs], [
    [token('shielded'), 3n], [token('unshielded'), 22n],
  ]);
  assert.deepEqual([...inputs.unshieldedOutputs], []);

  const outputs = await effects('outputsOnly', 17n, 5n, 3n, false, true, true);
  assert.deepEqual([...outputs.unshieldedOutputs], [
    [token('shielded'), 22n], [token('unshielded'), 3n],
  ]);
  assert.deepEqual([...outputs.unshieldedInputs], []);

  const inactive = await effects('inputsOnly', 17n, max128, 0n, true, false, false);
  assert.deepEqual([...inactive.unshieldedInputs], [[token('unshielded'), 17n]]);
  assert.deepEqual([...inactive.unshieldedOutputs], []);
  const single = await effects('outputsOnly', max128, 0n, 0n, true, false, false);
  assert.deepEqual([...single.unshieldedOutputs], [[token('unshielded'), max128]]);
  assert.deepEqual([...single.unshieldedInputs], []);
  const zero = await effects('outputsOnly', 0n, 0n, 0n, true, false, false);
  assert.deepEqual([...zero.unshieldedInputs], []);
  assert.deepEqual([...zero.unshieldedOutputs], [[token('unshielded'), 0n]]);
  await assert.rejects(() => call('inputsOnly', max64, 1n, 0n, true, true, false));
  await assert.rejects(() => call('outputsOnly', max64, 1n, 0n, true, true, false));
  console.log('Compact 0.38.0 matched independent tagged input/output accumulation, opposite keys, zero, inactive second addition, UInt128 single amount and active UInt64-sum overflow');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
