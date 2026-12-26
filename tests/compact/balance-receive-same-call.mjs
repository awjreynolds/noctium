import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/balance-receive-same-call.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1955-balance-receive-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/BalanceReceiveSameCall.compact'), generated]);
  const compactInfoSha256 = createHash('sha256')
    .update(readFileSync(join(generated, 'compiler/contract-info.json'))).digest('hex');
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const color = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const token = { tag: 'unshielded', raw: Buffer.from(color).toString('hex') };
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const contextFor = starting => {
    const context = runtime.createCircuitContext({
      circuitId: 'inspect', contractAddress: '09'.repeat(32),
      coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
      privateState: null,
    });
    const vm = context.callContext.currentQueryContext;
    vm.block = { ...vm.block, balance: new Map(starting === null ? [] : [[token, starting]]) };
    return context;
  };
  const rows = [];
  for (const [name, starting, enabled, expected] of [
    ['inactive', 17n, false, 17n],
    ['active', 17n, true, 17n],
    ['missing active', null, true, 0n],
  ]) {
    const { result, context } = await contract.circuits.inspect(
      contextFor(starting), color, enabled, expected);
    assert.deepEqual(result, [expected, expected]);
    const effects = context.callContext.currentQueryContext.effects;
    const inputs = [...effects.unshieldedInputs];
    assert.deepEqual(inputs, enabled ? [[token, 7n]] : []);
    assert.deepEqual([...effects.unshieldedOutputs], []);
    assert.deepEqual([...effects.claimedUnshieldedSpends], []);
    rows.push({ name, starting: starting?.toString() ?? null, enabled,
      result: result.map(value => value.toString()),
      inputEffects: inputs.map(([selected, amount]) => [selected.raw, amount.toString()]) });
  }
  const rejected = contextFor(17n);
  await assert.rejects(() => contract.circuits.inspect(rejected, color, true, 24n),
    /unexpected starting balance/);
  assert.deepEqual([...rejected.callContext.currentQueryContext.effects.unshieldedInputs], []);
  assert.deepEqual([...rejected.callContext.currentQueryContext.effects.unshieldedOutputs], []);
  assert.deepEqual([...rejected.callContext.currentQueryContext.effects.claimedUnshieldedSpends], []);
  const retried = await contract.circuits.inspect(rejected, color, true, 17n);
  assert.deepEqual(retried.result, [17n, 17n]);
  assert.deepEqual([...retried.context.callContext.currentQueryContext.effects.unshieldedInputs],
    [[token, 7n]]);
  console.log(JSON.stringify({ compiler, runtime: runtime.versionString, compactInfoSha256, rows,
    rejectedExpectation: '24', originalStateRetry: true }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
