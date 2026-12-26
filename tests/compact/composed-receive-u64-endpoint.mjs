import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/composed-receive-u64-endpoint.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2136-receive-u64-endpoint-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/ComposedReceiveUnshielded.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const color = Uint8Array.from({ length: 32 }, () => 1);
  const token = { tag: 'unshielded', raw: Buffer.from(color).toString('hex') };
  const max = (1n << 64n) - 1n;
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'pairedReceive',
    contractAddress: '09'.repeat(32),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const effects = call => call.callContext.currentQueryContext.effects;
  const normalized = entries => [...entries].map(([type, amount]) =>
    [type.tag, type.raw, amount.toString()]);
  const expectEndpoint = call => {
    const observed = effects(call);
    assert.deepEqual(normalized(observed.unshieldedInputs), [['unshielded', token.raw, max.toString()]]);
    assert.deepEqual([...observed.unshieldedOutputs], []);
    assert.deepEqual([...observed.claimedUnshieldedSpends], []);
    return normalized(observed.unshieldedInputs);
  };
  const invoke = (call, firstAmount, secondAmount) => contract.circuits.pairedReceive(
    call, color, color, firstAmount, secondAmount, true);

  const accepted = [];
  for (const [name, firstAmount, secondAmount] of [
    ['max-minus-one-plus-one', max - 1n, 1n],
    ['max-plus-zero', max, 0n],
  ]) {
    const { context: after } = await invoke(context(), firstAmount, secondAmount);
    accepted.push({ name, firstAmount: firstAmount.toString(), secondAmount: secondAmount.toString(),
      inputEffects: expectEndpoint(after), outputEffects: [], spendEffects: [] });
  }

  const rejectedContext = context();
  let overflow;
  try {
    await invoke(rejectedContext, max, 1n);
    assert.fail('same-color sum above UInt64.MAX must reject');
  } catch (error) {
    overflow = error;
  }
  assert.match(overflow.message, /arithmetic overflow/);
  const untouched = effects(rejectedContext);
  assert.deepEqual([...untouched.unshieldedInputs], []);
  assert.deepEqual([...untouched.unshieldedOutputs], []);
  assert.deepEqual([...untouched.claimedUnshieldedSpends], []);
  assert.deepEqual(rejectedContext.callProofDataTrace, []);
  const { context: retried } = await invoke(rejectedContext, max, 0n);
  const recoveredInputEffects = expectEndpoint(retried);
  console.log(JSON.stringify({
    compiler, runtime: runtime.versionString, color: token.raw, accepted,
    rejected: { firstAmount: max.toString(), secondAmount: '1', error: overflow.message,
      inputEffectsAfterRejection: [], outputEffectsAfterRejection: [],
      spendEffectsAfterRejection: [], recoveredInputEffects },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
