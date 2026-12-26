import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compiler, runtimeArgument] = process.argv.slice(2);
assert.ok(compiler && runtimeArgument,
  'usage: node tests/compact/unshielded-send-zero.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = JSON.parse(readFileSync(join(root, 'tests/unshielded-send-zero-compact.json'), 'utf8'));
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
const version = execFileSync(compiler, ['--version'], { encoding: 'utf8' }).trim();
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
assert.match(version, /^0\.38\.0 \(d542da7d7/);
assert.equal(runtimePackage.version, fixture.compact.runtimeVersion);
assert.equal(sha256(readFileSync(join(root, fixture.compact.source))), fixture.compact.sourceSha256);

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unshielded-send-zero-'));
try {
  const compiled = join(scratch, 'compiled');
  execFileSync(compiler, ['--feature-ledger-10', '--skip-zk', join(root, fixture.compact.source), compiled]);
  const runtimeLink = join(compiled, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(compiled, 'contract/index.js')).href);
  const contract = new Contract({});
  const { context: details } = fixture;
  const color = Buffer.from(details.color, 'hex');
  const recipient = Buffer.from(details.recipient, 'hex');
  const initial = await contract.initialState(runtime.createConstructorContext(null, details.wallet));
  const initialState = initial.currentContractState.data.state.encode();
  assert.deepEqual(initialState, fixture.initialState);

  const invoke = (active, amount, destination = recipient) => contract.circuits.transfer(
    runtime.createCircuitContext({
      circuitId: 'transfer',
      contractAddress: details.contractAddress,
      coinPublicKeyOrZswapState: details.wallet,
      contractState: initial.currentContractState.data,
      privateState: null,
    }),
    active, color, amount, destination,
  );
  for (const testCase of fixture.cases) {
    const call = await invoke(testCase.active, BigInt(testCase.amount));
    const effects = call.context.callContext.currentQueryContext.effects;
    const observed = {
      unshieldedInputs: [...effects.unshieldedInputs].map(([key, amount]) => [key, String(amount)]),
      unshieldedOutputs: [...effects.unshieldedOutputs].map(([key, amount]) => [key, String(amount)]),
      claimedUnshieldedSpends: [...effects.claimedUnshieldedSpends]
        .map(([key, amount]) => [key, String(amount)]),
    };
    assert.deepEqual(observed, testCase.effects, `${testCase.name} tagged effect entries differ`);
    assert.deepEqual(call.context.callContext.currentQueryContext.state.state.encode(), initialState,
      `${testCase.name} changed contract state`);
    assert.deepEqual(call.result, []);
  }
  await assert.rejects(() => invoke(true, 0n, recipient.subarray(0, 31)), /Bytes<32>/);
  console.log(`Compact ${version} matched active-zero, inactive-zero and active-seven tagged sends; state unchanged; wrong-width recipient rejected`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
