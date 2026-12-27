import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath, 'pass Compact 0.38.0 compiler and Runtime 0.23.0 directory');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/WitnessVisibility.compact');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1606-witness-visibility-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const abi = readFileSync(join(generated, 'contract/index.d.ts'), 'utf8');
  assert.match(abi, /selectBytes\(context:[\s\S]*amount_0: bigint,[\s\S]*secret_0: Uint8Array\): \[PS, Uint8Array\]/);
  assert.match(abi, /selectedByte\(context:[\s\S]*amount_0: bigint,[\s\S]*secret_0: Uint8Array\): Promise<[^\n]*bigint>>/);

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const calls = [];
  const secret = Uint8Array.from([11, 22, 33, 44]);
  const returned = Uint8Array.from([55, 66, 77, 88]);
  const contract = new Contract({
    selectBytes: ({ privateState }, amount, provided) => {
      calls.push({ amount, secret: [...provided] });
      return [privateState, returned];
    },
  });
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'selectedByte',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: initial.currentContractState.data,
    privateState: null,
  });
  const outcome = await contract.circuits.selectedByte(context(), 9n, secret);
  assert.equal(outcome.result, 77n);
  assert.deepEqual(calls, [{ amount: 9n, secret: [11, 22, 33, 44] }]);
  const trace = outcome.context.callProofDataTrace.at(-1);
  assert.equal(trace.publicTranscript.length, 0);
  assert.equal(trace.privateTranscriptOutputs.length, 1);
  assert.deepEqual([...trace.privateTranscriptOutputs[0].value[0]], [...returned]);
  assert.equal(trace.output.value.length, 1);
  assert.deepEqual([...trace.output.value[0]], [77]);

  await assert.rejects(() => new Contract({
    selectBytes: ({ privateState }) => [privateState, Uint8Array.from([1, 2, 3])],
  }).circuits.selectedByte(context(), 9n, secret), /selectBytes.*return value/s);

  const implicitSource = join(scratch, 'ImplicitRelease.compact');
  writeFileSync(implicitSource, readFileSync(source, 'utf8').replace(
    'return disclose(returned[2]);', 'return returned[2];'));
  const implicit = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', implicitSource, join(scratch, 'implicit')],
    { encoding: 'utf8' });
  assert.notEqual(implicit.status, 0);
  assert.match(implicit.stderr, /potential witness-value disclosure must be declared/);

  console.log(JSON.stringify({ compact: version, runtime: runtimePackage.version,
    amount: '9', secret: [...secret], providerResult: [...returned], released: '77',
    publicTranscriptLength: trace.publicTranscript.length,
    implicitRelease: 'rejected' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
