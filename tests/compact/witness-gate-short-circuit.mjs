import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'pass Compact 0.38.0 compiler and Runtime 0.23.0 directory');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/WitnessGateShortCircuit.compact');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/2146-witness-gate-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const abi = readFileSync(join(generated, 'contract/index.d.ts'), 'utf8');
  assert.match(abi, /chooseGate\(context:[\s\S]*seed_0: bigint\): \[PS, boolean\]/);
  assert.match(abi, /readGate\(context:[^\n]*seed_0: bigint\): \[PS, boolean\]/);
  assert.match(abi, /evaluate\(context:[^\n]*seed_0: bigint\): Promise<[^\n]*boolean>>/);

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  async function invoke(gateReply, rightReply, calls) {
    const contract = new Contract({
      chooseGate: ({ privateState }, seed) => {
        calls.push({ provider: 'chooseGate', seed: seed.toString() });
        return [privateState, gateReply];
      },
      readGate: ({ privateState }, seed) => {
        calls.push({ provider: 'readGate', seed: seed.toString() });
        return [privateState, rightReply];
      },
    });
    const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
    const context = runtime.createCircuitContext({
      circuitId: 'evaluate', contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: initial.currentContractState.data,
      privateState: null,
    });
    return contract.circuits.evaluate(context, 7n);
  }
  const names = (calls) => calls.map(({ provider }) => provider);
  const seeds = (calls) => calls.map(({ seed }) => seed);

  const falseCalls = [];
  const falseGate = await invoke(false, 7n, falseCalls);
  assert.equal(falseGate.result, false);
  assert.deepEqual(names(falseCalls), ['chooseGate']);
  assert.deepEqual(seeds(falseCalls), ['7']);
  const falseTrace = falseGate.context.callProofDataTrace.at(-1);
  assert.equal(falseTrace.publicTranscript.length, 0);
  assert.equal(falseTrace.privateTranscriptOutputs.length, 1);

  const falseRightCalls = [];
  const falseRight = await invoke(true, false, falseRightCalls);
  assert.equal(falseRight.result, false);
  assert.deepEqual(names(falseRightCalls), ['chooseGate', 'readGate']);
  assert.deepEqual(seeds(falseRightCalls), ['7', '7']);

  const trueCalls = [];
  const trueRight = await invoke(true, true, trueCalls);
  assert.equal(trueRight.result, true);
  assert.deepEqual(names(trueCalls), ['chooseGate', 'readGate']);
  assert.deepEqual(seeds(trueCalls), ['7', '7']);
  const trueTrace = trueRight.context.callProofDataTrace.at(-1);
  assert.equal(trueTrace.publicTranscript.length, 0);
  assert.equal(trueTrace.privateTranscriptOutputs.length, 2);
  assert.equal(trueTrace.output.value.length, 1);

  const invalidCalls = [];
  await assert.rejects(() => invoke(7n, true, invalidCalls), /chooseGate.*return value/s);
  assert.deepEqual(names(invalidCalls), ['chooseGate']);

  console.log(JSON.stringify({
    compact: version, runtime: runtimePackage.version, seed: '7',
    falseGate: { result: falseGate.result, providers: names(falseCalls) },
    falseRight: { result: falseRight.result, providers: names(falseRightCalls) },
    trueRight: { result: trueRight.result, providers: names(trueCalls) },
    nonBoolFirst: { rejected: true, providers: names(invalidCalls) },
    publicTranscriptLength: trueTrace.publicTranscript.length,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
