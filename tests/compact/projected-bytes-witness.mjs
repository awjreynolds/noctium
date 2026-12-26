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
const source = join(root, 'tests/compact/ProjectedBytesWitness.compact');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/2147-projected-bytes-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const abi = readFileSync(join(generated, 'contract/index.d.ts'), 'utf8');
  assert.match(abi, /fetchPacket\(context:[\s\S]*amount_0: bigint,[\s\S]*secret_0: Uint8Array\): \[PS, Uint8Array\]/);
  assert.match(abi, /releaseEdges\(context:[\s\S]*amount_0: bigint,[\s\S]*secret_0: Uint8Array\): Promise<[^\n]*Uint8Array>>/);

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const calls = [];
  const secret = Uint8Array.from([11, 22, 33, 44]);
  const returned = Uint8Array.from([55, 66, 77, 88]);
  const contract = new Contract({
    fetchPacket: ({ privateState }, amount, provided) => {
      calls.push({ amount: amount.toString(), secret: [...provided] });
      return [privateState, returned];
    },
  });
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'releaseEdges',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: initial.currentContractState.data,
    privateState: null,
  });
  const outcome = await contract.circuits.releaseEdges(context(), 9n, secret);
  assert.deepEqual([...outcome.result], [55, 88]);
  assert.deepEqual(calls, [{ amount: '9', secret: [11, 22, 33, 44] }]);
  const trace = outcome.context.callProofDataTrace.at(-1);
  assert.equal(trace.publicTranscript.length, 0);
  assert.equal(trace.privateTranscriptOutputs.length, 1);
  assert.deepEqual([...trace.privateTranscriptOutputs[0].value[0]], [...returned]);
  assert.equal(trace.output.value.length, 1);
  assert.deepEqual([...trace.output.value[0]], [55, 88]);

  let invalidCalls = 0;
  await assert.rejects(() => new Contract({
    fetchPacket: ({ privateState }) => {
      invalidCalls += 1;
      return [privateState, Uint8Array.from([55, 66, 77])];
    },
  }).circuits.releaseEdges(context(), 9n, secret), /fetchPacket.*return value/s);
  assert.equal(invalidCalls, 1);

  console.log(JSON.stringify({
    compact: version, runtime: runtimePackage.version,
    publicAmount: '9', privateSecret: [...secret], providerResult: [...returned],
    released: [...outcome.result], providerCalls: calls.length,
    invalidProviderCalls: invalidCalls, publicTranscriptLength: trace.publicTranscript.length,
    privateTranscriptOutputs: trace.privateTranscriptOutputs.length,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
