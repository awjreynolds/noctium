import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zero-only-uint-codec.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/ZeroOnlyUintCodec.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1894-zero-only-uint-codec-'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const infoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  const zeroOnly = { 'type-name': 'Uint', maxval: 0 };
  const inspect = info.circuits.find(circuit => circuit.name === 'inspect');
  assert.deepEqual(inspect.arguments, [{ name: 'value', type: zeroOnly }]);
  assert.deepEqual(inspect['result-type'], { 'type-name': 'Tuple', types: [
    { 'type-name': 'Bytes', length: 0 }, zeroOnly,
    { 'type-name': 'Bytes', length: 2 }, zeroOnly,
  ] });
  const decodePadded = info.circuits.find(circuit => circuit.name === 'decodePadded');
  assert.deepEqual(decodePadded.arguments, [{ name: 'frame', type: { 'type-name': 'Bytes', length: 2 } }]);
  assert.deepEqual(decodePadded['result-type'], zeroOnly);
  const declarationBytes = readFileSync(join(generated, 'contract/index.d.ts'));
  assert.match(declarationBytes.toString(), /inspect\(value_0: bigint\): \[Uint8Array, bigint, Uint8Array, bigint\]/);

  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = circuitId => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  });
  const result = (await contract.circuits.inspect(context('inspect'), 0n)).result;
  assert.deepEqual(result, [Uint8Array.of(), 0n, Uint8Array.of(0, 0), 0n]);
  const dirtyPadding = (await contract.circuits.decodePadded(
    context('decodePadded'), Uint8Array.of(9, 7))).result;
  assert.equal(dirtyPadding, 0n);
  await assert.rejects(() => contract.circuits.inspect(context('inspect'), 1n));
  await assert.rejects(() => contract.circuits.inspect(context('inspect'), true));

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: sha(readFileSync(source)),
    compactContractInfoSha256: sha(infoBytes),
    compactDeclarationSha256: sha(declarationBytes),
    inputType: 'Uint<0..1>', exclusiveBound: '1', input: '0',
    outputTypes: ['Bytes<0>', 'Uint<0..1>', 'Bytes<2>', 'Uint<0..1>'],
    exact: [], exactDecoded: '0', padded: [0, 0], paddedDecoded: '0',
    nonzeroTrailingBytes: [9, 7], nonzeroTrailingDecoded: String(dirtyPadding),
    value1Rejected: true, boolRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
