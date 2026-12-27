import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/narrow-byte-packing.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/NarrowBytePacking.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1874-narrow-byte-packing-'));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const infoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  assert.equal(info['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  const narrowTuple = {
    'type-name': 'Tuple', types: [
      { 'type-name': 'Uint', maxval: 7 },
      { 'type-name': 'Uint', maxval: 15 },
      { 'type-name': 'Uint', maxval: 1 },
    ],
  };
  const inspect = info.circuits.find(circuit => circuit.name === 'inspect');
  assert.deepEqual(inspect.arguments, [{ name: 'values', type: narrowTuple }]);
  assert.deepEqual(inspect['result-type'], { 'type-name': 'Bytes', length: 3 });
  const declarationBytes = readFileSync(join(generated, 'contract/index.d.ts'));
  assert.match(declarationBytes.toString(), /inspect\(values_0: \[bigint, bigint, bigint\]\): Uint8Array/);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'inspect', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data, privateState: null,
  });
  const result = (await contract.circuits.inspect(context(), [7n, 15n, 1n])).result;
  assert.deepEqual(result, Uint8Array.of(7, 15, 1));
  await assert.rejects(() => contract.circuits.inspect(context(), [7n, 16n, 1n]));

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sourceSha256: sha(readFileSync(source)),
    compactContractInfoSha256: sha(infoBytes),
    compactDeclarationSha256: sha(declarationBytes),
    inputTypes: ['Uint<3>', 'Uint<4>', 'Uint<1>'],
    input: ['7', '15', '1'],
    output: Array.from(result),
    middle16RejectedBeforeOutput: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
