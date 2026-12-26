import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/constructor-byte-bundle.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const packageInfo = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(packageInfo.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/ConstructorBytePattern.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1780-constructor-byte-bundle-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const declaration = readFileSync(join(generated, 'contract/index.d.ts'), 'utf8');
  assert.match(declaration,
    /initialState\(context: __compactRuntime\.ConstructorContext<PS>,\s*source_0: Uint8Array\): Promise<__compactRuntime\.ConstructorResult<PS>>/);
  const contractInfoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const contractInfo = JSON.parse(contractInfoBytes);
  assert.equal(contractInfo['compiler-version'], '0.38.0');
  assert.equal(contractInfo['compiler-commit'], 'd542da7d7b9ea109ecf73f44eca43e7bdeedcc56');
  const inspect = contractInfo.circuits.find(circuit => circuit.name === 'inspect');
  assert.deepEqual(inspect.arguments, []);
  assert.deepEqual(inspect['result-type'], {
    'type-name': 'Tuple', types: [
      { 'type-name': 'Uint', maxval: 255 },
      { 'type-name': 'Uint', maxval: 255 },
    ],
  });
  assert.deepEqual(contractInfo.ledger.map(({ name, index }) => ({ name, index })), [
    { name: 'first', index: 0 }, { name: 'last', index: 1 },
  ]);

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const key = '00'.repeat(32);
  const contract = new Contract({});
  const initial = async bytes => contract.initialState(runtime.createConstructorContext(null, key), bytes);
  const { currentContractState } = await initial(Uint8Array.of(1, 128, 255));
  assert.equal(ledger(currentContractState.data).first, 1n);
  assert.equal(ledger(currentContractState.data).last, 255n);
  const context = runtime.createCircuitContext({
    circuitId: 'inspect', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: currentContractState.data, privateState: null,
  });
  const result = await contract.circuits.inspect(context);
  assert.deepEqual(result.result, [1n, 255n]);
  await assert.rejects(() => initial(Uint8Array.of(1, 128)), /length|size|3/);

  const sha = bytes => createHash('sha256').update(bytes).digest('hex');
  console.log(JSON.stringify({
    fixture: 'ConstructorBytePattern.inspect', compiler, runtime: packageInfo.version,
    constructorType: 'Uint8Array', constructorBytes: [1, 128, 255],
    orderedState: { first: '1', last: '255' }, inspect: ['1', '255'],
    wrongWidthRejected: true,
    compactSourceSha256: sha(readFileSync(source)),
    compactContractInfoSha256: sha(contractInfoBytes),
    compactDeclarationSha256: sha(readFileSync(join(generated, 'contract/index.d.ts'))),
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
