import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/named-fold-overloads.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'named-fold-overloads-'));
const names = ['NamedFoldOverloads', 'NamedFoldOverloadsInvalid'];
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const accepted = compile(names[0]);
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const rejected = compile(names[1]);
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic, /supplied argument types:\s+\(Bytes<1>, Boolean\)/);
  assert.match(rejected.diagnostic, /declared argument types[^]*\(Boolean, Boolean\)[^]*\(Field, Boolean\)/);
  assert.equal(existsSync(rejected.output), false);

  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const cases = [
    { input: [true, false], result: [false, '312'] },
    { input: [false, true], result: [false, '321'] },
    { input: [true, true], result: [true, '311'] },
  ];
  for (const testCase of cases) {
    const result = (await contract.circuits.compare(runtime.createCircuitContext({
      circuitId: 'compare',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: currentContractState.data,
      privateState: null,
    }), ...testCase.input)).result;
    assert.deepEqual(result, [testCase.result[0], BigInt(testCase.result[1])]);
  }

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sources: Object.fromEntries(names.map(name => [name, sourceSha256(name)])),
    cases,
    rejection: { diagnostic: rejected.diagnostic, outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
