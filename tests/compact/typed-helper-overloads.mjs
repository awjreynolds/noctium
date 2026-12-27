import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/typed-helper-overloads.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'typed-helper-overloads-'));
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const accepted = compile('TypedHelperOverloads');
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const rejected = compile('TypedHelperOverloadsInvalid');
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic,
    /TypedHelperOverloadsInvalid\.compact line 13 char 10:\s+call site ambiguity \(multiple compatible functions\) in call to selected/);
  assert.equal(existsSync(rejected.output), false);

  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const invoke = flag => contract.circuits.compare(runtime.createCircuitContext({
    circuitId: 'compare',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  }), flag, 7n);
  const whenTrue = (await invoke(true)).result;
  const whenFalse = (await invoke(false)).result;
  assert.deepEqual(whenTrue, [41n, 87n]);
  assert.deepEqual(whenFalse, [42n, 87n]);

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sources: Object.fromEntries(['TypedHelperOverloads', 'TypedHelperOverloadsInvalid']
      .map(name => [name, sourceSha256(name)])),
    cases: [
      { flag: true, count: 7, result: whenTrue.map(String) },
      { flag: false, count: 7, result: whenFalse.map(String) },
    ],
    rejection: { diagnostic: rejected.diagnostic, outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
