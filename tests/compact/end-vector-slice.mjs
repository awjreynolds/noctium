import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/end-vector-slice.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'end-vector-slice-'));
try {
  const generated = join(scratch, 'accepted');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtures, 'EndVectorSlice.compact'), generated]);
  const invalidOutput = join(scratch, 'rejected');
  const invalid = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(fixtures, 'EndVectorSliceInvalid.compact'), invalidOutput],
    { encoding: 'utf8' });
  assert.equal(invalid.status, 255);
  const diagnostic = (invalid.stderr || invalid.stdout).trim();
  assert.match(diagnostic,
    /slice index 3 plus length 0 is out-of-bounds for a vector of length 2/);
  assert.equal(existsSync(invalidOutput), false);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const payload = [1n, 255n];
  const terminal = pureCircuits.terminal(payload);
  assert.deepEqual(terminal, []);
  let wrongTypeDiagnostic;
  assert.throws(() => pureCircuits.terminal([1n, 256n]), error => {
    wrongTypeDiagnostic = String(error);
    return true;
  });
  assert.match(wrongTypeDiagnostic,
    /terminal argument 1.*expected value of type Vector<2, Uint<0\.\.256>>/);

  const metadata = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.deepEqual(metadata.circuits, [{
    name: 'terminal',
    pure: true,
    proof: false,
    arguments: [{ name: 'payload', type: {
      'type-name': 'Vector', length: 2,
      type: { 'type-name': 'Uint', maxval: 255 },
    } }],
    'result-type': {
      'type-name': 'Vector', length: 0,
      type: { 'type-name': 'Uint', maxval: 255 },
    },
  }]);
  console.log(JSON.stringify({
    compiler,
    runtime: runtime.versionString,
    payload: payload.map(String),
    terminal,
    wrongTypeDiagnostic,
    diagnostic,
    circuits: metadata.circuits,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
