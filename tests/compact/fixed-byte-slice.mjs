import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/fixed-byte-slice.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'fixed-byte-slice-'));
try {
  const generated = join(scratch, 'accepted');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtures, 'FixedByteSlice.compact'), generated]);
  const invalidOutput = join(scratch, 'rejected');
  const invalid = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(fixtures, 'FixedByteSliceInvalid.compact'), invalidOutput],
    { encoding: 'utf8' });
  assert.equal(invalid.status, 255);
  const diagnostic = (invalid.stderr || invalid.stdout).trim();
  assert.match(diagnostic, /slice index 31 plus length 3 is out-of-bounds for a Bytes value of length 33/);
  assert.equal(existsSync(invalidOutput), false);
  const emptyInvalidOutput = join(scratch, 'empty-rejected');
  const emptyInvalid = spawnSync(compactc,
    ['--feature-ledger-10', '--skip-zk', join(fixtures, 'FixedByteSliceEmptyInvalid.compact'), emptyInvalidOutput],
    { encoding: 'utf8' });
  assert.equal(emptyInvalid.status, 255);
  const emptyDiagnostic = (emptyInvalid.stderr || emptyInvalid.stdout).trim();
  assert.match(emptyDiagnostic, /slice index 34 plus length 0 is out-of-bounds for a Bytes value of length 33/);
  assert.equal(existsSync(emptyInvalidOutput), false);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { versionString } = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(versionString, '0.23.0');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const metadata = readFileSync(join(generated, 'compiler/contract-info.json'));
  const { circuits } = JSON.parse(metadata);
  const bytesType = length => ({ 'type-name': 'Bytes', length });
  assert.deepEqual(circuits, [{
    name: 'windows',
    pure: true,
    proof: false,
    arguments: [{ name: 'payload', type: bytesType(33) }],
    'result-type': { 'type-name': 'Tuple', types: [bytesType(3), bytesType(0)] },
  }]);

  const payload = Uint8Array.from({ length: 33 }, (_, index) => index + 1);
  payload.set([0, 128, 255], 30);
  const [tail, terminal] = pureCircuits.windows(payload);
  assert.deepEqual(tail, Uint8Array.of(0, 128, 255));
  assert.deepEqual(terminal, new Uint8Array(0));
  assert.throws(() => pureCircuits.windows(payload.slice(0, -1)), /33/);

  console.log(JSON.stringify({
    compiler,
    runtime: versionString,
    circuits,
    metadataSha256: createHash('sha256').update(metadata).digest('hex'),
    payload: Array.from(payload),
    tail: Array.from(tail),
    terminal: Array.from(terminal),
    wrongWidthRejected: true,
    outOfBoundsDiagnostic: diagnostic,
    emptyOutOfBoundsDiagnostic: emptyDiagnostic,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
