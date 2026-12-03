import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/jubjub-scalar-serialize-probe.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const jubjubSource = join(root, 'tests/compact/JubjubScalarSerializeProbe.compact');
const controlSource = join(root, 'tests/compact/ScalarSerializeControl.compact');
const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1895-jubjub-scalar-serialize-'));

try {
  const controlOutput = join(scratch, 'control');
  const control = spawnSync(compactc, ['--skip-zk', controlSource, controlOutput],
    { encoding: 'utf8' });
  assert.equal(control.status, 0, `scalar control failed:\n${control.stderr || control.stdout}`);
  const runtimeLink = join(controlOutput, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(controlOutput, 'contract/index.js')).href);
  const controlBytes = pureCircuits.encode(7n);
  const expected = new Uint8Array(32);
  expected[0] = 7;
  assert.deepEqual(controlBytes, expected);

  const jubjubOutput = join(scratch, 'jubjub');
  const probe = spawnSync(compactc, ['--skip-zk', jubjubSource, jubjubOutput],
    { encoding: 'utf8' });
  const diagnostic = (probe.stderr || probe.stdout).trim();
  assert.equal(probe.status, 254, `expected pinned compiler failure:\n${diagnostic}`);
  assert.match(diagnostic, /Exception in check-types\/Linlined: detected at compiler\/circuit-passes\/check-types-Linlined\.ss line 250 char 22/);
  assert.match(diagnostic, /cannot cast from JubjubScalar to Bytes<32>/);
  assert.equal(existsSync(jubjubOutput), false, 'failed wrapper emitted fresh artifacts');

  console.log(JSON.stringify({
    compiler: compact,
    runtime: runtimePackage.version,
    jubjubSourceSha256: sha256(jubjubSource),
    controlSourceSha256: sha256(controlSource),
    control: { input: '7', bytes: Array.from(controlBytes) },
    jubjub: { category: 'check-types/Linlined internal error', status: probe.status,
      diagnostic, emittedArtifacts: false },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
