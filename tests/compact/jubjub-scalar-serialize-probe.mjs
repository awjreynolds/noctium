import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/jubjub-scalar-serialize-probe.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const jubjubSource = join(root, 'tests/compact/JubjubScalarSerializeProbe.compact');
const controlSource = join(root, 'tests/compact/ScalarSerializeControl.compact');
const jubjubOrder = 6554484396890773809930967563523245729705921265872317281365359162392183254199n;
const serialized = value => Uint8Array.from({ length: 34 }, (_, index) =>
  index < 2 ? 0 : Number((value >> BigInt((index - 2) * 8)) & 255n));
const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1895-jubjub-scalar-serialize-'));

const compiled = async (name, source) => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, output], { encoding: 'utf8' });
  assert.equal(result.status, 0, `${name} failed:\n${result.stderr || result.stdout}`);
  const runtimeLink = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  return (await import(pathToFileURL(join(output, 'contract/index.js')).href)).pureCircuits;
};

try {
  const control = await compiled('control', controlSource);
  assert.deepEqual(control.encode(7n), serialized(7n));

  const jubjub = await compiled('jubjub', jubjubSource);
  const accepted = [0n, 7n, jubjubOrder - 1n];
  for (const value of accepted) {
    assert.deepEqual(jubjub.encode(value), serialized(value));
    assert.equal(jubjub.decode(serialized(value)), value);
  }
  assert.equal(jubjub.decode(serialized(jubjubOrder + 7n)), 7n);
  const otherVersion = serialized(7n);
  otherVersion[1] = 1;
  assert.throws(() => jubjub.decode(otherVersion), /deserialization version mismatch, expected 0\.0/);

  console.log(JSON.stringify({
    compiler: compact,
    runtime: runtimePackage.version,
    jubjubSourceSha256: sha256(jubjubSource),
    controlSourceSha256: sha256(controlSource),
    control: { input: '7', bytes: Array.from(control.encode(7n)) },
    jubjub: { accepted: accepted.map(String), orderPlusSevenDecodesTo: '7', otherVersionRejected: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
