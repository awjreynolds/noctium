import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/framed-record-vector-codec.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'framed-record-vector-codec-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/FramedRecordVectorCodec.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const readings = [
    { active: true, count: 258n },
    { active: false, count: 513n },
  ];
  const canonical = Uint8Array.of(0, 0, 1, 2, 1, 0, 1, 2, 0);
  assert.deepEqual(pureCircuits.encodeReadings(readings), canonical);
  assert.deepEqual(pureCircuits.decodeReadings(canonical), readings);
  assert.deepEqual(pureCircuits.decodeReadings(Uint8Array.of(0, 0, 1, 2, 1, 0, 1, 2, 9)), readings);
  assert.throws(() => pureCircuits.decodeReadings(canonical.subarray(0, 8)));
  assert.throws(() => pureCircuits.decodeReadings(Uint8Array.of(...canonical, 0)));
  assert.throws(() => pureCircuits.decodeReadings(Uint8Array.of(0, 0, 2, 2, 1, 0, 1, 2, 0)));
  assert.throws(() => pureCircuits.decodeReadings(Uint8Array.of(0, 1, 1, 2, 1, 0, 1, 2, 0)),
    /deserialization version mismatch, expected 0\.0/);
  assert.throws(() => pureCircuits.encodeReadings([
    { active: true, count: 65536n }, readings[1],
  ]));

  console.log(JSON.stringify({
    fixture: 'FramedRecordVectorCodec',
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    readings: readings.map(({ active, count }) => ({ active, count: count.toString() })),
    canonical: Array.from(canonical),
    trailingPaddingAccepted: true,
    wrongWidthRejected: true,
    malformedBooleanRejected: true,
    otherVersionRejected: true,
    outOfBoundUInt16Rejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
