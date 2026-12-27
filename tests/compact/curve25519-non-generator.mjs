import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory, resultPath] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory && resultPath,
  'usage: node tests/compact/curve25519-non-generator.mjs <compactc-0.38.0> <runtime-0.23.0> <results.json>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1633-curve25519-compact-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/Curve25519NonGenerator.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const { ed25519 } = await import(pathToFileURL(resolve(runtimeDirectory,
    '../../@noble/curves/ed25519.js')).href);
  const point = runtime.curve25519MulGenerator(2n);
  const scalar = (1n << 200n) + 1n;
  const [x, y, transportedScalar] = pureCircuits.project(point, scalar);
  assert.deepEqual([x, y, transportedScalar], [point.x, point.y, scalar]);
  const compressed = Buffer.from(ed25519.Point.fromAffine(point).toBytes()).toString('hex');
  assert.equal(compressed, 'c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022');
  const atoms = (value) => value.map((bytes) => runtime.valueToBigInt([bytes]).toString());
  const pointAtoms = atoms(runtime.CompactTypeCurve25519Point.toValue(point));
  const xAtoms = atoms(runtime.CompactTypeCurve25519Base.toValue(x));
  const yAtoms = atoms(runtime.CompactTypeCurve25519Base.toValue(y));
  const scalarAtoms = atoms(runtime.CompactTypeCurve25519Scalar.toValue(scalar));
  assert.deepEqual(pointAtoms, [...xAtoms, ...yAtoms]);
  writeFileSync(resultPath, JSON.stringify({
    compiler, runtime: runtimePackage.version, multiple: '2',
    point: { x: String(x), y: String(y), compressed, atoms: pointAtoms },
    scalar: { value: String(scalar), atoms: scalarAtoms },
    base: { x: xAtoms, y: yAtoms },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
