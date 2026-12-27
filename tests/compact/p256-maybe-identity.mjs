import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/p256-maybe-identity.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1783-p256-maybe-identity-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(projectRoot, 'tests/compact/P256MaybeIdentity.compact'), generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const generator = runtime.secp256r1MulGenerator(1n);
  const identity = runtime.secp256r1MulGenerator(0n);
  const result = pureCircuits.inspect(generator);
  assert.deepEqual(identity, { x: 0n, y: 0n, identity: true });
  assert.deepEqual(result, [
    { is_some: true, value: generator },
    { is_some: true, value: identity },
    { is_some: false, value: identity },
    identity,
  ]);
  const compressed = `${(generator.y & 1n) === 0n ? '02' : '03'}${
    generator.x.toString(16).padStart(64, '0')}`;
  assert.equal(compressed, '036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296');
  console.log(JSON.stringify({
    fixture: 'P256MaybeIdentity.inspect', compact, runtime: runtimePackage.version,
    generator: { compressed, x: generator.x, y: generator.y },
    presentGenerator: { is_some: true, value: generator },
    presentIdentity: result[1], absentIdentity: result[2], identityPoint: result[3],
  }, (_, value) => typeof value === 'bigint' ? value.toString() : value));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
