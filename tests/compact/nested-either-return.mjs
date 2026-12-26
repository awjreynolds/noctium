import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-either-return.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-either-return-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/NestedEitherReturn.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const memo = Uint8Array.of(1, 2, 3, 4);
  const none = pureCircuits.choose(true, false, 255n, memo);
  const some = pureCircuits.choose(true, true, 255n, memo);
  const right = pureCircuits.choose(false, true, 255n, memo);
  assert.deepEqual(none, {
    is_left: true, left: { is_some: false, value: 0n }, right: new Uint8Array(4),
  });
  assert.deepEqual(some, {
    is_left: true, left: { is_some: true, value: 255n }, right: new Uint8Array(4),
  });
  assert.deepEqual(right, {
    is_left: false, left: { is_some: false, value: 0n }, right: memo,
  });
  assert.throws(() => pureCircuits.choose(true, true, 256n, memo));
  assert.throws(() => pureCircuits.choose(false, true, 255n, Uint8Array.of(1, 2, 3)));

  console.log(JSON.stringify({
    fixture: 'NestedEitherReturn', compiler: compilerVersion, runtime: runtimePackage.version,
    cases: ['left None', 'left Some(255)', 'right Bytes4 [1,2,3,4]'],
    inactiveDefaults: 'zero', malformedUint8AndBytes4Rejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
