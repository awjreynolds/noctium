import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/crossed-tuple-uint-equality.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/CrossedTupleUIntEquality.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'crossed-tuple-uint-equality-'));
try {
  const output = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, output]);
  const runtimeLink = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  const results = {
    narrowFirst: [pureCircuits.narrowFirst([7n, 255n], [7n, 255n]),
      pureCircuits.narrowFirst([7n, 255n], [7n, 256n])],
    wideFirst: [pureCircuits.wideFirst([7n, 255n], [7n, 255n]),
      pureCircuits.wideFirst([7n, 256n], [7n, 255n])],
  };
  assert.deepEqual(results, { narrowFirst: [true, false], wideFirst: [true, false] });
  assert.throws(() => pureCircuits.narrowFirst([7n, 256n], [7n, 255n]),
    /type error: narrowFirst argument 1 .*expected value of type/);
  assert.throws(() => pureCircuits.wideFirst([7n, 255n], [7n, 256n]),
    /type error: wideFirst argument 2 .*expected value of type/);

  const text = readFileSync(source, 'utf8');
  for (const [name, left, right] of [
    ['crossedFirst', '[Uint<8>, Uint<16>]', '[Uint<16>, Uint<8>]'],
    ['crossedReverse', '[Uint<16>, Uint<8>]', '[Uint<8>, Uint<16>]'],
  ]) {
    const invalid = join(scratch, `${name}.compact`);
    writeFileSync(invalid, `${text}\nexport pure circuit ${name}(left: ${left}, right: ${right}): Boolean { return left == right; }\n`);
    const rejectedOutput = join(scratch, name);
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalid, rejectedOutput],
      { encoding: 'utf8' });
    assert.ifError(rejected.error);
    assert.equal(rejected.status, 255, `${name} should reject at source`);
    assert.match(`${rejected.stderr}\n${rejected.stdout}`,
      /incompatible types .* for equality operator/);
    assert.equal(existsSync(rejectedOutput), false, `${name} published output`);
  }
  console.log(JSON.stringify({ compiler, runtime: runtime.version, results,
    crossed: ['rejected before artifacts', 'rejected before artifacts'] }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
