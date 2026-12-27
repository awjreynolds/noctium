import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/vector-tuple-equality.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/VectorTupleEquality.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'vector-tuple-equality-'));
try {
  const output = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, output]);
  const runtimeLink = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  const results = {
    vectorFirst: [
      pureCircuits.vectorFirst([7n, 255n], [7n, 255n]),
      pureCircuits.vectorFirst([7n, 255n], [7n, 256n]),
    ],
    tupleFirst: [
      pureCircuits.tupleFirst([7n, 255n], [7n, 255n]),
      pureCircuits.tupleFirst([7n, 256n], [7n, 255n]),
    ],
  };
  assert.deepEqual(results, { vectorFirst: [true, false], tupleFirst: [true, false] });

  const text = readFileSync(source, 'utf8');
  for (const [name, replacement] of [
    ['arity', '[Uint<8>, Uint<16>]', '[Uint<8>]'],
    ['bool-element', '[Uint<8>, Uint<16>]', '[Uint<8>, Boolean]'],
  ].map(([name, original, replacement]) => [name, text.replaceAll(original, replacement)])) {
    assert.notEqual(replacement, text);
    const invalid = join(scratch, `${name}.compact`);
    writeFileSync(invalid, replacement);
    const rejectedOutput = join(scratch, name);
    const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', invalid, rejectedOutput],
      { encoding: 'utf8' });
    assert.ifError(rejected.error);
    assert.equal(rejected.status, 255, `${name} should reject at source`);
    assert.match(`${rejected.stderr}\n${rejected.stdout}`,
      /incompatible types .* for equality operator/);
    assert.equal(existsSync(rejectedOutput), false, `${name} published output`);
  }
  console.log(JSON.stringify({ compiler, runtime: runtime.version, results }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
