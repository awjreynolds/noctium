import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/native-bytes-concat.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = name => join(root, `tests/compact/${name}.compact`);
const sha256 = data => createHash('sha256').update(data).digest('hex');
const scratchRoot = join(root, 'build/experiments');
mkdirSync(scratchRoot, { recursive: true });
const scratch = mkdtempSync(join(scratchRoot, 'native-bytes-concat-'));
const compile = name => {
  const output = join(scratch, name);
  const run = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: run.status, diagnostic: (run.stderr || run.stdout).trim() };
};
try {
  const accepted = compile('NativeBytesConcat');
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const rejected = compile('NativeBytesConcatInvalid');
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic,
    /actual return type \[Bytes<3>, Bytes<3>, Bytes<0>\] and declared return type\s+\[Bytes<2>, Bytes<3>, Bytes<0>\]/);
  assert.equal(existsSync(rejected.output), false);

  const metadata = readFileSync(join(accepted.output, 'compiler/contract-info.json'));
  const info = JSON.parse(metadata);
  const bytesType = length => ({ 'type-name': 'Bytes', length });
  assert.deepEqual(info.circuits, [{
    name: 'concatenate', pure: true, proof: false,
    arguments: [
      { name: 'empty0', type: bytesType(0) },
      { name: 'payload3', type: bytesType(3) },
    ],
    'result-type': { 'type-name': 'Tuple', types: [bytesType(3), bytesType(3), bytesType(0)] },
  }]);
  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const results = pureCircuits.concatenate(new Uint8Array(0), Uint8Array.of(0, 128, 255));
  assert.deepEqual(results, [Uint8Array.of(0, 128, 255), Uint8Array.of(0, 128, 255), new Uint8Array(0)]);
  assert.throws(() => pureCircuits.concatenate(Uint8Array.of(1), Uint8Array.of(0, 128, 255)), /Bytes<0>/);

  console.log(JSON.stringify({
    compiler, runtime: runtimePackage.version,
    sources: Object.fromEntries(['NativeBytesConcat', 'NativeBytesConcatInvalid']
      .map(name => [name, sha256(readFileSync(source(name)))])),
    metadataSha256: sha256(metadata),
    resultTypes: [3, 3, 0],
    accepted: results.map(value => Array.from(value)),
    nonemptyBytes0Rejected: true,
    rejected: { status: rejected.status, diagnostic: rejected.diagnostic, outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
