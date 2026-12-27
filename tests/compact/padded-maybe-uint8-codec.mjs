import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/padded-maybe-uint8-codec.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'padded-maybe-uint8-codec-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/PaddedMaybeUInt8Codec.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const encodings = [
    { input: { is_some: false, value: 0n }, expected: [0, 0, 0, 0, 0] },
    { input: { is_some: false, value: 17n }, expected: [0, 0, 0, 17, 0] },
    { input: { is_some: true, value: 17n }, expected: [0, 0, 1, 17, 0] },
  ];
  for (const { input, expected } of encodings) {
    assert.deepEqual(pureCircuits.encodeMaybe(input), Uint8Array.from(expected));
  }

  const decodings = [
    { frame: [0, 0, 0, 17, 255], expected: { is_some: false, value: 17n }, canonical: [0, 0, 0, 17, 0] },
    { frame: [0, 0, 1, 17, 255], expected: { is_some: true, value: 17n }, canonical: [0, 0, 1, 17, 0] },
  ];
  for (const { frame, expected, canonical } of decodings) {
    const decoded = pureCircuits.decodeMaybe(Uint8Array.from(frame));
    assert.deepEqual(decoded, expected);
    assert.deepEqual(pureCircuits.encodeMaybe(decoded), Uint8Array.from(canonical));
  }

  const invalidTag = Uint8Array.of(0, 0, 2, 17, 0);
  const invalidTagError = 'expected Boolean';
  assert.throws(() => pureCircuits.decodeMaybe(invalidTag),
    error => String(error).includes(invalidTagError));
  assert.throws(() => pureCircuits.decodeMaybe(Uint8Array.of(0, 1, 1, 17, 0)),
    /deserialization version mismatch, expected 0\.0/);

  console.log(JSON.stringify({
    fixture: 'PaddedMaybeUInt8Codec',
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    encodings: encodings.map(({ input, expected }) => ({
      isSome: input.is_some,
      value: Number(input.value),
      bytes: expected,
    })),
    decodings: decodings.map(({ frame, expected, canonical }) => ({
      frame,
      isSome: expected.is_some,
      retainedValue: Number(expected.value),
      canonical,
    })),
    invalidTagError,
    otherVersionRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
