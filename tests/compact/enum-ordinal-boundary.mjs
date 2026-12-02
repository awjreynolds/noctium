import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/enum-ordinal-boundary.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
assert.equal(runtime.versionString, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'enum-ordinal-boundary-'));
const members = count => Array.from({ length: count }, (_, index) => `V${index}`).join(', ');
const preamble = `pragma language_version 0.28;\nimport CompactStandardLibrary;\n\n` +
  `enum Kind256 { ${members(256)} }\n` +
  `enum Kind257 { ${members(257)} }\n\n`;
const validSource = preamble + `
export pure circuit compare(input: Bytes<2>): [Bytes<1>, Bytes<2>, Kind257] {
  return [serialize<Kind256, 1>(Kind256.V255),
    serialize<Kind257, 2>(Kind257.V256),
    deserialize<Kind257, 2>(input)];
}
`;
const invalidSource = preamble + `
export pure circuit invalid(): Bytes<1> {
  return serialize<Kind257, 1>(Kind257.V256);
}
`;
const compile = (name, text) => {
  const source = join(scratch, `${name}.compact`);
  const output = join(scratch, name);
  writeFileSync(source, text);
  const result = spawnSync(compactc, ['--skip-zk', source, output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const valid = compile('EnumOrdinalBoundary', validSource);
  assert.equal(valid.status, 0, valid.diagnostic);
  const invalid = compile('EnumOrdinalBoundaryInvalid', invalidSource);
  assert.equal(invalid.status, 255);
  assert.match(invalid.diagnostic, /actual serialized size 2 exceeds specified length 1/);
  assert.equal(existsSync(invalid.output), false);

  const runtimeLink = join(valid.output, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(valid.output, 'contract/index.js')).href);
  const cases = [
    { input: [255, 0], decoded: 255 },
    { input: [0, 1], decoded: 256 },
  ];
  for (const testCase of cases) {
    const [encoded255, encoded256, decoded] = pureCircuits.compare(Uint8Array.from(testCase.input));
    assert.deepEqual(encoded255, Uint8Array.of(255));
    assert.deepEqual(encoded256, Uint8Array.of(0, 1));
    assert.equal(decoded, testCase.decoded);
  }
  for (const invalidBytes of [[255, 255], [1, 1]]) {
    assert.throws(() => pureCircuits.compare(Uint8Array.from(invalidBytes)));
  }
  console.log(JSON.stringify({
    compiler,
    runtime: runtime.versionString,
    sourceSha256: {
      valid: createHash('sha256').update(validSource).digest('hex'),
      invalid: createHash('sha256').update(invalidSource).digest('hex'),
    },
    ordinal255: [255],
    ordinal256: [0, 1],
    cases,
    invalidInputs: [[255, 255], [1, 1]],
    invalidSerialization: 'actual serialized size 2 exceeds specified length 1',
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
