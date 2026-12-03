import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/zero-width-record-default.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(compiler, '0.36.1 (7fa3a117c 2026-11-11)');
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtime.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '2091-zero-width-record-default-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--skip-zk', join(root, 'tests/compact/ZeroWidthRecordDefault.compact'), generated,
  ]);
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  assert.equal(info['runtime-version'], runtime.version);
  const circuit = info.circuits.find(({ name }) => name === 'compare');
  const uint8 = { 'type-name': 'Uint', maxval: 255 };
  const bool = { 'type-name': 'Boolean' };
  const packetType = {
    'type-name': 'Struct',
    name: 'Packet',
    elements: [
      { name: 'inner', type: {
        'type-name': 'Struct',
        name: 'Inner',
        elements: [
          { name: 'emptyBytes', type: { 'type-name': 'Bytes', length: 0 } },
          { name: 'emptyVector', type: { 'type-name': 'Vector', length: 0, type: uint8 } },
          { name: 'count', type: uint8 },
        ],
      } },
      { name: 'enabled', type: bool },
    ],
  };
  assert.deepEqual(circuit.arguments, [{ name: 'packet', type: packetType }]);
  assert.deepEqual(circuit['result-type'], { 'type-name': 'Tuple', types: [packetType, bool] });

  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const baseline = {
    inner: { emptyBytes: new Uint8Array(0), emptyVector: [], count: 0n },
    enabled: false,
  };
  const [defaultPacket, equal] = pureCircuits.compare(baseline);
  assert.deepEqual(defaultPacket, baseline);
  assert.deepEqual(Object.keys(defaultPacket), ['inner', 'enabled']);
  assert.deepEqual(Object.keys(defaultPacket.inner), ['emptyBytes', 'emptyVector', 'count']);
  assert.equal(equal, true);
  assert.deepEqual(pureCircuits.compare({ ...baseline, inner: { ...baseline.inner, count: 1n } }),
    [baseline, false]);
  assert.deepEqual(pureCircuits.compare({ ...baseline, enabled: true }), [baseline, false]);

  for (const [field, value] of [['emptyBytes', Uint8Array.of(1)], ['emptyVector', [1n]]]) {
    const invalid = { ...baseline, inner: { ...baseline.inner, [field]: value } };
    assert.throws(() => pureCircuits.compare(invalid),
      /type error: compare argument 1 .*expected value of type struct Packet</, field);
  }
  console.log(JSON.stringify({
    compiler,
    runtime: runtime.version,
    equality: { exactDefault: true, countOne: false, enabledTrue: false },
    rejectedBeforeCompletion: ['one-element Bytes', 'one-element Vector'],
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
