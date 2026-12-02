import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/nested-either-bundle.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.36\.1 \(7fa3a117c /);
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtime.version, '0.21.0');

function leaves(type, path = []) {
  switch (type['type-name']) {
    case 'Struct':
      return type.elements.flatMap(field => leaves(field.type, [...path, field.name]));
    case 'Boolean':
      return [[path.join('.'), 'Bool']];
    case 'Uint':
      return [[path.join('.'), `UIntRange<${type.maxval + 1}>`]];
    default:
      assert.fail(`unexpected nested Either type ${type['type-name']}`);
  }
}

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/CompositeEitherInput.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-either-bundle-'));
try {
  execFileSync(compactc, ['--skip-zk', source, scratch]);
  const bytes = readFileSync(join(scratch, 'compiler/contract-info.json'));
  const info = JSON.parse(bytes);
  assert.equal(info['compiler-version'], '0.36.1');
  assert.equal(info['compiler-commit'], '7fa3a117c5e7efe9d2c51da04263e5f0b3509144');
  assert.equal(info['runtime-version'], runtime.version);
  const entry = info.circuits.find(circuit => circuit.name === 'echoNested');
  assert.ok(entry, 'Compact must export echoNested');
  assert.equal(entry.arguments.length, 1);
  const [argument] = entry.arguments;
  const result = entry['result-type'];
  for (const type of [argument.type, result]) {
    assert.equal(type.name, 'Either');
    assert.equal(type.elements[2].type.name, 'Maybe');
  }
  const sha = content => createHash('sha256').update(content).digest('hex');
  console.log(JSON.stringify({
    compiler: version,
    compilerCommit: info['compiler-commit'],
    runtime: runtime.version,
    entrypoint: entry.name,
    argument: { name: argument.name, leaves: leaves(argument.type) },
    result: { leaves: leaves(result) },
    sourceSha256: sha(readFileSync(source)),
    contractInfoSha256: sha(bytes),
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
