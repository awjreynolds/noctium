import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath, 'pass Compact 0.38.0 compiler and Runtime 0.23.0 directory');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtime = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtime.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const sourceRoot = join(root, 'tests/compact');
const consumer = readFileSync(join(sourceRoot, 'ImportViewNameResolution.compact'), 'utf8');
const left = readFileSync(join(sourceRoot, 'import-views/left/Shared.compact'), 'utf8');
const right = readFileSync(join(sourceRoot, 'import-views/right/Shared.compact'), 'utf8');
const sha = text => createHash('sha256').update(text).digest('hex');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1875-compact-'));

function writeSources(directory, leftSource) {
  mkdirSync(join(directory, 'import-views/left'), { recursive: true });
  mkdirSync(join(directory, 'import-views/right'), { recursive: true });
  const input = join(directory, 'ImportViewNameResolution.compact');
  writeFileSync(input, consumer);
  writeFileSync(join(directory, 'import-views/left/Shared.compact'), leftSource);
  writeFileSync(join(directory, 'import-views/right/Shared.compact'), right);
  return input;
}

try {
  const base = join(scratch, 'base');
  const input = writeSources(base, left);
  const output = join(base, 'generated');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', input, output], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, compiled.stderr || compiled.stdout);
  const metadata = JSON.parse(readFileSync(join(output, 'compiler/contract-info.json'), 'utf8'));
  assert.deepEqual(metadata.circuits.map(circuit => circuit.name), ['chooseLeft', 'chooseRight']);
  for (const circuit of metadata.circuits) {
    assert.equal(circuit.pure, true);
    assert.deepEqual(circuit.arguments.map(argument => argument.type['type-name']), ['Field']);
    assert.equal(circuit['result-type']['type-name'], 'Field');
  }
  const abi = readFileSync(join(output, 'contract/index.d.ts'), 'utf8');
  assert.match(abi, /chooseLeft\(value_0: bigint\): bigint;/);
  assert.match(abi, /chooseRight\(value_0: bigint\): bigint;/);
  const generatedSource = readFileSync(join(output, 'contract/index.js'), 'utf8');
  assert.match(generatedSource, /_chooseLeft_0\(value_0\) \{ return this\._offset_0\(value_0\); \}/);
  assert.match(generatedSource, /_chooseRight_0\(value_0\) \{ return this\._offset_1\(value_0\); \}/);
  const link = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');
  const generated = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  assert.equal(generated.pureCircuits.chooseLeft(7n), 10n);
  assert.equal(generated.pureCircuits.chooseRight(7n), 12n);

  const duplicate = join(scratch, 'duplicate');
  const duplicateLeft = left.replace(
    '  export pure circuit offset(value: Field): Field { return value + 3; }',
    '  export pure circuit offset(value: Field): Field { return value + 3; }\n' +
    '  export pure circuit offset(value: Field): Field { return value + 4; }');
  assert.notEqual(duplicateLeft, left);
  const duplicateInput = writeSources(duplicate, duplicateLeft);
  const duplicateOutput = join(duplicate, 'generated');
  const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', duplicateInput, duplicateOutput], { encoding: 'utf8' });
  assert.notEqual(rejected.status, 0);
  assert.match(rejected.stderr, /call site ambiguity \(multiple compatible functions\) in call to Left\$offset/);
  assert.equal(existsSync(duplicateOutput), false);

  console.log(JSON.stringify({
    compact: version,
    runtime: runtime.version,
    input: '7',
    selected: metadata.circuits.map(circuit => circuit.name),
    results: { chooseLeft: '10', chooseRight: '12' },
    sourceSha256: { consumer: sha(consumer), left: sha(left), right: sha(right) },
    generatedJsSha256: sha(generatedSource),
    duplicateExport: 'rejected-before-output'
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
