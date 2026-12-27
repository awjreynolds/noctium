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
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const consumer = readFileSync(join(root, 'tests/compact/SelectedCircuitVisibility.compact'), 'utf8');
const originalSource = readFileSync(join(root, 'tests/compact/SelectedCircuitSource.compact'), 'utf8');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/1605-compact-'));
const sha = content => createHash('sha256').update(content).digest('hex');

async function compileAndRun(name, source, expected) {
  const directory = join(scratch, name);
  mkdirSync(directory);
  const path = join(directory, 'SelectedCircuitVisibility.compact');
  const output = join(directory, 'generated');
  writeFileSync(path, consumer);
  writeFileSync(join(directory, 'SelectedCircuitSource.compact'), source);
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', path, output], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const metadata = JSON.parse(readFileSync(join(output, 'compiler/contract-info.json'), 'utf8'));
  assert.deepEqual(metadata.circuits.map(circuit => circuit.name), ['run']);
  const abi = readFileSync(join(output, 'contract/index.d.ts'), 'utf8');
  assert.match(abi, /run\(value_0: bigint\): bigint;/);
  assert.doesNotMatch(abi, /hidden|chosen|selected\(/);
  const link = join(output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');
  const generated = await import(pathToFileURL(join(output, 'contract/index.js')).href);
  assert.equal(generated.pureCircuits.run(17n), expected);
  return { sourceSha256: sha(source), contractJsSha256: sha(readFileSync(join(output, 'contract/index.js'))),
    selected: metadata.circuits.map(circuit => circuit.name), result: expected.toString() };
}

try {
  const base = await compileAndRun('base', originalSource, 20n);
  const changedSource = originalSource.replace('value + 3', 'value + 4');
  assert.notEqual(changedSource, originalSource);
  const changed = await compileAndRun('changed', changedSource, 21n);
  assert.notEqual(base.sourceSha256, changed.sourceSha256);
  assert.notEqual(base.contractJsSha256, changed.contractJsSha256);

  const hidden = consumer.replace('chosen(value)', 'hidden(value)');
  const hiddenDirectory = join(scratch, 'hidden');
  mkdirSync(hiddenDirectory);
  const hiddenPath = join(hiddenDirectory, 'HiddenAccess.compact');
  const hiddenOutput = join(hiddenDirectory, 'generated');
  writeFileSync(hiddenPath, hidden);
  writeFileSync(join(hiddenDirectory, 'SelectedCircuitSource.compact'), originalSource);
  const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', hiddenPath, hiddenOutput], { encoding: 'utf8' });
  assert.notEqual(rejected.status, 0);
  assert.match(rejected.stderr, /unbound identifier hidden/);
  assert.equal(existsSync(hiddenOutput), false);

  console.log(JSON.stringify({ compact: version, runtime: runtimePackage.version,
    base, changed, hiddenAccess: 'rejected-before-output' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
