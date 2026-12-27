import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const [compactc, noctium] = process.argv.slice(2);
assert.ok(compactc && noctium,
  'usage: node tests/compact/imported-type-visibility-diagnostic.mjs <compactc-0.38.0> <noctium>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const profile = join(root, 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json');
const compactSourcePath = join(root, 'tests/compact/ImportedTypeVisibilityDiagnostic.compact');
const leanSourcePath = join(root, 'tests/modules/ImportedTypeVisibilityDiagnostic.lean');
const compactSource = readFileSync(compactSourcePath, 'utf8');
const leanSource = readFileSync(leanSourcePath, 'utf8');
const compactPublic = '  import {Count as LocalCount} from Source;';
const compactPrivate = '  import {Secret as LocalCount} from Source;';
const leanPublic = 'with "public", "LocalCount"';
const leanPrivate = 'with "public", "Secret"';
assert.equal(compactSource.split(compactPublic).length - 1, 1);
assert.equal(leanSource.split(leanPublic).length - 1, 1);

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'imported-type-visibility-diagnostic-'));
const leanEnv = { ...process.env, LEAN_PATH: resolve(dirname(noctium), '../lib/lean') };
// All generated source paths are relative to their own working directory. This
// keeps the raw compiler text stable while each run uses a unique scratch path.
function compile(compactDir, leanDir, shifted) {
  mkdirSync(compactDir, { recursive: true });
  mkdirSync(leanDir, { recursive: true });
  const compactText = compactSource.replace(compactPublic,
    `${shifted ? '\n' : ''}${compactPrivate}`);
  const leanText = leanSource.replace(leanPublic, leanPrivate).replace(
    'noctium_module_type LocalCount',
    `${shifted ? '\n' : ''}noctium_module_type LocalCount`);
  writeFileSync(join(compactDir, 'ImportedTypeVisibilityRejected.compact'), compactText);
  writeFileSync(join(leanDir, 'ImportedTypeVisibilityRejected.lean'), leanText);
  const compactResult = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    'ImportedTypeVisibilityRejected.compact', 'output'],
    { cwd: compactDir, encoding: 'utf8' });
  const leanResult = spawnSync(noctium, ['compile',
    'ImportedTypeVisibilityRejected.lean', '--target', profile,
    '--emit', 'ledger', '--emit', 'witness', '--output', 'output'],
    { cwd: leanDir, env: leanEnv, encoding: 'utf8' });
  assert.ifError(compactResult.error);
  assert.ifError(leanResult.error);
  assert.equal(existsSync(join(compactDir, 'output')), false);
  assert.equal(existsSync(join(leanDir, 'output')), false);
  assert.equal(existsSync(join(compactDir, 'output/contract/index.js')), false);
  assert.equal(existsSync(join(leanDir, 'output/noctium.json')), false);
  return {
    compact: { exitCode: compactResult.status, stdout: compactResult.stdout,
      stderr: compactResult.stderr },
    noctium: { exitCode: leanResult.status, stdout: leanResult.stdout,
      stderr: leanResult.stderr },
  };
}

try {
  const compactPositive = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', compactSourcePath,
    join(scratch, 'compact-positive')], { cwd: root, encoding: 'utf8' });
  assert.equal(compactPositive.status, 0, compactPositive.stderr || compactPositive.stdout);
  assert.equal(existsSync(join(scratch, 'compact-positive/contract/index.js')), true);

  const leanPositive = spawnSync(noctium, ['compile', leanSourcePath,
    '--target', profile, '--emit', 'ledger', '--emit', 'witness',
    '--output', join(scratch, 'lean-positive')],
    { cwd: root, env: leanEnv, encoding: 'utf8' });
  assert.equal(leanPositive.status, 0, leanPositive.stderr || leanPositive.stdout);
  assert.equal(existsSync(join(scratch, 'lean-positive/Codec.echo.zkir')), true);

  const original = compile(join(scratch, 'compact-original'), join(scratch, 'lean-original'), false);
  const shifted = compile(join(scratch, 'compact-shifted'), join(scratch, 'lean-shifted'), true);
  const recorded = JSON.parse(readFileSync(join(root,
    'tests/compact/ImportedTypeVisibilityDiagnostic.expected.json'), 'utf8'));
  assert.deepEqual({ original, shifted }, recorded);

  const compactLocation = /ImportedTypeVisibilityRejected\.compact line 9 char 11:/;
  const leanLocation = /ImportedTypeVisibilityRejected\.lean:30:0: error:/;
  assert.match(original.compact.stderr, compactLocation);
  assert.match(original.noctium.stdout, leanLocation);
  assert.doesNotMatch(shifted.compact.stderr, compactLocation);
  assert.doesNotMatch(shifted.noctium.stdout, leanLocation);
  assert.match(shifted.compact.stderr, /line 10 char 11:/);
  assert.match(shifted.noctium.stdout, /:31:0: error:/);
  assert.match(original.compact.stderr, /no export named Secret in module Source/);
  assert.match(original.noctium.stdout, /module view 'public' does not expose 'Secret' as a type/);

  process.stdout.write(`Compact ${version} public import accepted; private import rejected:\n`);
  process.stdout.write(original.compact.stderr);
  process.stdout.write('Noctium public import accepted; private import rejected:\n');
  process.stdout.write(original.noctium.stdout);
  process.stdout.write('Shifted source moved both diagnostic spans by one line; stale spans rejected.\n');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
