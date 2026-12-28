import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { refused } from '../refused.mjs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/mutual-helper-recursion.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const baseline = JSON.parse(readFileSync(join(root, 'tests/mutual-helper-recursion-diagnostics.json'), 'utf8'));
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.equal(version, baseline.compactVersion, 'Compact compiler version');
const runtime = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtime, 'package.json'), 'utf8')).version,
  baseline.runtimeVersion, 'Compact Runtime version');

const target = 'profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json';
assert.equal(target, baseline.target, 'target profile');
const compactSource = 'tests/compact/MutualHelperRecursion.compact';
const leanSource = 'tests/MutualHelperRecursion.lean';
const compactText = readFileSync(join(root, compactSource), 'utf8');
const leanText = readFileSync(join(root, leanSource), 'utf8');
const compactMutation = 'return value + 1;';
const leanMutation = '.binary .add (.ref "value") (.native 1)';
assert.equal(compactText.split(compactMutation).length, 2);
assert.equal(leanText.split(leanMutation).length, 2);
const hash = (path) => createHash('sha256').update(readFileSync(join(root, path))).digest('hex');
const run = (command, args) => {
  const result = spawnSync(command, args, { cwd: root, encoding: 'utf8' });
  assert.ifError(result.error);
  assert.notEqual(result.status, null, `${command} exited without a status`);
  return { status: result.status, output: result.stdout + result.stderr };
};
const nativeArgs = (source, output) => ['exe', 'noctium', 'compile', source,
  '--target', target, '--emit', 'ledger', '--output', output];
const normalizeDiagnostic = (output, source) => output.trim()
  .replaceAll(join(root, source), basename(source))
  .replaceAll(source, basename(source));

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'mutual-helper-recursion.'));
const experiment = relative(root, scratch);
try {
  const compactOut = `${experiment}/compact-control`;
  const compactControl = run(compactc, ['--feature-ledger-10', '--skip-zk', compactSource, compactOut]);
  assert.equal(compactControl.status, 0, compactControl.output);
  const runtimeLink = join(root, compactOut, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtime, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(root, compactOut, 'contract/index.js')).href);

  const nativeOut = `${experiment}/native-control`;
  const nativeControl = run('lake', nativeArgs(leanSource, nativeOut));
  assert.equal(nativeControl.status, 0, nativeControl.output);
  const zkir = `${nativeOut}/MutualHelperRecursion.run.zkir`;
  const impact = `${nativeOut}/MutualHelperRecursion.run.impact.json`;
  const acyclic = {
    input: '2',
    output: String(pureCircuits.run(2n)),
    compactSourceSha256: hash(compactSource),
    noctiumSourceSha256: hash(leanSource),
    impactSha256: hash(impact),
    zkirSha256: hash(zkir),
  };
  for (const [field, value] of Object.entries(acyclic)) {
    assert.equal(value, baseline.acyclic[field], `acyclic ${field}`);
  }

  const compactCycle = compactText.replace(compactMutation, 'return first(value);');
  const leanCycle = leanText.replace(leanMutation, '.call "first" [.ref "value"]')
    .split('private def helperContext')[0];
  const cases = [
    { name: 'original', compact: compactCycle, lean: leanCycle },
    { name: 'shifted', compact: compactCycle.replace('circuit second', '\ncircuit second'),
      lean: leanCycle.replace('    {id := ⟨0, 1⟩', '\n    {id := ⟨0, 1⟩') },
  ];
  assert.deepEqual(cases.map(({ name }) => name), baseline.diagnostics.map(({ case: name }) => name));
  for (const [index, item] of cases.entries()) {
    const compactFile = `${experiment}/${item.name}.compact`;
    const leanFile = `${experiment}/${item.name}.lean`;
    const compactRejectedOut = `${experiment}/${item.name}-compact-out`;
    const nativeRejectedOut = `${experiment}/${item.name}-native-out`;
    writeFileSync(join(root, compactFile), item.compact);
    writeFileSync(join(root, leanFile), item.lean);
    const compactRejected = run(compactc, ['--feature-ledger-10', '--skip-zk', compactFile, compactRejectedOut]);
    const nativeRejected = run('lake', nativeArgs(leanFile, nativeRejectedOut));
    assert.equal(compactRejected.status, 255);
    refused({ ...nativeRejected, stdout: nativeRejected.output, stderr: '' }, item.name);
    assert.equal(existsSync(join(root, compactRejectedOut, 'contract/index.js')), false);
    assert.equal(existsSync(join(root, nativeRejectedOut, 'MutualHelperRecursion.run.zkir')), false);
    const expected = baseline.diagnostics[index];
    const observed = {
      compactStatus: compactRejected.status,
      compactSourceSha256: hash(compactFile),
      noctiumStatus: nativeRejected.status,
      noctiumSourceSha256: hash(leanFile),
      executableOutputAbsent: true,
    };
    for (const [field, value] of Object.entries(observed)) {
      assert.equal(value, expected[field], `${item.name} ${field}`);
    }
    const retainedDirectory = 'build/experiments/mutual-helper-recursion';
    assert.equal(normalizeDiagnostic(compactRejected.output, compactFile),
      normalizeDiagnostic(expected.compactDiagnostic, `${retainedDirectory}/${item.name}.compact`),
      `${item.name} Compact diagnostic`);
    assert.equal(normalizeDiagnostic(nativeRejected.output, leanFile),
      normalizeDiagnostic(expected.noctiumDiagnostic, `${retainedDirectory}/${item.name}.lean`),
      `${item.name} Noctium diagnostic`);
  }
  console.log('Retained source, artifact and diagnostic evidence matched. Acyclic helpers returned 3.');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
