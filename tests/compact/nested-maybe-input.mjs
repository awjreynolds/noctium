import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-maybe-input.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1585-nested-maybe-input-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/NestedMaybeInput.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const initial = currentContractState.data;
  const context = () => runtime.createCircuitContext({
    circuitId: 'echo',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: initial,
    privateState: null,
  });
  const nested = (outer, inner, value) =>
    ({ is_some: outer, value: { is_some: inner, value: BigInt(value) } });
  const normalized = value => ({
    is_some: value.is_some,
    value: { is_some: value.value.is_some, value: Number(value.value.value) },
  });
  const cases = [
    ['outerAbsentInnerAbsent', nested(false, false, 255)],
    ['outerAbsentInnerPresent', nested(false, true, 255)],
    ['innerAbsent', nested(true, false, 255)],
    ['presentZero', nested(true, true, 0)],
    ['presentMax', nested(true, true, 255)],
  ];
  const observations = [];
  for (const [name, supplied] of cases) {
    const call = await contract.circuits.echo(context(), supplied);
    assert.deepEqual(call.result, supplied, `${name} must echo both tags and exact payload`);
    assert.equal(call.context.callContext.currentQueryContext.state.toString(), initial.toString());
    observations.push({ name, supplied: normalized(supplied), result: normalized(call.result) });
  }
  for (const bad of [
    { is_some: 'false', value: { is_some: false, value: 0n } },
    { is_some: true, value: { is_some: 'false', value: 0n } },
    nested(true, true, 256),
    nested(false, false, 256),
  ]) {
    await assert.rejects(contract.circuits.echo(context(), bad));
  }
  console.log(JSON.stringify({
    fixture: 'NestedMaybeInput', compact: compilerVersion, runtime: runtimePackage.version,
    cases: observations,
    rejected: ['outer tag', 'inner tag', 'present UInt8 256', 'inactive UInt8 256'],
    stateUnchanged: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
