import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/counter-compare.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact compiler, got ${compilerVersion}`);

const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/CounterCompare.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'counter-compare-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const runtime = await import(runtimeUrl);
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = runtime;
  const { Contract, ledger } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(1);
  const spender = new Uint8Array(32).fill(2);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
  const initial = currentContractState.data;
  const run = async (name, state, ...args) => {
    const result = await contract.circuits[name](createCircuitContext({
      circuitId: name,
      contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey,
      contractState: state,
      privateState: null,
    }), ...args);
    return [result.result, result.context.callContext.currentQueryContext.state];
  };

  const thresholds = [[301n, true], [300n, false], [299n, false], [(1n << 64n) - 1n, true]];
  for (const [threshold, expected] of thresholds) {
    const [result, state] = await run('inspect', initial, threshold);
    assert.deepEqual(result, [300n, expected]);
    assert.equal(ledger(state).total, 300n);
  }

  const [, seeded] = await run('seedNested', initial, owner, spender);
  assert.equal(ledger(seeded).epochs.member(owner), true);
  for (const [threshold, expected] of thresholds) {
    const [result] = await run('inspectNested', seeded, owner, spender, threshold, true);
    assert.deepEqual(result, [expected]);
  }

  const [inactive, unchanged] = await run('inspectNested', initial, owner, spender, 301n, false);
  assert.deepEqual(inactive, [false]);
  assert.equal(ledger(unchanged).epochs.member(owner), false);
  await assert.rejects(() => run('inspectNested', initial, owner, spender, 301n, true));

  const maximum = (1n << 64n) - 1n;
  const uint64 = new runtime.CompactTypeUnsignedInteger(maximum, 8);
  const counter = value => runtime.StateValue.newCell({
    value: uint64.toValue(value), alignment: uint64.alignment(),
  });
  const seededRoot = value => new runtime.ChargedState(runtime.StateValue.newArray()
    .arrayPush(counter(value))
    .arrayPush(runtime.StateValue.newMap(new runtime.StateMap())));
  const boundary = [];
  for (const [seed, after, expected] of [
    [maximum - 300n, maximum, false],
    [maximum - 301n, maximum - 1n, true],
  ]) {
    const [result, state] = await run('inspect', seededRoot(seed), maximum);
    assert.deepEqual(result, [after, expected]);
    assert.equal(ledger(state).total, after);
    boundary.push({seed: seed.toString(), after: after.toString(), threshold: maximum.toString(), below: expected});
  }

  const normalize = value => {
    if (typeof value === 'bigint') return value.toString();
    if (value instanceof Uint8Array) return Array.from(value);
    if (Array.isArray(value)) return value.map(normalize);
    if (value instanceof Map) return [...value.entries()].map(([key, entry]) => [normalize(key), normalize(entry)]);
    if (value && typeof value === 'object') {
      return Object.fromEntries(Object.entries(value).map(([key, entry]) => [key, normalize(entry)]));
    }
    return value;
  };
  const stateFrame = state => JSON.stringify(normalize(state.state.encode()));
  const beforeInvalid = stateFrame(initial);
  const outside = maximum + 1n;
  let rootDiagnostic;
  await assert.rejects(() => run('inspect', initial, outside), error => {
    rootDiagnostic = String(error);
    return true;
  });
  assert.equal(rootDiagnostic,
    `CompactError: type error: inspect argument 1 (argument 2 as invoked from Typescript) at CounterCompare.compact line 7 char 1; expected value of type Uint<0..${outside}> but received ${outside}n`);
  assert.equal(stateFrame(initial), beforeInvalid);
  let nestedDiagnostic;
  await assert.rejects(() => run('inspectNested', initial, owner, spender, outside, false), error => {
    nestedDiagnostic = String(error);
    return true;
  });
  assert.equal(nestedDiagnostic,
    `CompactError: type error: inspectNested argument 3 (argument 4 as invoked from Typescript) at CounterCompare.compact line 22 char 1; expected value of type Uint<0..${outside}> but received ${outside}n`);
  assert.equal(stateFrame(initial), beforeInvalid);
  assert.equal(ledger(initial).total, 0n);
  assert.equal(ledger(initial).epochs.member(owner), false);
  console.log(JSON.stringify({
    fixture: 'CounterCompare', compact: compilerVersion,
    thresholds: thresholds.map(([threshold, expected]) => ({ threshold: threshold.toString(), expected })),
    standaloneReadAfterIncrement: 300,
    nestedReadAfterSeed: 300,
    inactiveMissingPath: false,
    activeMissingPathRejected: true,
    boundary,
    invalidThreshold: {
      value: outside.toString(), rootDiagnostic, disabledNestedDiagnostic: nestedDiagnostic,
      absentOwner: true, statePreserved: true,
    },
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
