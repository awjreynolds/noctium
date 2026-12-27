import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/counter-reset-increment.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'counter-reset-increment-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/CounterResetIncrement.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(4);
  const spender = new Uint8Array(32).fill(7);
  const sibling = new Uint8Array(32).fill(9);
  const missingOwner = new Uint8Array(32).fill(8);
  const maximum = (1n << 64n) - 1n;
  const bytes32 = new runtime.CompactTypeBytes(32);
  const uint64 = new runtime.CompactTypeUnsignedInteger(maximum, 8);
  const aligned = (descriptor, value) => ({
    value: descriptor.toValue(value), alignment: descriptor.alignment(),
  });
  const counter = value => runtime.StateValue.newCell(aligned(uint64, value));
  const nested = new runtime.StateMap()
    .insert(aligned(bytes32, spender), counter(maximum))
    .insert(aligned(bytes32, sibling), counter(9n));
  const owners = new runtime.StateMap()
    .insert(aligned(bytes32, owner), runtime.StateValue.newMap(nested));
  const state = runtime.StateValue.newArray()
    .arrayPush(counter(10n))
    .arrayPush(runtime.StateValue.newMap(owners));
  const initial = new runtime.ChargedState(state);
  const view = current => ({
    total: ledger(current).total.toString(),
    selected: ledger(current).epochs.lookup(owner).lookup(spender).read().toString(),
    sibling: ledger(current).epochs.lookup(owner).lookup(sibling).read().toString(),
  });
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
  const stateFrame = current => JSON.stringify(normalize(current.state.encode()));
  const invoke = async (current, selectedOwner, enabled) => {
    const context = runtime.createCircuitContext({
      circuitId: 'resetThenIncrease',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey,
      contractState: current,
      privateState: null,
    });
    const call = await contract.circuits.resetThenIncrease(context, selectedOwner, spender, enabled);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };

  const before = stateFrame(initial);
  assert.deepEqual(view(initial), { total: '10', selected: maximum.toString(), sibling: '9' });
  await assert.rejects(invoke(initial, owner, false), /arithmetic overflow/);
  assert.equal(stateFrame(initial), before, 'disabled reset changed the original state');
  await assert.rejects(invoke(initial, missingOwner, true));
  assert.equal(stateFrame(initial), before, 'missing owner changed the original state');

  const [result, after] = await invoke(initial, owner, true);
  assert.deepEqual(result, [10n, 1n]);
  assert.deepEqual(view(after), { total: '10', selected: '1', sibling: '9' });
  assert.equal(stateFrame(initial), before, 'successful call changed the original state');
  console.log(JSON.stringify({
    compact: compilerVersion,
    runtime: runtime.versionString,
    initial: view(initial),
    enabled: { returns: result.map(String), state: view(after) },
    rejected: { disabledOverflow: true, missingOwner: true, originalStatePreserved: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
