import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, rmdirSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/selected-list-recovery.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments/selected-list-recovery');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'run-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/SelectedListRecovery.compact');
  const compile = spawnSync(compactc, ['--skip-zk', source, generated], { cwd: root, encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(1);
  const sibling = new Uint8Array(32).fill(2);
  const missing = new Uint8Array(32).fill(3);
  const value = new Uint8Array(128).fill(37);
  const earlierSibling = new Uint8Array(128).fill(25);
  const laterValue = new Uint8Array(128).fill(53);
  const zero = new Uint8Array(128);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = currentContractState.data;
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  const invoke = async (name, ...args) => {
    const call = await contract.circuits[name](contextFor(name), ...args);
    state = call.context.callContext.currentQueryContext.state;
    return call.result;
  };
  await invoke('seed', owner, sibling, value);
  assert.equal(ledger(state).lists.lookup(owner).length(), 0n);
  assert.equal(ledger(state).lists.lookup(sibling).length(), 1n);
  const recovered = await invoke('recover', owner, sibling);
  assert.deepEqual(recovered, [0n, false, zero, 1n, true, value]);
  assert.equal(ledger(state).lists.lookup(owner).length(), 0n);
  assert.equal(ledger(state).lists.lookup(sibling).length(), 1n);
  assert.deepEqual(await invoke('inspect', sibling), [1n, true, value]);
  await invoke('push', owner, value);
  assert.deepEqual(await invoke('inspect', owner), [1n, true, value]);
  assert.deepEqual(await invoke('inspect', sibling), [1n, true, value]);
  await invoke('recover', owner, sibling);
  await invoke('popOnly', owner);
  await assert.rejects(() => invoke('inspect', owner),
    error => error?.isCompactError === true);
  await assert.rejects(() => invoke('recover', missing, sibling),
    error => error?.isCompactError === true);
  state = currentContractState.data;
  await invoke('seed', owner, sibling, earlierSibling);
  await invoke('popOnly', owner);
  const normalize = item => {
    if (typeof item === 'bigint') return item.toString();
    if (item instanceof Uint8Array) return Array.from(item);
    if (Array.isArray(item)) return item.map(normalize);
    if (item instanceof Map) return [...item.entries()].map(([key, entry]) => [normalize(key), normalize(entry)]);
    if (item && typeof item === 'object') {
      return Object.fromEntries(Object.entries(item).map(([key, entry]) => [key, normalize(entry)]));
    }
    return item;
  };
  const stateFrame = current => JSON.stringify(normalize(current.state.encode()));
  const predecessor = stateFrame(state);
  assert.equal(ledger(state).lists.lookup(sibling).length(), 1n);
  await assert.rejects(() => invoke('inspect', owner),
    error => error?.isCompactError === true);
  assert.equal(stateFrame(state), predecessor);
  const submitted = contextFor('push');
  await assert.rejects(async () => contract.circuits.push(submitted, owner, laterValue),
    error => error?.isCompactError === true);
  assert.equal(stateFrame(submitted.callContext.currentQueryContext.state), predecessor,
    'rejected later push changed submitted query state');
  assert.equal(stateFrame(state), predecessor, 'rejected later push changed predecessor');
  const afterSeparatePop = await invoke('resetAndPush', owner, sibling, laterValue);
  assert.notEqual(stateFrame(state), predecessor, 'reset and push must change ledger encoding');
  assert.deepEqual(afterSeparatePop, [1n, true, laterValue, 1n, true, earlierSibling]);
  assert.deepEqual(await invoke('inspect', owner), [1n, true, laterValue]);
  assert.deepEqual(await invoke('inspect', sibling), [1n, true, earlierSibling]);
  console.log(JSON.stringify({
    fixture: 'SelectedListRecovery', compact: compiler, runtime: runtimePackage.version,
    owner: Buffer.from(owner).toString('hex'), sibling: Buffer.from(sibling).toString('hex'),
    value: Buffer.from(value).toString('hex'),
    recovered: { selectedLength: 0, selectedHasHead: false, siblingLength: 1, siblingHasHead: true },
    afterPush: { selectedLength: 1, selectedHasHead: true, siblingLength: 1, siblingHasHead: true },
    nullReadRejected: true, missingOwnerRejected: true,
    separatePop: {
      selectedNullReadRejected: true, ordinaryPushRejected: true,
      predecessorPreserved: true, selectedLength: 1,
      selectedHead: Buffer.from(laterValue).toString('hex'),
      siblingLength: 1, siblingHead: Buffer.from(earlierSibling).toString('hex'),
    },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
  try { rmdirSync(experiments); } catch (error) {
    if (error.code !== 'ENOENT' && error.code !== 'ENOTEMPTY') throw error;
  }
}
