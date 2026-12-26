import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/selected-record-list-reset.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/SelectedRecordListReset.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '1589-selected-record-list-reset-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract, ledger} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(1);
  const sibling = new Uint8Array(32).fill(2);
  const missing = new Uint8Array(32).fill(3);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = currentContractState.data;
  const invoke = async (name, ...args) => {
    const context = runtime.createCircuitContext({
      circuitId: name, contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
    });
    const call = await contract.circuits[name](context, ...args);
    state = call.context.callContext.currentQueryContext.state;
    return call.result;
  };
  const stateBytes = data => {
    const contractState = new runtime.ContractState();
    contractState.data = data;
    return Buffer.from(contractState.serialize());
  };

  await invoke('seed', owner, sibling);
  const before = await invoke('inspect', owner, sibling);
  assert.deepEqual(before, [false, 2n, true, 65535n, false, 23n,
    false, 1n, true, 1025n, true, 31n]);
  assert.equal(ledger(state).records.lookup(owner).length(), 2n);
  assert.equal(ledger(state).records.lookup(sibling).length(), 1n);

  const beforeReset = stateBytes(state);
  await invoke('resetSelected', owner);
  assert.notDeepEqual(stateBytes(state), beforeReset, 'enabled reset must change ledger bytes');
  const after = await invoke('inspect', owner, sibling);
  assert.deepEqual(after, [true, 0n, false, 0n, false, 0n,
    false, 1n, true, 1025n, true, 31n]);
  assert.equal(ledger(state).records.lookup(owner).length(), 0n);
  assert.equal(ledger(state).records.lookup(sibling).length(), 1n);

  const beforeSkippedReset = stateBytes(state);
  await invoke('inactiveReset', missing, false);
  assert.deepEqual(stateBytes(state), beforeSkippedReset);
  assert.equal(ledger(state).records.member(missing), false);
  assert.deepEqual(await invoke('inspect', owner, sibling), after);
  await assert.rejects(() => invoke('queryMissing', missing),
    error => error?.isCompactError === true);
  assert.deepEqual(stateBytes(state), beforeSkippedReset);
  assert.equal(ledger(state).records.member(missing), false);
  console.log(JSON.stringify({compiler, runtime: runtimePackage.version,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    before: {selectedEmpty: false, selectedCount: 2, selectedHead: [65535, false, 23],
      siblingCount: 1, siblingHead: [1025, true, 31]},
    after: {selectedEmpty: true, selectedCount: 0, siblingCount: 1,
      siblingHead: [1025, true, 31]},
    inactiveMissingResetPreservedState: true, activeMissingQueryRejected: true}, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
