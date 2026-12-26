import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, rmdirSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/constructor-record-list.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/ConstructorRecordList.compact');
const experiments = join(projectRoot, 'build/experiments/886-constructor-record-list');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'run-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: projectRoot,
    encoding: 'utf8',
  });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const runtime = await import(runtimeUrl);
  const { Contract, ledger } = await import(contractUrl);
  assert.equal(runtime.versionString, '0.23.0');

  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const initialState = async (includeThird) => {
    const { currentContractState } = await contract.initialState(
      runtime.createConstructorContext(null, walletKey), 11n, 22n, includeThird,
    );
    return currentContractState.data;
  };
  let state = await initialState(false);
  const ownerFirst = { owner: 11n, active: false };
  const ownerSecond = { owner: 22n, active: true };
  const absent = { is_some: false, value: { owner: 0n, active: false } };

  assert.deepEqual([...ledger(state).history], [ownerSecond, ownerFirst]);

  const invoke = async (name, contractState) => {
    const context = runtime.createCircuitContext({
      circuitId: name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey,
      contractState,
      privateState: null,
    });
    const call = await contract.circuits[name](context);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = (state) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  const readHead = async (state) => {
    const before = stateBytes(state);
    const [result, returnedState] = await invoke('head', state);
    assert.deepEqual(stateBytes(state), before, 'head changed the predecessor state');
    assert.deepEqual(stateBytes(returnedState), before, 'head returned different ledger bytes');
    return result;
  };

  const initialHead = await readHead(state);
  assert.deepEqual(initialHead, { is_some: true, value: ownerSecond });

  const beforeFirstPop = stateBytes(state);
  [, state] = await invoke('pop', state);
  assert.notDeepEqual(stateBytes(state), beforeFirstPop, 'first pop must change ledger bytes');
  assert.deepEqual([...ledger(state).history], [ownerFirst]);
  const nextHead = await readHead(state);
  assert.deepEqual(nextHead, { is_some: true, value: ownerFirst });

  [, state] = await invoke('pop', state);
  assert.deepEqual([...ledger(state).history], []);
  const emptyHead = await readHead(state);
  assert.deepEqual(emptyHead, absent);

  const stateWithThird = await initialState(true);
  const ownerThird = { owner: 99n, active: false };
  assert.deepEqual([...ledger(stateWithThird).history], [ownerThird, ownerSecond, ownerFirst]);
  const thirdHead = await readHead(stateWithThird);
  assert.deepEqual(thirdHead, { is_some: true, value: ownerThird });

  console.log(JSON.stringify({
    fixture: 'ConstructorRecordList',
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    constructor: [{ owner: '11', active: false }, { owner: '22', active: true }],
    heads: [
      { is_some: true, value: { owner: '22', active: true } },
      { is_some: true, value: { owner: '11', active: false } },
      { is_some: false, value: { owner: '0', active: false } },
    ],
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
  try {
    rmdirSync(experiments);
  } catch (error) {
    if (error.code !== 'ENOENT' && error.code !== 'ENOTEMPTY') throw error;
  }
}
