import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, rmdirSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/generic-record-cell.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(projectRoot, 'tests/compact/GenericRecordCell.compact');
const experiments = join(projectRoot, 'build/experiments/893-generic-record-cell');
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
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, walletKey), Uint8Array.from([1, 2, 3, 4]),
  );
  const run = async (name, state, ...args) => {
    const context = runtime.createCircuitContext({
      circuitId: name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey,
      contractState: state,
      privateState: null,
    });
    const call = await contract.circuits[name](context, ...args);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = state => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  const runWithoutWrite = async (name, state, ...args) => {
    const before = stateBytes(state);
    const [result, returnedState] = await run(name, state, ...args);
    assert.deepEqual(stateBytes(state), before, `${name} changed the predecessor state`);
    assert.deepEqual(stateBytes(returnedState), before, `${name} returned different ledger bytes`);
    return [result, returnedState];
  };
  const readCell = state => ledger(state).cell_value;
  const expected = (issued, spent, tag) => ({
    issued: BigInt(issued), spent: BigInt(spent), tag: Uint8Array.from(tag),
  });
  const initialTag = [1, 2, 3, 4];
  const disabledTag = [9, 8, 7, 6];
  const enabledTag = [128, 0, 255, 42];

  let state = currentContractState.data;
  assert.deepEqual(readCell(state), expected(5, 42, initialTag));

  let [inspected] = await runWithoutWrite('inspect', state);
  assert.deepEqual(inspected, expected(5, 42, initialTag));

  const [disabledResult, afterDisabled] = await runWithoutWrite(
    'update', state, false, expected(11, 13, disabledTag),
  );
  assert.deepEqual(disabledResult, expected(5, 42, initialTag));
  assert.deepEqual(readCell(afterDisabled), expected(5, 42, initialTag));
  state = afterDisabled;

  const beforeUpdate = stateBytes(state);
  const [updatedResult, afterUpdate] = await run(
    'update', state, true, expected(8, 99, enabledTag),
  );
  assert.notDeepEqual(stateBytes(afterUpdate), beforeUpdate, 'enabled update must change ledger bytes');
  assert.deepEqual(updatedResult, expected(8, 99, enabledTag));
  assert.deepEqual(readCell(afterUpdate), expected(8, 99, enabledTag));
  state = afterUpdate;

  [inspected, state] = await runWithoutWrite('inspect', state);
  assert.deepEqual(inspected, expected(8, 99, enabledTag));
  assert.deepEqual(readCell(state), expected(8, 99, enabledTag));

  console.log(JSON.stringify({
    fixture: 'GenericRecordCell',
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    initial: { issued: '5', spent: '42', tag: initialTag },
    disabledWrite: {
      inputs: { enabled: false, next: { issued: '11', spent: '13', tag: disabledTag } },
      result: { issued: '5', spent: '42', tag: initialTag },
    },
    enabledWrite: { result: { issued: '8', spent: '99', tag: enabledTag } },
    reread: { issued: '8', spent: '99', tag: enabledTag },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
  try {
    rmdirSync(experiments);
  } catch (error) {
    if (error.code !== 'ENOENT' && error.code !== 'ENOTEMPTY') throw error;
  }
}
