import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/guarded-zero-width-set.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'guarded-zero-width-set-'));

try {
  const source = join(projectRoot, 'tests/compact/GuardedZeroWidthSet.compact');
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: projectRoot, encoding: 'utf8',
  });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtimeUrl = pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href;
  const contractUrl = pathToFileURL(join(generated, 'contract/index.js')).href;
  const { CompactTypeBytes, ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(runtimeUrl);
  const { Contract, ledger } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    createConstructorContext(null, walletKey),
  );
  const value = new Uint8Array(0);
  const oneByte = new Uint8Array([7]);
  const keyType = new CompactTypeBytes(0);
  const emptyKey = { value: keyType.toValue(value), alignment: keyType.alignment() };
  const snapshot = (state) => {
    const set = ledger(state).members;
    const map = state.state.asArray()[0].asMap();
    const keys = map.keys();
    assert.deepEqual(keys, set.isEmpty() ? [] : [emptyKey], 'raw Set keys');
    for (const key of keys) {
      assert.equal(map.get(key)?.type(), 'null', 'raw Set member marker');
    }
    return {
      members: [...set].map((member) => Array.from(member)),
      size: set.size().toString(),
      empty: set.isEmpty(),
    };
  };
  const stateBytes = (state) => {
    const copy = new ContractState();
    copy.data = state;
    return Buffer.from(copy.serialize());
  };
  const updateContext = (state) => createCircuitContext({
    circuitId: 'update', contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state, privateState: null,
  });
  const invoke = async (state, memberValue, adding) => {
    const call = await contract.circuits.update(updateContext(state), memberValue, adding);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };

  let state = currentContractState.data;
  const steps = [];
  for (const [name, adding, expected] of [
    ['skip', false, [false, 0n]],
    ['insert', true, [true, 1n]],
    ['reinsert', true, [true, 1n]],
  ]) {
    const before = snapshot(state);
    const beforeBytes = stateBytes(state);
    const [result, after] = await invoke(state, value, adding);
    assert.deepEqual(result, expected, name);
    const expectedSnapshot = adding
      ? { members: [[]], size: '1', empty: false }
      : { members: [], size: '0', empty: true };
    assert.deepEqual(snapshot(after), expectedSnapshot, `${name} exact empty member`);
    if (name === 'insert') {
      assert.notDeepEqual(stateBytes(after), beforeBytes, 'first insertion must change ledger bytes');
    } else {
      assert.deepEqual(snapshot(after), before, `${name} must preserve Set contents`);
      assert.deepEqual(stateBytes(state), beforeBytes, `${name} changed the predecessor state`);
      assert.deepEqual(stateBytes(after), beforeBytes, `${name} returned different ledger bytes`);
    }
    steps.push({ name, adding, result: [result[0], result[1].toString()], snapshot: snapshot(after) });
    state = after;
  }
  const beforeInvalid = snapshot(state);
  const beforeInvalidBytes = stateBytes(state);
  const submitted = updateContext(state);
  await assert.rejects(async () => contract.circuits.update(submitted, oneByte, true));
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeInvalidBytes,
    'wrong-width rejection changed the submitted query state');
  assert.deepEqual(stateBytes(state), beforeInvalidBytes, 'wrong-width rejection changed the predecessor state');
  assert.deepEqual(snapshot(state), beforeInvalid, 'wrong-width member rejects before state write');
  console.log(JSON.stringify({ compact: compilerVersion, runtime: runtimePackage.version,
    steps, oneByte: 'rejected-before-write' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
