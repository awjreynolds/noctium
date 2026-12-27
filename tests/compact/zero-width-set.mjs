import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/zero-width-set.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'zero-width-set-'));

try {
  const source = join(projectRoot, 'tests/compact/ZeroWidthSet.compact');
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
  const contextFor = (name, state) => createCircuitContext({
    circuitId: name, contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state, privateState: null,
  });
  const invoke = async (name, state, memberValue) => {
    const call = await contract.circuits[name](contextFor(name, state), memberValue);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = (state) => {
    const copy = new ContractState();
    copy.data = state;
    return Buffer.from(copy.serialize());
  };
  const removePopulatedMember = async (state) => {
    const before = stateBytes(state);
    const submitted = contextFor('deleteMember', state);
    await assert.rejects(
      async () => contract.circuits.deleteMember(submitted, oneByte),
      /type error: deleteMember argument 1 .*expected value of type Bytes<0>/,
    );
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), before,
      'rejected deletion changed the submitted query state');
    assert.deepEqual(stateBytes(state), before, 'rejected deletion changed the populated predecessor');

    const [result, after] = await invoke('deleteMember', state, value);
    assert.notDeepEqual(stateBytes(after), before, 'valid deletion must change ledger bytes');
    return [result, after];
  };

  let state = currentContractState.data;
  const [initialResult, inspected] = await invoke('readMember', state, value);
  assert.deepEqual(initialResult, [false, 0n]);
  assert.deepEqual(snapshot(inspected), snapshot(state));
  const steps = [{ name: 'initial', result: [initialResult[0], initialResult[1].toString()], snapshot: snapshot(state) }];
  assert.deepEqual(steps[0].snapshot, { members: [], size: '0', empty: true });
  for (const [name, circuit, expected] of [
    ['insert', 'addMember', [true, 1n]],
    ['reinsert', 'addMember', [true, 1n]],
    ['remove', 'deleteMember', [false, 0n]],
    ['absentRemove', 'deleteMember', [false, 0n]],
  ]) {
    const before = snapshot(state);
    const [result, after] = name === 'remove'
      ? await removePopulatedMember(state)
      : await invoke(circuit, state, value);
    assert.deepEqual(result, expected, name);
    state = after;
    const expectedSnapshot = expected[0]
      ? { members: [[]], size: '1', empty: false }
      : { members: [], size: '0', empty: true };
    assert.deepEqual(snapshot(state), expectedSnapshot, `${name} exact empty member`);
    if (name === 'reinsert' || name === 'absentRemove') {
      assert.deepEqual(snapshot(state), before, `${name} must preserve Set contents`);
    }
    steps.push({ name, result: [result[0], result[1].toString()], snapshot: snapshot(state) });
  }
  const beforeInvalid = snapshot(state);
  await assert.rejects(invoke('addMember', state, oneByte));
  assert.deepEqual(snapshot(state), beforeInvalid, 'wrong-width member rejects before state write');
  console.log(JSON.stringify({ compact: compilerVersion, runtime: runtimePackage.version,
    steps, oneByte: 'rejected-before-write' }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
