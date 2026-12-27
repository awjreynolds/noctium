import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-record-list.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-record-list-'));

try {
  const source = join(projectRoot, 'tests/compact/NestedRecordList.compact');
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
  const { ContractState, createCircuitContext, createConstructorContext, dummyContractAddress } = await import(runtimeUrl);
  const { Contract } = await import(contractUrl);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    createConstructorContext(null, walletKey),
  );

  const context = (name, state) => createCircuitContext({
    circuitId: name,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const invoke = async (name, state, ...args) => {
    const call = await contract.circuits[name](context(name, state), ...args);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const stateBytes = state => {
    const contractState = new ContractState();
    contractState.data = state;
    return Buffer.from(contractState.serialize());
  };
  const readHead = async (name, state) => {
    const before = stateBytes(state);
    const [result, returnedState] = await invoke(name, state);
    assert.deepEqual(stateBytes(state), before, `${name} changed the predecessor state`);
    assert.deepEqual(stateBytes(returnedState), before, `${name} returned different ledger bytes`);
    return result;
  };

  const absent = {
    is_some: false,
    value: { memo: { first: 0n, active: false }, tag: 0n },
  };

  let uintState = currentContractState.data;
  const initialUIntHead = await readHead('head', uintState);
  assert.deepEqual(initialUIntHead, absent,
    'empty Uint<16> list head should return a typed zero');

  const firstUInt = { memo: { first: 513n, active: true }, tag: 17n };
  const secondUInt = { memo: { first: 65_535n, active: false }, tag: 23n };
  const beforeFirstPush = stateBytes(uintState);
  [, uintState] = await invoke('push', uintState, firstUInt);
  assert.notDeepEqual(stateBytes(uintState), beforeFirstPush, 'first UInt16 push must change ledger bytes');
  [, uintState] = await invoke('push', uintState, secondUInt);
  const newestUIntHead = await readHead('head', uintState);
  assert.deepEqual(newestUIntHead, { is_some: true, value: secondUInt },
    'head should return the newest Uint<16> nested record');

  [, uintState] = await invoke('pop', uintState);
  const olderUIntHead = await readHead('head', uintState);
  assert.deepEqual(olderUIntHead, { is_some: true, value: firstUInt },
    'one pop should reveal the first Uint<16> nested record');

  const beforeRejectedPush = stateBytes(uintState);
  const rejectedContext = context('push', uintState);
  await assert.rejects(() => contract.circuits.push(rejectedContext, {
    memo: { first: 65_536n, active: true }, tag: 17n,
  }));
  assert.deepEqual(stateBytes(uintState), beforeRejectedPush, 'rejected push changed the predecessor');
  assert.deepEqual(stateBytes(rejectedContext.callContext.currentQueryContext.state), beforeRejectedPush,
    'rejected push changed the failed query state');
  const preservedUIntHead = await readHead('head', uintState);
  assert.deepEqual(preservedUIntHead, { is_some: true, value: firstUInt },
    'rejected push should leave the older Uint<16> nested record at the head');

  const [, retriedState] = await invoke('push', uintState, secondUInt);
  const retriedUIntHead = await readHead('head', retriedState);
  assert.deepEqual(retriedUIntHead, { is_some: true, value: secondUInt },
    'retry should put the valid Uint<16> nested record at the head');

  const zeroUInt = { ...secondUInt, memo: { ...secondUInt.memo, first: 0n } };
  const negativeUInt = { ...zeroUInt, memo: { ...zeroUInt.memo, first: -1n } };
  const beforeLowerBound = stateBytes(retriedState);
  const lowerBoundContext = context('push', retriedState);
  await assert.rejects(async () => contract.circuits.push(lowerBoundContext, negativeUInt),
    { message: /^type error: push argument 1\b/ });
  assert.deepEqual(stateBytes(retriedState), beforeLowerBound, 'negative push changed the predecessor');
  assert.deepEqual(stateBytes(lowerBoundContext.callContext.currentQueryContext.state), beforeLowerBound,
    'negative push changed the submitted query state');
  assert.deepEqual(await readHead('head', retriedState), retriedUIntHead,
    'negative push must preserve the populated List head');

  const [, zeroState] = await invoke('push', retriedState, zeroUInt);
  assert.notDeepEqual(stateBytes(zeroState), beforeLowerBound, 'zero push must change ledger bytes');
  assert.deepEqual(await readHead('head', zeroState), { is_some: true, value: zeroUInt },
    'zero push must put the exact nested record at the head');

  let nativeState = currentContractState.data;
  const firstNative = { memo: { first: 11n, active: true }, tag: 101n };
  const secondNative = { memo: { first: 22n, active: false }, tag: 202n };
  const initialNativeHead = await readHead('headNative', nativeState);
  assert.deepEqual(initialNativeHead, absent, 'empty Native list head should be None');
  [, nativeState] = await invoke('pushNative', nativeState, firstNative);
  [, nativeState] = await invoke('pushNative', nativeState, secondNative);
  const newestNativeHead = await readHead('headNative', nativeState);
  assert.deepEqual(newestNativeHead, { is_some: true, value: secondNative },
    'Native and Bool nested records should retain their existing list behavior');
  [, nativeState] = await invoke('popNative', nativeState);
  const olderNativeHead = await readHead('headNative', nativeState);
  assert.deepEqual(olderNativeHead, { is_some: true, value: firstNative },
    'one Native list pop should reveal the first nested record');
  [, nativeState] = await invoke('popNative', nativeState);
  const emptyNativeHead = await readHead('headNative', nativeState);
  assert.deepEqual(emptyNativeHead, absent,
    'Native list head should be None after both records are popped');

  console.log('Compact 0.38.0 matched nested Uint<16> List defaults, pushFront, head, popFront, bounds, and the Native/Bool route');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
