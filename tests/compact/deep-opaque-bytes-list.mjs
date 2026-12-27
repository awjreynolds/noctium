import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/deep-opaque-bytes-list.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const sourceDirectory = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(sourceDirectory, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'deep-opaque-bytes-list-compact.'));

try {
  const generated = join(scratch, 'compact');
  const source = join(sourceDirectory, 'DeepOpaqueBytesList.compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { stdio: 'inherit' });
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const { createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } =
    await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(createConstructorContext(null, wallet));
  const owner = new Uint8Array(32).fill(0x61);
  const selected = new Uint8Array(32).fill(0x62);
  const sibling = new Uint8Array(32).fill(0x63);
  const missingOwner = new Uint8Array(32).fill(0x64);
  const missingGroup = new Uint8Array(32).fill(0x65);
  const emptyValue = new Uint8Array();
  const binaryValue = Uint8Array.of(0, 0xff);
  const siblingValue = Uint8Array.of(0x80, 0, 0xfe);
  const address = dummyContractAddress();
  const invoke = (state, entrypoint, ...args) => contract.circuits[entrypoint](createCircuitContext({
    circuitId: entrypoint,
    contractAddress: address,
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  }), ...args);
  const nextState = ({ context }) => context.callContext.currentQueryContext.state;
  const inspect = async (state, group) => {
    const { result } = await invoke(state, 'inspect', owner, group);
    const list = ledger(state).payloads.lookup(owner).lookup(group);
    return { is_some: result.is_some, value: [...result.value], items: [...list].map(item => [...item]) };
  };
  const observe = async (state, selectedItems) => {
    const observation = { selected: await inspect(state, selected), sibling: await inspect(state, sibling) };
    assert.deepEqual(observation.selected, {
      is_some: selectedItems.length !== 0,
      value: selectedItems[0] ?? [],
      items: selectedItems,
    });
    assert.deepEqual(observation.sibling, {
      is_some: true,
      value: [...siblingValue],
      items: [[...siblingValue]],
    });
    return observation;
  };

  let state = initial.currentContractState.data;
  await assert.rejects(() => invoke(state, 'inspect', missingOwner, selected));
  state = nextState(await invoke(state, 'clear', owner, selected));
  await assert.rejects(() => invoke(state, 'inspect', owner, missingGroup));
  state = nextState(await invoke(state, 'clear', owner, sibling));
  state = nextState(await invoke(state, 'push', owner, sibling, siblingValue));
  const afterClear = await observe(state, []);

  state = nextState(await invoke(state, 'push', owner, selected, emptyValue));
  const afterEmptyPush = await observe(state, [[]]);
  state = nextState(await invoke(state, 'push', owner, selected, binaryValue));
  const afterBinaryPush = await observe(state, [[...binaryValue], []]);
  state = nextState(await invoke(state, 'pop', owner, selected));
  const afterFirstPop = await observe(state, [[]]);
  state = nextState(await invoke(state, 'pop', owner, selected));
  const afterFinalPop = await observe(state, []);

  console.log(JSON.stringify({
    compact: compilerVersion,
    runtime: runtimePackage.version,
    missingOwnerRejected: true,
    missingGroupRejected: true,
    afterClear,
    afterEmptyPush,
    afterBinaryPush,
    afterFirstPop,
    afterFinalPop,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
