import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compiler, runtimeArgument] = process.argv.slice(2);
assert.ok(compiler && runtimeArgument,
  'usage: node tests/compact/deep-opaque-bytes-list-snapshot-size.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = join(root, 'sdk/swift/Tests/NoctiumTests/Fixtures/DeepOpaqueBytesList');
const oracle = JSON.parse(readFileSync(join(fixture, 'compact.json'), 'utf8'));
const version = execFileSync(compiler, ['--version'], { encoding: 'utf8' }).trim();
const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(version, oracle.compact);
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, oracle.runtime);

const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'deep-opaque-bytes-list-size-'));
try {
  const compiled = join(scratch, 'compact');
  execFileSync(compiler, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/DeepOpaqueBytesList.compact'), compiled]);
  const runtimeLink = join(compiled, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(compiled, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const address = runtime.dummyContractAddress();
  const owner = new Uint8Array(32).fill(0x61);
  const selected = new Uint8Array(32).fill(0x62);
  const sibling = new Uint8Array(32).fill(0x63);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const invoke = (state, entrypoint, ...args) => contract.circuits[entrypoint](runtime.createCircuitContext({
    circuitId: entrypoint, contractAddress: address, coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  }), ...args);
  const nextState = ({ context }) => context.callContext.currentQueryContext.state;
  const observe = (state, stage, selectedCount) => {
    const payloads = ledger(state).payloads.lookup(owner);
    const selectedList = payloads.lookup(selected);
    const siblingList = payloads.lookup(sibling);
    assert.deepEqual([...selectedList].map(bytes => [...bytes]), oracle[stage].selected.items);
    assert.deepEqual([...siblingList].map(bytes => [...bytes]), oracle[stage].sibling.items);
    assert.equal(selectedList.length(), selectedCount);
    assert.equal(siblingList.length(), 1n);
    return { selected: selectedList.length().toString(), sibling: siblingList.length().toString(),
      selectedIsEmpty: selectedList.length() === 0n };
  };

  let state = currentContractState.data;
  state = nextState(await invoke(state, 'clear', owner, selected));
  state = nextState(await invoke(state, 'clear', owner, sibling));
  state = nextState(await invoke(state, 'push', owner, sibling, Uint8Array.of(0x80, 0, 0xfe)));
  state = nextState(await invoke(state, 'push', owner, selected, new Uint8Array()));
  state = nextState(await invoke(state, 'push', owner, selected, Uint8Array.of(0, 0xff)));
  const afterBinaryPush = observe(state, 'afterBinaryPush', 2n);
  state = nextState(await invoke(state, 'pop', owner, selected));
  state = nextState(await invoke(state, 'pop', owner, selected));
  const afterFinalPop = observe(state, 'afterFinalPop', 0n);
  console.log(JSON.stringify({ compact: version, runtime: runtimePackage.version,
    afterBinaryPush, afterFinalPop }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
