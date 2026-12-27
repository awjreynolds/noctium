import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/byte-storage-cells.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/ByteStorageCells.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1987-byte-storage-cells-'));
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, `Compact compilation failed:\n${compiled.stderr || compiled.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const contextFor = (name, state) => runtime.createCircuitContext({
    circuitId: name,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  });
  const invoke = async (name, state, ...args) => {
    const call = await contract.circuits[name](contextFor(name, state), ...args);
    return [call.result, call.context.callContext.currentQueryContext.state];
  };
  const values = state => [
    [...ledger(state).emptyCell], [...ledger(state).oneCell],
  ];
  const stateBytes = state => {
    const snapshot = new runtime.ContractState();
    snapshot.data = state;
    return Buffer.from(snapshot.serialize());
  };
  const initial = currentContractState.data;
  assert.deepEqual(values(initial), [[], [0]]);
  const [initialRead] = await invoke('inspect', initial);
  assert.deepEqual(initialRead.map(value => [...value]), [[], [0]]);
  const [updatedRead, updated] = await invoke('update', initial,
    Uint8Array.of(), Uint8Array.of(7));
  assert.deepEqual(updatedRead.map(value => [...value]), [[], [7]]);
  assert.deepEqual(values(updated), [[], [7]]);
  const [inspected] = await invoke('inspect', updated);
  assert.deepEqual(inspected.map(value => [...value]), [[], [7]]);
  const beforeRejected = stateBytes(updated);
  const submitted = contextFor('update', updated);
  await assert.rejects(
    async () => contract.circuits.update(submitted, Uint8Array.of(0), Uint8Array.of(9)),
    /type error: update argument 1 .*expected value of type Bytes<0>/,
  );
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected,
    'wrong-width update changed the submitted query state');
  assert.deepEqual(stateBytes(updated), beforeRejected, 'wrong-width update changed the predecessor state');
  assert.deepEqual(values(updated), [[], [7]]);

  const [controlResult, controlState] = await invoke('update', updated,
    Uint8Array.of(), Uint8Array.of(9));
  assert.deepEqual(controlResult.map(value => [...value]), [[], [9]]);
  assert.deepEqual(values(controlState), [[], [9]]);
  assert.notDeepEqual(stateBytes(controlState), beforeRejected, 'valid update must change ledger bytes');
  assert.deepEqual(values(initial), [[], [0]]);

  console.log(JSON.stringify({
    compact: version,
    runtime: runtimePackage.version,
    initial: [[], [0]],
    updated: [[], [7]],
    rejectedNonemptyBytes0: [0],
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
