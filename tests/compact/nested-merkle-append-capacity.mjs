import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/nested-merkle-append-capacity.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const sources = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(sources, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'nested-merkle-append-capacity.'));

try {
  const generated = join(scratch, 'compact');
  const source = join(sources, 'NestedMerkleAppendCapacity.compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const {
    CompactTypeBytes, CompactTypeField, ContractState, createCircuitContext,
    createConstructorContext, dummyContractAddress, leafHash,
  } = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const owner = new Uint8Array(32).fill(7);
  const selected = [owner, 1n];
  const neighbor = [owner, 2n];
  const missingOwner = [new Uint8Array(32).fill(8), 1n];
  const missingBucket = [owner, 3n];
  const leaves = [1n, 256n, 257n, 65535n];
  const neighborLeaf = 42n;
  const bytes32 = new CompactTypeBytes(32);
  const prehash = leaf => bytes32.fromValue(leafHash({
    alignment: CompactTypeField.alignment(),
    value: CompactTypeField.toValue(leaf),
  }).value);
  const contextFor = (state, entry) => createCircuitContext({
    circuitId: entry, contractAddress: dummyContractAddress(), coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  });
  const invoke = async (state, entry, path, ...args) =>
    contract.circuits[entry](contextFor(state, entry), ...path, ...args);
  const nextState = ({ context }) => context.callContext.currentQueryContext.state;
  const apply = async (...args) => nextState(await invoke(...args));
  const stateBytes = data => {
    const snapshot = new ContractState();
    snapshot.data = data;
    return Buffer.from(snapshot.serialize());
  };
  const snapshot = async (state, path) => {
    const tree = ledger(state).trees.lookup(path[0]).lookup(path[1]);
    const point = await invoke(state, 'fullStatus', path);
    assert.deepEqual(stateBytes(nextState(point)), stateBytes(state));
    return { cursor: tree.firstFree().toString(), root: tree.root().field.toString(), full: point.result };
  };

  let state = await apply(currentContractState.data, 'setup', selected);
  state = await apply(state, 'setup', neighbor);
  state = await apply(state, 'appendField', neighbor, neighborLeaf);
  const neighborBefore = await snapshot(state, neighbor);
  assert.equal(neighborBefore.cursor, '1');
  assert.equal(neighborBefore.full, false);
  const snapshots = [await snapshot(state, selected)];
  assert.deepEqual(snapshots[0], { cursor: '0', root: '0', full: false });

  for (const missing of [missingOwner, missingBucket]) {
    await assert.rejects(() => invoke(state, 'appendField', missing, leaves[0]));
    const beforeRejected = stateBytes(state);
    const submitted = contextFor(state, 'appendHash');
    await assert.rejects(async () => contract.circuits.appendHash(submitted, ...missing, prehash(leaves[0])),
      /tried to idx/);
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected);
    assert.deepEqual(stateBytes(state), beforeRejected);
    await assert.rejects(() => invoke(state, 'fullStatus', missing));
  }

  const beforeAppend = stateBytes(state);
  const typed = await apply(state, 'appendField', selected, leaves[0]);
  const prehashed = await apply(state, 'appendHash', selected, prehash(leaves[0]));
  const prehashedBytes = stateBytes(prehashed);
  assert.notDeepEqual(prehashedBytes, beforeAppend, 'accepted prehashed append must change ledger bytes');
  assert.deepEqual(stateBytes(typed), prehashedBytes, 'canonical prehash matches the typed append');
  assert.deepEqual(await snapshot(prehashed, neighbor), neighborBefore);
  state = typed;
  snapshots.push(await snapshot(state, selected));
  for (const leaf of leaves.slice(1)) {
    const beforeAppend = stateBytes(state);
    state = await apply(state, 'appendHash', selected, prehash(leaf));
    if (leaf === leaves.at(-1)) {
      assert.notDeepEqual(stateBytes(state), beforeAppend, 'fourth prehashed append must change the ledger encoding');
    }
    snapshots.push(await snapshot(state, selected));
    assert.deepEqual(await snapshot(state, neighbor), neighborBefore);
  }
  assert.deepEqual(snapshots.map(({ cursor, full }) => [cursor, full]),
    [['0', false], ['1', false], ['2', false], ['3', false], ['4', true]]);
  assert.equal(new Set(snapshots.map(({ root }) => root)).size, 5);
  for (const [entry, leaf] of [['appendField', 65536n], ['appendHash', prehash(65536n)]]) {
    const atCapacity = stateBytes(state);
    const rejectedContext = contextFor(state, entry);
    await assert.rejects(async () => contract.circuits[entry](rejectedContext, ...selected, leaf),
      /exceeded structure bounds/);
    assert.deepEqual(stateBytes(rejectedContext.callContext.currentQueryContext.state), atCapacity,
      `${entry} rejection changed the submitted query state`);
    assert.deepEqual(stateBytes(state), atCapacity, `${entry} rejection changed the predecessor state`);
  }
  assert.deepEqual(await snapshot(state, selected), snapshots[4]);
  assert.deepEqual(await snapshot(state, neighbor), neighborBefore);

  assert.deepEqual([...snapshots, neighborBefore].map(({ root }) => root), [
    '0',
    '35694116202192454536022596311527311726911393046632366691736512928127990181458',
    '3108064602250087932849685537609505610917619604654870607400867470586739912422',
    '15364540750842816357742733744505688053773037722965458235157269631160907165876',
    '13401371669803044480728744634507066985249665949658605691403592140862780746490',
    '10331939366271545237452004071260690939627982635227036793954054120018566678965',
  ]);
  console.log(JSON.stringify({
    compact: compilerVersion,
    runtime: runtimePackage.version,
    leaves: leaves.map(String),
    leafHashes: leaves.map(leaf => Buffer.from(prehash(leaf)).toString('hex')),
    snapshots,
    neighbor: { leaf: String(neighborLeaf), ...neighborBefore },
    typedAndPrehashedStatesEqual: true,
    missingOwnerRejected: true,
    missingBucketRejected: true,
    capacityRejected: true,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
