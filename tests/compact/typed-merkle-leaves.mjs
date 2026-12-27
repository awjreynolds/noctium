import assert from 'node:assert/strict';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [generatedDirectory] = process.argv.slice(2);
const runtimeDirectory = process.env.NOCTIUM_COMPACT_RUNTIME_DIR;
assert.ok(generatedDirectory && runtimeDirectory, 'pass the generated directory and set NOCTIUM_COMPACT_RUNTIME_DIR');
const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
  pathToFileURL(resolve(runtimeDirectory, 'dist/index.js')).href,
);
const { Contract, ledger } = await import(
  pathToFileURL(resolve(generatedDirectory, 'contract/index.js')).href,
);

const contract = new Contract({});
const OUT_OF_BOUNDS = { name: 'CompactError', message: 'Error: exceeded structure bounds' };
const walletKey = '00'.repeat(32);
const owner = new Uint8Array(32).fill(7);
const defaultOwner = new Uint8Array(32).fill(8);
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
let state = currentContractState.data;

const invoke = async (entrypoint, ...args) => {
  const context = createCircuitContext({
    circuitId: entrypoint,
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const call = await contract.circuits[entrypoint](context, ...args);
  state = call.context.callContext.currentQueryContext.state;
  return call.result;
};

const ordinarySnapshot = () => {
  const tree = ledger(state).ordinary;
  return { root: tree.root().field.toString(), firstFree: tree.firstFree().toString() };
};
const archiveSnapshot = (address = owner) => {
  const tree = ledger(state).archives.lookup(address);
  return {
    root: tree.root().field.toString(),
    firstFree: tree.firstFree().toString(),
    history: [...tree.history()].map(({ field }) => field.toString()).sort(),
  };
};

const historyRootSnapshot = () => {
  const tree = ledger(state).historyRoot;
  return {
    root: tree.root().field.toString(),
    firstFree: tree.firstFree().toString(),
    history: [...tree.history()].map(({ field }) => field.toString()).sort(),
  };
};

const ordinary = [];
assert.deepEqual(ordinarySnapshot(), { root: '0', firstFree: '0' });
await invoke('appendOrdinary', true);
ordinary.push(ordinarySnapshot());
await invoke('writeOrdinary', 3n, true);
ordinary.push(ordinarySnapshot());
await invoke('defaultOrdinary', 0n);
ordinary.push(ordinarySnapshot());
const defaultedOrdinary = ledger(state).ordinary;
const falsePath = defaultedOrdinary.pathForLeaf(0n, false);
const truePath = defaultedOrdinary.pathForLeaf(0n, true);
assert.equal(falsePath.leaf, false);
assert.equal(truePath.leaf, true);
assert.deepEqual(truePath.path, falsePath.path);
const snapshotRoot = (await invoke('boolPathRoot', falsePath)).field.toString();
const candidateRoot = (await invoke('boolPathRoot', truePath)).field.toString();
const ordinaryDefaultPath = {
  snapshotRoot,
  candidateRoot,
  steps: falsePath.path.map(({ sibling, goes_left }) => ({
    sibling: sibling.field.toString(), goesLeft: goes_left,
  })),
};
assert.equal(snapshotRoot,
  '16246533595274911424894714064505090489952840905827103507406487792312255667120');
assert.equal(candidateRoot,
  '17043442761246653451561963191561449650744055284151181557094286140959269003621');
assert.deepEqual(ordinaryDefaultPath.steps, [
  { sibling: '0', goesLeft: true },
  { sibling: '16269725032600942909660038356041045750696080929036521903437319435369768500842', goesLeft: true },
]);
assert.throws(() => defaultedOrdinary.pathForLeaf(4n, false));
await assert.rejects(async () => invoke('writeOrdinary', 4n, true), OUT_OF_BOUNDS);
assert.deepEqual(ordinarySnapshot(), ordinary[2]);
const leafHash = new Uint8Array(32).fill(1);
await invoke('hashOrdinary', 1n, leafHash);
const hashedOrdinary = ordinarySnapshot();
assert.equal(hashedOrdinary.firstFree, '4');
for (const index of [4n, 2n ** 64n - 1n]) {
  await assert.rejects(async () => invoke('hashOrdinary', index, leafHash), OUT_OF_BOUNDS);
  await assert.rejects(async () => invoke('defaultOrdinary', index), OUT_OF_BOUNDS);
}
await assert.rejects(async () => invoke('appendOrdinary', true), OUT_OF_BOUNDS);
assert.deepEqual(ordinarySnapshot(), hashedOrdinary);
await invoke('writeOrdinary', 3n, false);
const replacedOrdinary = ordinarySnapshot();
assert.equal(replacedOrdinary.firstFree, '4');
assert.notEqual(replacedOrdinary.root, hashedOrdinary.root);

const archives = [];
await invoke('insertDefaultArchive', owner);
const mapDefaultArchive = archiveSnapshot();
const mapDefaultHasZeroRoot = await invoke('archiveHasRoot', owner, { field: 0n });
assert.deepEqual(mapDefaultArchive, { root: '0', firstFree: '0', history: [] });
assert.equal(mapDefaultHasZeroRoot, false);
await invoke('setupArchive', owner);
const resetArchive = archiveSnapshot();
const resetArchiveHasZeroRoot = await invoke('archiveHasRoot', owner, { field: 0n });
assert.deepEqual(resetArchive.history, ['0']);
assert.equal(resetArchiveHasZeroRoot, true);

const rootHistoryInitial = historyRootSnapshot();
const rootHistoryHasZeroInitially = await invoke('rootHasRoot', { field: 0n });
await invoke('appendRootHistory', true);
const rootHistoryAfterAppend = historyRootSnapshot();
await invoke('resetHistoryRoot');
const rootHistoryAfterReset = historyRootSnapshot();
const rootHistoryHasZeroAfterReset = await invoke('rootHasRoot', { field: 0n });
assert.deepEqual(rootHistoryInitial.history, ['0']);
assert.deepEqual(rootHistoryAfterReset.history, ['0']);
assert.equal(rootHistoryHasZeroInitially, true);
assert.equal(rootHistoryHasZeroAfterReset, true);

await invoke('appendArchive', owner, true);
archives.push(archiveSnapshot());
await invoke('writeArchive', owner, 3n, true);
archives.push(archiveSnapshot());
await invoke('defaultArchive', owner, 0n);
archives.push(archiveSnapshot());
await assert.rejects(async () => invoke('writeArchive', owner, 4n, true), OUT_OF_BOUNDS);
await assert.rejects(async () => invoke('defaultArchive', owner, 4n), OUT_OF_BOUNDS);
assert.deepEqual(archiveSnapshot(), archives[2]);
await invoke('writeArchive', owner, 3n, false);
const replacedArchive = archiveSnapshot();
assert.equal(replacedArchive.firstFree, '4');
assert.deepEqual(replacedArchive.history, [...archives[2].history, replacedArchive.root].sort());

await invoke('insertDefaultArchive', defaultOwner);
const defaultOnly = archiveSnapshot(defaultOwner);
assert.deepEqual(defaultOnly, { root: '0', firstFree: '0', history: [] });
assert.equal(await invoke('archiveHasRoot', defaultOwner, { field: 0n }), false);

await invoke('appendArchive', defaultOwner, true);
const appendFromDefault = archiveSnapshot(defaultOwner);
assert.equal(appendFromDefault.firstFree, '1');
assert.deepEqual(appendFromDefault.history, [appendFromDefault.root]);
assert.notEqual(appendFromDefault.root, '0');
assert.equal(await invoke('archiveHasRoot', defaultOwner, { field: 0n }), false);

await invoke('insertDefaultArchive', defaultOwner);
const replacedByDefault = archiveSnapshot(defaultOwner);
assert.deepEqual(replacedByDefault, { root: '0', firstFree: '0', history: [] });
assert.equal(await invoke('archiveHasRoot', defaultOwner, { field: 0n }), false);
assert.equal(
  await invoke('archiveHasRoot', defaultOwner, { field: BigInt(appendFromDefault.root) }),
  false,
);

await invoke('resetArchive', defaultOwner);
const resetAfterReplacement = archiveSnapshot(defaultOwner);
assert.deepEqual(resetAfterReplacement, { root: '0', firstFree: '0', history: ['0'] });
assert.equal(await invoke('archiveHasRoot', defaultOwner, { field: 0n }), true);

assert.deepEqual(ordinary.map(({ firstFree }) => firstFree), ['1', '4', '4']);
assert.deepEqual(archives.map(({ root, firstFree }) => ({ root, firstFree })), ordinary);
assert.deepEqual(archives.map(({ history }, index) => history), archives.map((_, index) =>
  ['0', ...archives.slice(0, index + 1).map(({ root }) => root)].sort()));

console.log(JSON.stringify({
  ordinary,
  hashedOrdinary,
  replacedOrdinary,
  ordinaryDefaultPath,
  archives,
  replacedArchive,
  historySemantics: {
    mapDefaultArchive,
    mapDefaultHasZeroRoot,
    resetArchive,
    resetArchiveHasZeroRoot,
    rootHistoryInitial,
    rootHistoryHasZeroInitially,
    rootHistoryAfterAppend,
    rootHistoryAfterReset,
    rootHistoryHasZeroAfterReset,
    appendFromDefault,
    replacedByDefault,
    resetAfterReplacement,
  },
}));
