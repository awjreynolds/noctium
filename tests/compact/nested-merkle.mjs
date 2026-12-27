import assert from 'node:assert/strict';
import {
  ContractState, createCircuitContext, createConstructorContext, dummyContractAddress,
} from '@midnightntwrk/compact-runtime-v2';
import { Contract, ledger } from './compact/contract/index.js';

const contract = new Contract({});
const walletKey = '00'.repeat(32);
const { currentContractState } = await contract.initialState(createConstructorContext(null, walletKey));
let state = currentContractState.data;
const owner = (byte) => new Uint8Array(32).fill(byte);
const contextFor = (entrypoint, predecessor) => createCircuitContext({
  circuitId: entrypoint, contractAddress: dummyContractAddress(),
  coinPublicKeyOrZswapState: walletKey, contractState: predecessor, privateState: null,
});
const invoke = (entrypoint, ...args) => contract.circuits[entrypoint](contextFor(entrypoint, state), ...args);
const stateBytes = data => {
  const serialized = new ContractState();
  serialized.data = data;
  return Buffer.from(serialized.serialize());
};
const apply = async (entrypoint, ...args) => {
  state = (await invoke(entrypoint, ...args)).context.callContext.currentQueryContext.state;
};
const check = async (path, field, expected) => {
  assert.deepEqual((await invoke('readTrees', ...path, {field})).result, expected);
};
const pathSnapshot = (path) => path === undefined ? null : ({
  leaf: path.leaf.toString(),
  path: path.path.map(({sibling, goes_left}) => ({
    sibling: sibling.field.toString(), goes_left,
  })),
});
const pathDigest = async (path) => (await invoke('digestFromPath', path)).result;
const sortedHistory = (tree) => [...tree.history()].map(({field}) => field)
  .sort((left, right) => left < right ? -1 : left > right ? 1 : 0).map(String);
const snapshot = ([address, bucket]) => {
  const view = ledger(state);
  const ordinary = view.ordinary.lookup(address).lookup(bucket);
  const archives = view.archives.lookup(address).lookup(bucket);
  return {
    ordinary: {
      firstFree: ordinary.firstFree().toString(),
      root: ordinary.root().field.toString(),
      fieldZeroPath: pathSnapshot(ordinary.findPathForLeaf(0n)),
    },
    archives: {
      firstFree: archives.firstFree().toString(),
      root: archives.root().field.toString(),
      fieldOnePath: pathSnapshot(archives.findPathForLeaf(1n)),
      history: sortedHistory(archives),
    },
  };
};

const a = [owner(7), 1n];
const sibling = [owner(7), 2n];
const other = [owner(8), 1n];
const emptyProbe = [owner(9), 9n];
await assert.rejects(async () => invoke('readTrees', ...a, {field: 0n}));
await assert.rejects(async () => invoke('resetTrees', ...a));
await apply('setup', ...emptyProbe);
assert.equal(ledger(state).archives.lookup(emptyProbe[0]).lookup(emptyProbe[1]).findPathForLeaf(1n), undefined);

await apply('setupAndAppend', ...a, owner(1), 1n);
const afterAppend = snapshot(a);
for (const path of [sibling, other]) await apply('setup', ...path);
assert.deepEqual(snapshot(a), afterAppend);
await apply('append', ...sibling, owner(2), 256n);
await apply('append', ...other, owner(4), 257n);
const siblings = [snapshot(sibling), snapshot(other)];

const archivesTree = () => ledger(state).archives.lookup(a[0]).lookup(a[1]);
const archivesPath = archivesTree().findPathForLeaf(1n);
assert.ok(archivesPath);
assert.deepEqual(archivesPath, archivesTree().pathForLeaf(0n, 1n));
assert.equal(await pathDigest(archivesPath), BigInt(afterAppend.archives.root));
assert.equal(archivesTree().findPathForLeaf(999n), undefined);
const wrongArchivesPath = archivesTree().pathForLeaf(0n, 999n);
const wrongArchivesRoot = await pathDigest(wrongArchivesPath);
assert.notEqual(wrongArchivesRoot, BigInt(afterAppend.archives.root));

const beforeIndexed = stateBytes(state);
await apply('setIndex', ...a, owner(3), 0n, 3n);
assert.notDeepEqual(stateBytes(state), beforeIndexed, 'the accepted indexed update must change the ledger');
const afterIndexed = snapshot(a);
assert.deepEqual([afterIndexed.ordinary.firstFree, afterIndexed.archives.firstFree], ['3', '4']);
await check(a, BigInt(afterAppend.archives.root), [false, true, false, true]);
await check(a, BigInt(afterIndexed.ordinary.root), [true, false, false, true]);
const predecessor = state;
const beforeRejected = stateBytes(predecessor);
const submitted = contextFor('setIndex', predecessor);
await assert.rejects(async () => contract.circuits.setIndex(submitted, ...a, owner(4), 1n, 4n),
  /exceeded structure bounds/);
assert.deepEqual(stateBytes(predecessor), beforeRejected, 'the rejected update changed the predecessor ledger');
assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected,
  'the rejected update changed the submitted ledger');
assert.deepEqual(snapshot(a), afterIndexed);
assert.deepEqual([snapshot(sibling), snapshot(other)], siblings);

const ordinaryTree = () => ledger(state).ordinary.lookup(a[0]).lookup(a[1]);
const ordinaryPath = ordinaryTree().findPathForLeaf(0n);
assert.ok(ordinaryPath);
assert.deepEqual(ordinaryPath, ordinaryTree().pathForLeaf(2n, 0n));
assert.equal(await pathDigest(ordinaryPath), BigInt(afterIndexed.ordinary.root));
assert.equal(ordinaryTree().findPathForLeaf(999n), undefined);
const wrongOrdinaryPath = ordinaryTree().pathForLeaf(2n, 999n);
const wrongOrdinaryRoot = await pathDigest(wrongOrdinaryPath);
assert.notEqual(wrongOrdinaryRoot, BigInt(afterIndexed.ordinary.root));
const archiveAtIndex = archivesTree().pathForLeaf(0n, 999n);
const archiveCandidateRoot = await pathDigest(archiveAtIndex);
const ordinaryAtCursor = ordinaryTree().pathForLeaf(3n, 777n);
const indexedCursorRoot = await pathDigest(ordinaryAtCursor);

await apply('setIndex', ...a, owner(5), 256n, 3n);
const afterReplacement = snapshot(a);
assert.deepEqual([afterReplacement.ordinary.firstFree, afterReplacement.archives.firstFree], ['3', '4']);
assert.notEqual(afterReplacement.archives.root, afterIndexed.archives.root);
await check(a, BigInt(afterIndexed.archives.root), [false, true, false, true]);

await apply('clear', ...a);
const afterClear = snapshot(a);
assert.deepEqual(afterClear.ordinary, afterReplacement.ordinary);
assert.equal(afterClear.archives.root, afterReplacement.archives.root);
assert.equal(afterClear.archives.firstFree, afterReplacement.archives.firstFree);
assert.deepEqual(afterClear.archives.history, [afterReplacement.archives.root]);
await check(a, BigInt(afterAppend.archives.root), [false, false, false, true]);
await check(a, BigInt(afterReplacement.archives.root), [false, true, false, true]);
assert.deepEqual([snapshot(sibling), snapshot(other)], siblings);
await check(sibling, 0n, [false, true, false, false]);

await apply('resetTrees', ...a);
const afterReset = snapshot(a);
assert.deepEqual(afterReset.ordinary, {
  firstFree: '0', root: '0', fieldZeroPath: null,
});
assert.deepEqual(afterReset.archives, {
  firstFree: '0', root: '0', fieldOnePath: null, history: ['0'],
});
await check(a, 0n, [true, true, false, false]);
assert.deepEqual([snapshot(sibling), snapshot(other)], siblings);

const resetOrdinary = () => ledger(state).ordinary.lookup(a[0]).lookup(a[1]);
assert.throws(() => resetOrdinary().pathForLeaf(0n, 777n));
await apply('setIndex', ...a, owner(3), 0n, 3n);
assert.equal(resetOrdinary().firstFree(), 3n);
assert.throws(() => resetOrdinary().pathForLeaf(1n, 777n));
assert.equal(resetOrdinary().pathForLeaf(2n, 777n).leaf, 777n);
const atCursor = resetOrdinary().pathForLeaf(3n, 777n);
assert.equal(atCursor.leaf, 777n);
assert.throws(() => resetOrdinary().pathForLeaf(4n, 777n));
const paths = {
  wrongArchives: {root: wrongArchivesRoot.toString(), path: pathSnapshot(wrongArchivesPath)},
  wrongOrdinary: {root: wrongOrdinaryRoot.toString(), path: pathSnapshot(wrongOrdinaryPath)},
  archiveAfterIndex: {root: archiveCandidateRoot.toString(), path: pathSnapshot(archiveAtIndex)},
  cursorAfterIndex: {root: indexedCursorRoot.toString(), path: pathSnapshot(ordinaryAtCursor)},
  atCursor: {root: (await pathDigest(atCursor)).toString(), path: pathSnapshot(atCursor)},
};
assert.deepEqual([afterAppend, afterIndexed, afterReplacement, afterClear, afterReset, ...siblings]
  .flatMap(({ ordinary, archives }) => [ordinary.root, archives.root]).concat(Object.values(paths).map(({ root }) => root)), [
  '17029979906787068148615464077443109129720490673751283300379954364685288014954',
  '35694116202192454536022596311527311726911393046632366691736512928127990181458',
  '24384193648268865082143763383430680137169643988677567459801776720386725274219',
  '28177993292845671258227895926917860147375346170730846347234185481881467288296',
  '26990056723722507304411228356670923454980478117046661243568979107406641904749',
  '29036963130611229309623637016472689056242148956693383472438437097059567070516',
  '26990056723722507304411228356670923454980478117046661243568979107406641904749',
  '29036963130611229309623637016472689056242148956693383472438437097059567070516',
  '0',
  '0',
  '22477579021406470321633758443894956275623180013613933534083929888461845831740',
  '27561187234109207200095289946456509892840671761929830094441566856715557361563',
  '28178938496244886410376975803826382899218747863716017124306784810958842652231',
  '47982351852209197876883110555592023631700120609417495716844879127371208218427',
  '10165578474629577694270643358274804388549543861202569409667539865302592805977',
  '10296121656604956664794135251423149705089531830531534764270364168513922163116',
  '16280196853999604315943632376308786576597348417781226905764274764903286704971',
  '35385881896919654727748289961498738103298950063057740844106476655315710292372',
  '8439641340004432523917992605994489062337430967225640134121931537057865732017',
]);
console.log(JSON.stringify({afterAppend, afterIndexed, afterReplacement, afterClear, afterReset, siblings, paths}));
