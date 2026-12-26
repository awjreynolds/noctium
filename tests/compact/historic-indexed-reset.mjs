import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/historic-indexed-reset.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1621');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-historic-indexed-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/HistoricIndexedReset.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const key = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(7);
  const sibling = new Uint8Array(32).fill(8);
  const hash = new Uint8Array(32).fill(1);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, key));
  let state = currentContractState.data;
  const invoke = (name, ...args) => contract.circuits[name](runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: state, privateState: null,
  }), ...args);
  const apply = async (name, ...args) => {
    state = (await invoke(name, ...args)).context.callContext.currentQueryContext.state;
  };
  const snapshot = (who) => {
    const tree = ledger(state).archives.lookup(who);
    return {
      root: tree.root().field.toString(),
      cursor: tree.firstFree().toString(),
      history: [...tree.history()].map(({ field }) => field.toString()).sort(),
    };
  };
  const stateBytes = () => {
    const contractState = new runtime.ContractState();
    contractState.data = state;
    return Buffer.from(contractState.serialize());
  };
  const inspect = async (who, root, full) => {
    assert.deepEqual((await invoke('inspect', who, { field: BigInt(root) })).result, [true, full]);
  };

  await apply('setup', owner);
  await apply('setup', sibling);
  await apply('seedSibling', sibling);
  const siblingBefore = snapshot(sibling);
  const initialBytes = stateBytes();
  const expectedSibling = {
    root: '28130625729914575041647056173685745844593451559868206617144826111893468892246',
    cursor: '1',
    history: ['0', '28130625729914575041647056173685745844593451559868206617144826111893468892246'],
  };
  assert.deepEqual(siblingBefore, expectedSibling);

  const steps = [
    ['sparseHash', [owner, 3n, hash],
      '10452680645904796123390721677728708388797954792558339208556227626794351905918'],
    ['overwrite', [owner, 3n, true],
      '37049034657631538534125023346234662007108901194743428177221019308589788329754'],
    ['defaultIndex', [owner, 3n],
      '31531746152641474672310551214440789247373272895024557126281554636265513890127'],
  ];
  const retained = ['0'];
  for (const [name, args, root] of steps) {
    await apply(name, ...args);
    retained.push(root);
    assert.deepEqual(snapshot(owner), { root, cursor: '4', history: [...retained].sort() });
    assert.deepEqual(snapshot(sibling), siblingBefore);
    for (const oldRoot of retained) await inspect(owner, oldRoot, true);
  }

  const beforeInvalid = stateBytes();
  await assert.rejects(async () => invoke('sparseHash', owner, 4n, hash));
  assert.deepEqual(stateBytes(), beforeInvalid);
  assert.deepEqual(snapshot(sibling), siblingBefore);

  await apply('fullReset', owner);
  assert.deepEqual(snapshot(owner), { root: '0', cursor: '0', history: ['0'] });
  assert.deepEqual(snapshot(sibling), siblingBefore);
  assert.deepEqual(stateBytes(), initialBytes);
  await inspect(owner, '0', false);
  assert.deepEqual((await invoke('inspect', owner, { field: BigInt(retained.at(-1)) })).result,
    [false, false]);
  console.log(JSON.stringify({ steps: steps.map(([name, , root]) => ({ name, root })),
    sibling: siblingBefore, reset: snapshot(owner) }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
