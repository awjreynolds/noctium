import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/guarded-nested-history.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1619');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-guarded-history-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/GuardedNestedHistory.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const key = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(7);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, key));
  let state = currentContractState.data;
  const invoke = (name, ...args) => contract.circuits[name](runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: state, privateState: null,
  }), ...args);
  const apply = async (name, ...args) => {
    state = (await invoke(name, ...args)).context.callContext.currentQueryContext.state;
  };
  const snapshot = (bucket) => {
    const tree = ledger(state).archives.lookup(owner).lookup(bucket);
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
  const inspect = async (bucket, digest, enabled, expected) => {
    assert.equal((await invoke('inspect', owner, bucket, { field: BigInt(digest) }, enabled)).result,
      expected);
  };

  await apply('setup', owner, 1n);
  await apply('setup', owner, 2n);
  for (const [bucket, leaf] of [[1n, 1n], [1n, 2n], [2n, 3n], [2n, 4n]]) {
    await apply('append', owner, bucket, leaf);
  }
  const older = '35694116202192454536022596311527311726911393046632366691736512928127990181458';
  const current = '43255733095889618944899004626731089536968130961663576341034568413599165973978';
  const siblingOlder = '41830261633013520496114566649937662965097454842589595769535814924226835009754';
  const siblingCurrent = '41401761279269228839014711970817765271911967275992629490414869813010685877305';
  const selectedBefore = { root: current, cursor: '2', history: ['0', older, current].sort() };
  const siblingBefore = { root: siblingCurrent, cursor: '2',
    history: ['0', siblingOlder, siblingCurrent].sort() };
  assert.deepEqual(snapshot(1n), selectedBefore);
  assert.deepEqual(snapshot(2n), siblingBefore);
  for (const root of [older, current]) await inspect(1n, root, true, true);
  for (const root of [siblingOlder, siblingCurrent]) await inspect(2n, root, true, true);

  const beforeInactive = stateBytes();
  await apply('guardedClear', owner, 1n, false);
  await apply('guardedClear', owner, 3n, false);
  await inspect(3n, '0', false, false);
  assert.deepEqual(stateBytes(), beforeInactive);
  assert.deepEqual(snapshot(1n), selectedBefore);
  assert.deepEqual(snapshot(2n), siblingBefore);

  await apply('guardedClear', owner, 1n, true);
  assert.deepEqual(snapshot(1n), { root: current, cursor: '2', history: [current] });
  assert.deepEqual(snapshot(2n), siblingBefore);
  await inspect(1n, older, true, false);
  await inspect(1n, current, true, true);
  for (const root of [siblingOlder, siblingCurrent]) await inspect(2n, root, true, true);
  const beforeInvalid = stateBytes();
  await assert.rejects(async () => invoke('guardedClear', owner, 3n, true));
  await assert.rejects(async () => invoke('inspect', owner, 3n, { field: 0n }, true));
  assert.deepEqual(stateBytes(), beforeInvalid);
  console.log(JSON.stringify({ selectedBefore, selectedAfter: snapshot(1n), sibling: snapshot(2n) }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
