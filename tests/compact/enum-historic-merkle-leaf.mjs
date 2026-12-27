import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/enum-historic-merkle-leaf.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
assert.equal(execFileSync(compactc, ['--language-version'], { encoding: 'utf8' }).trim(), '0.30.0');
assert.equal(execFileSync(compactc, ['--runtime-version'], { encoding: 'utf8' }).trim(), '0.23.0');

const runtimeDirectory = resolve(runtimeArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'enum-historic-merkle-leaf-'));

try {
  const generated = join(scratch, 'compact');
  const source = join(projectRoot, 'tests/compact/EnumHistoricMerkleLeaf.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, walletKey));
  let state = currentContractState.data;

  const stateBytes = (queryState) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = queryState;
    return Buffer.from(snapshot.serialize());
  };
  const contextFor = (entrypoint) => runtime.createCircuitContext({
    circuitId: entrypoint,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: walletKey,
    contractState: state,
    privateState: null,
  });
  const invoke = async (entrypoint, ...args) => {
    const call = await contract.circuits[entrypoint](contextFor(entrypoint), ...args);
    state = call.context.callContext.currentQueryContext.state;
    return call.result;
  };
  const snapshot = () => {
    const tree = ledger(state).history;
    return {
      root: tree.root().field.toString(),
      firstFree: tree.firstFree().toString(),
      history: [...tree.history()].map(({ field }) => field.toString()).sort(),
    };
  };
  const hasRoot = async (root) => {
    const predecessor = state;
    const before = stateBytes(predecessor);
    const present = await invoke('checkRoot', { field: BigInt(root) });
    assert.deepEqual(stateBytes(predecessor), before, 'checkRoot changed the predecessor state');
    assert.deepEqual(stateBytes(state), before, 'checkRoot returned different ledger bytes');
    return present;
  };

  const initial = snapshot();
  assert.deepEqual(initial, { root: '0', firstFree: '0', history: ['0'] });
  assert.equal(await hasRoot(initial.root), true);

  const beforeFirstAppend = stateBytes(state);
  await invoke('appendLeaf', 0);
  assert.notDeepEqual(stateBytes(state), beforeFirstAppend, 'first append must change ledger bytes');
  const afterFirst = snapshot();
  assert.equal(afterFirst.firstFree, '1');
  assert.notEqual(afterFirst.root, initial.root);
  assert.deepEqual(afterFirst.history, ['0', afterFirst.root].sort());
  assert.equal(await hasRoot(initial.root), true);
  assert.equal(await hasRoot(afterFirst.root), true);

  const beforeSecondAppend = stateBytes(state);
  await invoke('appendLeaf', 1);
  assert.notDeepEqual(stateBytes(state), beforeSecondAppend, 'second append must change ledger bytes');
  const afterSecond = snapshot();
  assert.equal(afterSecond.firstFree, '2');
  assert.notEqual(afterSecond.root, afterFirst.root);
  assert.deepEqual(afterSecond.history, ['0', afterFirst.root, afterSecond.root].sort());
  const initialRootAfterSecondAppend = await hasRoot(initial.root);
  const firstRootAfterSecondAppend = await hasRoot(afterFirst.root);
  const currentRootAfterSecondAppend = await hasRoot(afterSecond.root);
  assert.equal(initialRootAfterSecondAppend, true);
  assert.equal(firstRootAfterSecondAppend, true);
  assert.equal(currentRootAfterSecondAppend, true);

  const unrelatedRoot = '123456789';
  assert.equal(await hasRoot(unrelatedRoot), false);

  for (const ordinal of [-1, 2]) {
    const beforeRejectedAppend = stateBytes(state);
    const submitted = contextFor('appendLeaf');
    const diagnostic = new RegExp(
      `^type error: appendLeaf argument 1 .*expected value of type Enum<Leaf, First, Second> but received ${ordinal}$`,
    );
    await assert.rejects(async () => contract.circuits.appendLeaf(submitted, ordinal), { message: diagnostic });
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejectedAppend,
      `ordinal ${ordinal} changed the submitted query state`);
    assert.deepEqual(stateBytes(state), beforeRejectedAppend, `ordinal ${ordinal} changed the predecessor state`);
    assert.deepEqual(snapshot(), afterSecond);
  }

  assert.deepEqual([afterFirst.root, afterSecond.root], [
    '52338727732638548006345953549845904366783121056964119166615544019424479756183',
    '15831237040453927935864996955634063830107168333773309502281365794546414537437',
  ]);
  console.log(JSON.stringify({
    fixture: 'EnumHistoricMerkleLeaf',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    enum: { name: 'Leaf', members: ['First', 'Second'], ordinals: [0, 1] },
    initial,
    afterFirst,
    afterSecond,
    membership: {
      initialRootAfterSecondAppend,
      firstRootAfterSecondAppend,
      currentRootAfterSecondAppend,
      unrelatedRoot: { root: unrelatedRoot, present: false },
    },
    rejectedOrdinal: 2,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
