import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/historic-bytes-append.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments/1617');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'compact-historic-bytes-'));

try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(projectRoot, 'tests/compact/HistoricBytesAppend.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const key = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, key));
  let state = currentContractState.data;
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: key, contractState: state, privateState: null,
  });
  const invoke = (name, ...args) => contract.circuits[name](contextFor(name), ...args);
  const apply = async (name, ...args) => {
    state = (await invoke(name, ...args)).context.callContext.currentQueryContext.state;
  };
  const snapshot = () => ({
    root: ledger(state).claims.root().field.toString(),
    cursor: ledger(state).claims.firstFree().toString(),
    history: [...ledger(state).claims.history()].map(({ field }) => field.toString()).sort(),
  });
  const stateBytes = data => {
    const contractState = new runtime.ContractState();
    contractState.data = data;
    return Buffer.from(contractState.serialize());
  };
  const fullness = async (expected) => {
    assert.equal((await invoke('fullness')).result, expected);
  };

  assert.deepEqual(snapshot(), { root: '0', cursor: '0', history: ['0'] });
  await fullness(false);
  const steps = [
    ['appendTyped', [new Uint8Array([1, 2, 3, 4])],
      '32121849224502573120456996613973845860299411674212731692234388880461037453934'],
    ['appendHash', [new Uint8Array(32).fill(1)],
      '5239557583621083361313474542848221206948705065650197455676438161239631743317'],
    ['appendHash', [new Uint8Array(32).fill(2)],
      '18801120977653588167933052140344483269179034014971607970594050671411536968834'],
    ['appendHash', [new Uint8Array(32).fill(3)],
      '42904483007832945886679338389503530522924842737330983631039678751639062592244'],
  ];
  const retained = ['0'];
  for (const [index, [name, args, root]] of steps.entries()) {
    const beforeAppend = stateBytes(state);
    await apply(name, ...args);
    assert.notDeepEqual(stateBytes(state), beforeAppend, 'accepted append must change ledger bytes');
    retained.push(root);
    assert.deepEqual(snapshot(), {
      root, cursor: String(index + 1), history: [...retained].sort(),
    });
    await fullness(index === 3);
    for (const oldRoot of retained) {
      assert.equal((await invoke('inspect', { field: BigInt(oldRoot) })).result, true);
    }
  }

  const fullBytes = stateBytes(state);
  for (const [name, value] of [
    ['appendTyped', new Uint8Array([5, 6, 7, 8])],
    ['appendHash', new Uint8Array(32).fill(4)],
  ]) {
    const submitted = contextFor(name);
    await assert.rejects(async () => contract.circuits[name](submitted, value));
    assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), fullBytes);
    assert.deepEqual(stateBytes(state), fullBytes);
  }
  console.log(JSON.stringify(steps.map(([name, , root], index) => ({
    name, root, cursor: index + 1, full: index === 3,
  }))));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
