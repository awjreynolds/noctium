import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/historic-merkle-capacity-32.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/HistoricMerkleCapacity32.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'historic-merkle-capacity-32-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: root, encoding: 'utf8',
  });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = initial.currentContractState.data;
  const contextFor = (entry, predecessor) => runtime.createCircuitContext({
    circuitId: entry,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: predecessor,
    privateState: null,
  });
  const invoke = async (entry, ...args) => contract.circuits[entry](contextFor(entry, state), ...args);
  const snapshot = () => ({
    root: ledger(state).claims.root().field.toString(),
    firstFree: ledger(state).claims.firstFree().toString(),
    full: ledger(state).claims.firstFree() === (1n << 32n),
    history: [...ledger(state).claims.history()].map(digest => digest.field.toString()).sort(),
    stateSha256: createHash('sha256').update(state.toString()).digest('hex'),
  });
  const stateBytes = (data) => {
    const contractState = new runtime.ContractState();
    contractState.data = data;
    return Buffer.from(contractState.serialize());
  };
  const checkRoot = async (rootField, expected) => {
    const before = stateBytes(state);
    const call = await invoke('checkRoot', {field: BigInt(rootField)});
    assert.equal(call.result, expected);
    assert.deepEqual(stateBytes(call.context.callContext.currentQueryContext.state), before,
      'root probe changed the returned query state');
    assert.deepEqual(stateBytes(state), before, 'root probe changed the predecessor state');
  };

  const before = snapshot();
  assert.equal(before.root, '0');
  assert.equal(before.firstFree, '0');
  assert.deepEqual(before.history, ['0']);
  assert.equal(before.stateSha256, '9cfa79c41f4d387206611e6ccd0dc87040bbedc18327d48a2e5a56f118a31734');
  assert.equal((await invoke('fullStatus')).result, false);
  const capacity = 1n << 32n;
  const firstHash = new Uint8Array(32).fill(7);
  const replacementHash = new Uint8Array(32).fill(9);

  const firstCall = await invoke('writeHashIndex', capacity - 1n, firstHash);
  assert.equal(firstCall.result, true);
  state = firstCall.context.callContext.currentQueryContext.state;
  const first = snapshot();
  assert.equal(first.root, '19077718745605806572905452015122295515188945295115612528740143227908455995381');
  assert.equal(first.firstFree, capacity.toString());
  assert.equal(first.full, true);
  assert.deepEqual(first.history, ['0', first.root]);
  assert.equal(first.stateSha256, '438e9cbf128f60ec76e0ce2539d4becc8afc3e74926f88cbce0bf3a4150de880');
  assert.equal((await invoke('fullStatus')).result, true);
  await checkRoot(first.root, true);

  const beforeReplacement = stateBytes(state);
  const secondCall = await invoke('writeHashIndex', capacity - 1n, replacementHash);
  assert.equal(secondCall.result, true);
  state = secondCall.context.callContext.currentQueryContext.state;
  assert.notDeepEqual(stateBytes(state), beforeReplacement, 'leaf replacement must change the ledger encoding');
  const replacement = snapshot();
  assert.equal(replacement.root, '22174383597535431107094911161420349685232379322192533895252496450637060229853');
  assert.equal(replacement.firstFree, capacity.toString());
  assert.equal(replacement.full, true);
  assert.notEqual(replacement.root, first.root);
  assert.equal((await invoke('fullStatus')).result, true);
  await checkRoot(first.root, true);
  await checkRoot(replacement.root, true);
  assert.ok(replacement.history.includes(first.root));
  assert.ok(replacement.history.includes(replacement.root));
  assert.deepEqual(replacement.history, ['0', first.root, replacement.root]);
  assert.equal(replacement.stateSha256, '95b5da90f6d308dc9180f8268b0c5fee0a42134665d808373db485f3665eaca9');
  const absentRoot = '1';
  assert.ok(!replacement.history.includes(absentRoot), 'negative probe digest must be absent from history');
  await checkRoot(absentRoot, false);

  const beforeInvalid = snapshot();
  const predecessor = state;
  const beforeInvalidBytes = stateBytes(predecessor);
  const submitted = contextFor('writeHashIndex', predecessor);
  await assert.rejects(async () => contract.circuits.writeHashIndex(submitted, capacity, firstHash),
    /exceeded structure bounds/);
  assert.deepEqual(stateBytes(predecessor), beforeInvalidBytes, 'rejected write changed the predecessor ledger');
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeInvalidBytes,
    'rejected write changed the submitted ledger');
  assert.deepEqual(snapshot(), beforeInvalid);

  console.log(JSON.stringify({
    fixture: 'HistoricMerkleCapacity32',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    inputs: {firstHash: Array.from(firstHash), replacementHash: Array.from(replacementHash)},
    before, first, replacement,
    rejectedIndex: capacity.toString(),
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
