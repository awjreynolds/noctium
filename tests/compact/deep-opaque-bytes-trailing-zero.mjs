import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/deep-opaque-bytes-trailing-zero.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const sourceDirectory = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(sourceDirectory, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'deep-opaque-bytes-trailing-zero.'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(sourceDirectory, 'DeepOpaqueBytesList.compact'), generated],
    { stdio: 'inherit' });
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } =
    await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(0x61);
  const selected = new Uint8Array(32).fill(0x62);
  const sibling = new Uint8Array(32).fill(0x63);
  const original = Uint8Array.of(65, 0, 66);
  const siblingValue = Uint8Array.of(128, 0, 254);
  const invalid = Uint8Array.of(65, 0);
  const retry = Uint8Array.of(65, 0, 67);
  const address = dummyContractAddress();
  const invoke = (state, entrypoint, ...args) => contract.circuits[entrypoint](createCircuitContext({
    circuitId: entrypoint,
    contractAddress: address,
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  }), ...args);
  const nextState = ({ context }) => context.callContext.currentQueryContext.state;
  const snapshot = state => JSON.stringify(state.state.encode());
  const observe = async state => {
    const result = {};
    for (const [name, group] of [['selected', selected], ['sibling', sibling]]) {
      const head = (await invoke(state, 'inspect', owner, group)).result;
      const list = ledger(state).payloads.lookup(owner).lookup(group);
      result[name] = { is_some: head.is_some, value: [...head.value], items: [...list].map(x => [...x]) };
    }
    return result;
  };

  let state = (await contract.initialState(createConstructorContext(null, wallet))).currentContractState.data;
  state = nextState(await invoke(state, 'clear', owner, selected));
  state = nextState(await invoke(state, 'clear', owner, sibling));
  state = nextState(await invoke(state, 'push', owner, sibling, siblingValue));
  state = nextState(await invoke(state, 'push', owner, selected, original));
  const seeded = await observe(state);
  const seededBytes = snapshot(state);
  assert.deepEqual(seeded.selected, { is_some: true, value: [...original], items: [[...original]] });
  assert.deepEqual(seeded.sibling, { is_some: true, value: [...siblingValue], items: [[...siblingValue]] });

  const rejectedContext = createCircuitContext({
    circuitId: 'push', contractAddress: address, coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  });
  await assert.rejects(contract.circuits.push(rejectedContext, owner, selected, invalid),
    /aligned value is not in normal form \(has trailing zero bytes\)/);
  assert.deepEqual(rejectedContext.callProofDataTrace, []);
  assert.deepEqual(snapshot(state), seededBytes);
  assert.deepEqual(await observe(state), seeded);

  state = nextState(await invoke(state, 'push', owner, selected, retry));
  const afterRetry = await observe(state);
  assert.deepEqual(afterRetry.selected, {
    is_some: true, value: [...retry], items: [[...retry], [...original]],
  });
  assert.deepEqual(afterRetry.sibling, seeded.sibling);
  state = nextState(await invoke(state, 'pop', owner, selected));
  const afterPop = await observe(state);
  assert.deepEqual(afterPop, seeded);
  assert.deepEqual(snapshot(state), seededBytes);

  console.log(JSON.stringify({
    compact: compiler, runtime: runtimePackage.version,
    rejected: 'aligned value is not in normal form (has trailing zero bytes)',
    rejectedStateUnchanged: true, seeded, afterRetry, afterPop,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
