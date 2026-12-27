import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimeDirectoryArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectoryArgument,
  'usage: node tests/compact/six-parent-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimeDirectoryArgument);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const projectRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(projectRoot, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '797-six-parent-map-'));

try {
  const generated = join(scratch, 'compact');
  const started = performance.now();
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk',
    join(projectRoot, 'tests/compact/SixParentMap.compact'), generated], { encoding: 'utf8' });
  const seconds = Math.round((performance.now() - started) / 1000);
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);

  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const [selected, sibling, absent, group, key, otherKey] =
    [1, 2, 3, 9, 4, 5].map(byte => new Uint8Array(32).fill(byte));
  let state = (await contract.initialState(runtime.createConstructorContext(null, wallet)))
    .currentContractState.data;
  const contextFor = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: '07'.repeat(32), coinPublicKeyOrZswapState: wallet,
    contractState: state, privateState: null,
  });
  const call = async (name, ...inputs) => {
    const { context } = await contract.circuits[name](contextFor(name), ...inputs);
    state = context.callContext.currentQueryContext.state;
  };
  const leaf = owner => ledger(state).values.lookup(owner).lookup(group).lookup(group)
    .lookup(group).lookup(group).lookup(group);

  await call('setup', selected, group);
  await call('setup', sibling, group);
  await call('store', sibling, group, key, 20n);
  await call('store', selected, group, key, 30n);
  assert.equal(leaf(selected).lookup(key), 30n);
  await call('store', selected, group, key, 31n);
  await call('store', selected, group, otherKey, 32n);
  assert.deepEqual([...leaf(selected)].map(([, value]) => value).sort(), [31n, 32n]);
  assert.equal(leaf(selected).lookup(key), 31n);
  assert.equal(leaf(selected).size(), 2n);
  assert.deepEqual([...leaf(sibling)].map(([, value]) => value), [20n]);
  await assert.rejects(contract.circuits.store(contextFor('store'), absent, group, key, 33n));
  assert.equal(ledger(state).values.size(), 2n);
  console.log(JSON.stringify({
    compiler: '0.38.0', runtime: runtimePackage.version, parents: 6, compileSeconds: seconds,
    selected: [31, 32], sibling: [20], absentOwnerRejected: true,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
