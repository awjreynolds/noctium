import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/swift-nested-field-bool-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'swift-nested-field-bool-map-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/NativeCollectionPages.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const owner = byte => new Uint8Array(32).fill(byte);
  const put = async (state, parent, key, value) => {
    const { context } = await contract.circuits.putNested(runtime.createCircuitContext({
      circuitId: 'putNested',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }), owner(parent), BigInt(key), value);
    return context.callContext.currentQueryContext.state;
  };
  let state = currentContractState.data;
  for (const [parent, key, value] of [
    [7, 18446744073709551618n, false], [7, 10n, true],
    [7, 18446744073709551617n, true], [9, 8n, false], [9, 4n, true],
  ]) {
    state = await put(state, parent, key, value);
  }
  const entries = parent => [...ledger(state).nestedFlags.lookup(owner(parent))]
    .map(([key, value]) => ({ key: key.toString(), value }))
    .sort((left, right) => BigInt(left.key) < BigInt(right.key) ? -1 : 1);
  const selected = entries(7);
  const sibling = entries(9);
  assert.deepEqual(selected, [
    { key: '10', value: true },
    { key: '18446744073709551617', value: true },
    { key: '18446744073709551618', value: false },
  ]);
  assert.deepEqual(sibling, [
    { key: '4', value: true }, { key: '8', value: false },
  ]);
  const selectedMap = ledger(state).nestedFlags.lookup(owner(7));
  assert.equal(selectedMap.member(18446744073709551617n), true);
  assert.equal(selectedMap.lookup(18446744073709551617n), true);
  assert.equal(selectedMap.member(18446744073709551618n), true);
  assert.equal(selectedMap.lookup(18446744073709551618n), false);
  assert.equal(selectedMap.member(18446744073709551619n), false);
  assert.throws(() => selectedMap.lookup(18446744073709551619n));
  const siblingMap = ledger(state).nestedFlags.lookup(owner(9));
  assert.equal(siblingMap.member(8n), true);
  assert.equal(siblingMap.lookup(8n), false);
  assert.equal(ledger(state).nestedFlags.member(owner(8)), false);
  console.log(JSON.stringify({ fixture: 'Swift nested Field Bool Map pages',
    compact: compiler, runtime: runtime.versionString, selected, sibling }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
