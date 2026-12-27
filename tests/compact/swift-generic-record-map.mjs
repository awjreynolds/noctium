import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node swift-generic-record-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, 'swift-generic-record-map-'));
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/GenericRecordMap.compact'), generated,
  ], {encoding: 'utf8'});
  assert.equal(compiled.status, 0, 'Compact compilation failed:\n' + (compiled.stderr || compiled.stdout));
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const {Contract, ledger} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const put = async (state, key, amount) => {
    const {context} = await contract.circuits.put(runtime.createCircuitContext({
      circuitId: 'put',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }), true, BigInt(key), {amount: BigInt(amount), active: true});
    return context.callContext.currentQueryContext.state;
  };
  let state = await put(currentContractState.data, 11, 101);
  state = await put(state, 12, 303);
  const receipts = ledger(state).fieldReceiptMap_values;
  for (const [key, amount] of [[11n, 101n], [12n, 303n]]) {
    assert.equal(receipts.member(key), true);
    assert.equal(receipts.lookup(key).amount, amount);
    assert.equal(receipts.lookup(key).active, true);
  }
  assert.equal(receipts.member(13n), false);
  assert.throws(() => receipts.lookup(13n), error => error?.isCompactError === true);
  const entries = [...receipts]
    .map(([key, value]) => ({
      key: key.toString(),
      value: {amount: value.amount.toString(), active: value.active},
    }))
    .sort((left, right) => BigInt(left.key) < BigInt(right.key) ? -1 : 1);
  assert.deepEqual(entries, [
    {key: '11', value: {amount: '101', active: true}},
    {key: '12', value: {amount: '303', active: true}},
  ]);
  console.log(JSON.stringify({
    fixture: 'GenericRecordMap Swift paging',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    entries,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
