import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node nested-map-constructor.mjs <compactc> <compact-runtime>');
const version = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(version, /^0\.36\.1 \(7fa3a117c/);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version,
  '0.21.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, 'nested-map-constructor-'));
try {
  const generated = join(scratch, 'compiled');
  execFileSync(compactc, ['--skip-zk', join(root, 'tests/compact/NestedMapConstructor.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract, ledger} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const owner = new Uint8Array(32).fill(1);
  const sibling = new Uint8Array(32).fill(2);
  const initial = await contract.initialState(
    runtime.createConstructorContext(null, wallet), owner, sibling, 513n, 77n);
  const state = initial.currentContractState.data;
  const values = ledger(state).values;
  assert.equal(values.size(), 2n);
  assert.equal(values.lookup(owner).size(), 1n);
  assert.equal(values.lookup(sibling).size(), 0n);
  assert.equal(values.lookup(owner).lookup(513n), 77n);
  const context = name => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: state, privateState: null,
  });
  assert.deepEqual((await contract.circuits.inspect(context('inspect'), owner, 513n)).result,
    [true, 77n]);
  assert.equal((await contract.circuits.member(context('member'), sibling, 513n)).result, false);
  let wrongWidthRejected = false;
  try {
    await contract.initialState(runtime.createConstructorContext(null, wallet),
      new Uint8Array(31), sibling, 513n, 77n);
  } catch {
    wrongWidthRejected = true;
  }
  assert.equal(wrongWidthRejected, true);
  let malformedValueRejected = false;
  try {
    await contract.initialState(runtime.createConstructorContext(null, wallet),
      owner, sibling, 513n, {bad: 'value'});
  } catch {
    malformedValueRejected = true;
  }
  assert.equal(malformedValueRejected, true);
  console.log(`Compact ${version} matched two-level scalar Map constructor initialization`);
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
