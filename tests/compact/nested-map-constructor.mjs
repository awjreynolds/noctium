import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node nested-map-constructor.mjs <compactc> <compact-runtime>');
const runtimeDirectory = resolve(runtimeArgument);
const version = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version,
  '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, 'nested-map-constructor-'));
try {
  const generated = join(scratch, 'compiled');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/NestedMapConstructor.compact'), generated]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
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
  const context = (name, contractState) => runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState, privateState: null,
  });
  const stateBytes = predecessor => {
    const snapshot = new runtime.ContractState();
    snapshot.data = predecessor;
    return Buffer.from(snapshot.serialize());
  };
  const read = async (name, predecessor, ownerKey) => {
    const before = stateBytes(predecessor);
    const call = await contract.circuits[name](context(name, predecessor), ownerKey, 513n);
    assert.deepEqual(stateBytes(predecessor), before, `${name} changed the predecessor state`);
    assert.deepEqual(stateBytes(call.context.callContext.currentQueryContext.state), before,
      `${name} returned different ledger bytes`);
    return call.result;
  };
  assert.deepEqual(await read('inspect', state, owner), [true, 77n]);
  assert.equal(await read('member', state, sibling), false);

  const aliased = await contract.initialState(
    runtime.createConstructorContext(null, wallet), owner, owner, 513n, 77n);
  const aliasedState = aliased.currentContractState.data;
  assert.notDeepEqual(stateBytes(state), stateBytes(aliasedState),
    'distinct and aliased owners must produce different ledger bytes');
  const aliasedValues = ledger(aliasedState).values;
  assert.equal(aliasedValues.size(), 1n);
  assert.equal(aliasedValues.lookup(owner).size(), 0n);
  assert.equal(aliasedValues.lookup(owner).member(513n), false);
  assert.throws(() => aliasedValues.lookup(owner).lookup(513n));
  assert.equal(await read('member', aliasedState, owner), false);
  const beforeRejected = stateBytes(aliasedState);
  const submitted = context('inspect', aliasedState);
  await assert.rejects(async () => contract.circuits.inspect(submitted, owner, 513n));
  assert.deepEqual(stateBytes(submitted.callContext.currentQueryContext.state), beforeRejected,
    'rejected inspect changed the submitted query state');
  assert.deepEqual(stateBytes(aliasedState), beforeRejected, 'rejected inspect changed the predecessor state');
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
  console.log(JSON.stringify({
    compact: version,
    distinct: {owners: values.size().toString(), childSize: values.lookup(owner).size().toString(),
      found: true, value: values.lookup(owner).lookup(513n).toString(),
      siblingSize: values.lookup(sibling).size().toString()},
    aliased: {owners: aliasedValues.size().toString(),
      childSize: aliasedValues.lookup(owner).size().toString(), found: false,
      directLookupRejected: true},
  }));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
