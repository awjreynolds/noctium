import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/record-key-byte-map-reset.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'record-key-byte-map-reset-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/RecordKeyByteMapReset.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const owner = byte => new Uint8Array(32).fill(byte);
  const tag = new Uint8Array([7]);
  const id = last => new Uint8Array([...new Array(32).fill(3), last]);
  const digest = last => new Uint8Array([...new Array(32).fill(6), last]);
  const key = last => ({ tag, id: id(last) });
  const first = { label: new Uint8Array([11]), digest: digest(4) };
  const second = { label: new Uint8Array([12]), digest: digest(5) };
  const sibling = { label: new Uint8Array([21]), digest: digest(6) };
  const reinserted = { label: new Uint8Array([13]), digest: digest(7) };
  const jsonBytes = value => ({ kind: 'bytes', values: Array.from(value) });
  const jsonProfile = value => ({ label: jsonBytes(value.label), digest: jsonBytes(value.digest) });
  const invoke = async (state, name, ...args) => {
    const { result, context } = await contract.circuits[name](runtime.createCircuitContext({
      circuitId: name,
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }), ...args);
    return [result, context.callContext.currentQueryContext.state];
  };
  const lookup = async (state, who, last) => {
    const [result] = await invoke(state, 'lookup', owner(who), tag, id(last));
    return jsonProfile({ label: result[0], digest: result[1] });
  };
  const taggedBytes = state => {
    const contractState = new runtime.ContractState();
    contractState.data = state;
    return Buffer.from(contractState.serialize()).toString('hex');
  };
  const inspect = (state, hasMissing = false, selectedCount = 2n) => {
    const profiles = ledger(state).profiles;
    assert.equal(profiles.size(), hasMissing ? 3n : 2n);
    assert.equal(profiles.member(owner(1)), true);
    assert.equal(profiles.member(owner(2)), true);
    const selected = profiles.lookup(owner(1));
    const adjacent = profiles.lookup(owner(2));
    assert.equal(selected.size(), selectedCount);
    assert.equal(adjacent.size(), 1n);
    assert.deepEqual(adjacent.lookup(key(4)), sibling);
    assert.equal(profiles.member(owner(3)), hasMissing);
    if (hasMissing) assert.equal(profiles.lookup(owner(3)).size(), 0n);
    return { owners: Number(profiles.size()), selected: Number(selected.size()),
      sibling: Number(adjacent.size()), missing: hasMissing ? 0 : null };
  };

  let state = currentContractState.data;
  [, state] = await invoke(state, 'store', owner(1), tag, id(4), first.label, first.digest);
  [, state] = await invoke(state, 'store', owner(1), tag, id(5), second.label, second.digest);
  [, state] = await invoke(state, 'store', owner(2), tag, id(4), sibling.label, sibling.digest);
  const seeded = inspect(state);
  assert.deepEqual(await lookup(state, 1, 4), jsonProfile(first));
  assert.deepEqual(await lookup(state, 1, 5), jsonProfile(second));
  assert.deepEqual(await lookup(state, 2, 4), jsonProfile(sibling));

  const seededBytes = taggedBytes(state);
  [, state] = await invoke(state, 'clearSelected', owner(1), false);
  assert.equal(taggedBytes(state), seededBytes, 'disabled reset preserves tagged state bytes');
  const inactive = inspect(state);
  assert.deepEqual(await lookup(state, 1, 4), jsonProfile(first));
  assert.deepEqual(await lookup(state, 1, 5), jsonProfile(second));

  [, state] = await invoke(state, 'clearSelected', owner(1), true);
  const cleared = inspect(state, false, 0n);
  assert.equal(ledger(state).profiles.lookup(owner(1)).member(key(4)), false);
  assert.equal(ledger(state).profiles.lookup(owner(1)).member(key(5)), false);
  await assert.rejects(() => lookup(state, 1, 4));
  assert.deepEqual(await lookup(state, 2, 4), jsonProfile(sibling));

  [, state] = await invoke(state, 'store', owner(1), tag, id(4), reinserted.label, reinserted.digest);
  const afterReinsert = inspect(state, false, 1n);
  assert.deepEqual(await lookup(state, 1, 4), jsonProfile(reinserted));
  assert.deepEqual(await lookup(state, 2, 4), jsonProfile(sibling));

  const beforeMissing = taggedBytes(state);
  [, state] = await invoke(state, 'clearSelected', owner(3), false);
  assert.equal(taggedBytes(state), beforeMissing, 'disabled missing-owner reset preserves bytes');
  [, state] = await invoke(state, 'clearSelected', owner(3), true);
  const afterMissing = inspect(state, true, 1n);
  assert.deepEqual(await lookup(state, 1, 4), jsonProfile(reinserted));
  assert.deepEqual(await lookup(state, 2, 4), jsonProfile(sibling));

  console.log(JSON.stringify({
    fixture: 'RecordKeyByteMapReset',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    profiles: { first: jsonProfile(first), second: jsonProfile(second),
      sibling: jsonProfile(sibling), reinserted: jsonProfile(reinserted) },
    counts: { seeded, inactive, cleared, afterReinsert, afterMissing },
    disabledTaggedBytesPreserved: true,
    disabledMissingTaggedBytesPreserved: true,
    clearedStrictReadRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
