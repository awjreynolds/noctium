import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/swift-nested-fixed-byte-record-map.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'swift-nested-fixed-byte-record-map-'));
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/NestedFixedByteRecordMap.compact'), generated,
  ], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, 'Compact compilation failed:\n' + (compiled.stderr || compiled.stdout));
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const owner = byte => new Uint8Array(32).fill(byte);
  const tag = new Uint8Array([7]);
  const id = last => {
    const result = new Uint8Array(33).fill(3);
    result[32] = last;
    return result;
  };
  const invoke = async (state, name, ...args) => {
    const { context } = await contract.circuits[name](createCircuitContext({
      circuitId: name,
      contractAddress: dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }), ...args);
    return context.callContext.currentQueryContext.state;
  };
  const exercise = (state, ownerKey, firstId, lateId, firstCode, lateCode, firstAccepted, lateAccepted) =>
    invoke(state, 'exercise', ownerKey, tag, id(firstId), id(lateId),
      BigInt(firstCode), BigInt(lateCode), firstAccepted, BigInt(firstCode),
      lateAccepted, BigInt(lateCode));
  let state = currentContractState.data;
  state = await invoke(state, 'initializeOwner', owner(1));
  state = await invoke(state, 'initializeOwner', owner(2));
  state = await exercise(state, owner(1), 3, 4, 101, 303, true, false);
  state = await exercise(state, owner(2), 3, 4, 707, 909, false, true);
  state = await exercise(state, owner(1), 5, 6, 505, 606, true, false);

  const compareBytes = (left, right) => {
    for (let i = 0; i < Math.min(left.length, right.length); i += 1) {
      if (left[i] !== right[i]) return left[i] - right[i];
    }
    return left.length - right.length;
  };
  const entries = ownerKey => [...ledger(state).records.lookup(ownerKey)]
    .map(([key, value]) => ({
      key: {
        tag: { kind: 'bytes', values: Array.from(key.tag) },
        id: { kind: 'bytes', values: Array.from(key.id) },
      },
      value: { accepted: value.accepted, code: value.code.toString() },
    }))
    .sort((left, right) => compareBytes(left.key.tag.values, right.key.tag.values)
      || compareBytes(left.key.id.values, right.key.id.values));
  const selected = entries(owner(1));
  const sibling = entries(owner(2));
  assert.deepEqual(selected.map(entry => [entry.key.id.values.at(-1), entry.value]), [
    [4, { accepted: false, code: '303' }],
    [6, { accepted: false, code: '606' }],
  ]);
  assert.deepEqual(sibling.map(entry => [entry.key.id.values.at(-1), entry.value]), [
    [4, { accepted: true, code: '909' }],
  ]);
  console.log(JSON.stringify({
    fixture: 'NestedFixedByteRecordMap Swift paging',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    selected,
    sibling,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
