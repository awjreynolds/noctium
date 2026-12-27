import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/byte-aligned-uint128-cell.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'byte-aligned-uint128-cell-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', join(fixtures, 'ByteAlignedUInt128Cell.compact'), generated]);
  const info = readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8');
  assert.match(info, /"compiler-commit": "d542da7d7b9ea109ecf73f44eca43e7bdeedcc56"/);
  assert.match(info, /"maxval": 340282366920938463463374607431768211455/);
  assert.deepEqual(JSON.parse(info).ledger.map(({ name, storage, type }) =>
    [name, storage, type['type-name']]), [
    ['totalSupply', 'Cell', 'Uint'],
    ['ordinary', 'Cell', 'Uint'],
  ]);
  const link = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = initial.currentContractState.data;
  const maximum = (1n << 128n) - 1n;
  const highBit = 1n << 127n;
  const belowHighBit = highBit - 1n;
  const overflow = maximum + 1n;
  const cellType = new runtime.CompactTypeUnsignedInteger(maximum, 16);
  const alignment = [{ tag: 'atom', value: { tag: 'bytes', length: 16 } }];
  assert.deepEqual(cellType.alignment(), alignment);
  const cells = () => ({ totalSupply: ledger(state).totalSupply, ordinary: ledger(state).ordinary });
  const rawCell = () => {
    const slots = state.state.asArray();
    assert.equal(slots[0].type(), 'cell');
    const cell = slots[0].asCell();
    assert.deepEqual(cell.alignment, alignment);
    assert.equal(cell.value.length, 1);
    assert.ok(cell.value[0] instanceof Uint8Array);
    assert.equal(cell.value[0].length, 16);
    return Buffer.from(cell.value[0]).toString('hex');
  };
  const serializedState = data => {
    const contractState = new runtime.ContractState();
    contractState.data = data;
    return Buffer.from(contractState.serialize());
  };
  assert.deepEqual(cells(), { totalSupply: 0n, ordinary: 0n });

  const updateContext = () => runtime.createCircuitContext({
    circuitId: 'update',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: state,
    privateState: null,
  });
  async function update(amount, enabled) {
    const result = await contract.circuits.update(updateContext(), amount, enabled);
    state = result.context.callContext.currentQueryContext.state;
    return result.result;
  }
  async function expectOverflowRejected(enabled) {
    const before = serializedState(state);
    const submitted = updateContext();
    await assert.rejects(async () => contract.circuits.update(submitted, overflow, enabled),
      /update argument 1/);
    assert.deepEqual(serializedState(submitted.callContext.currentQueryContext.state), before);
    assert.deepEqual(serializedState(state), before);
  }

  assert.deepEqual(await update(highBit, true), [0n, highBit]);
  assert.deepEqual(cells(), { totalSupply: highBit, ordinary: 0n });
  assert.equal(rawCell(), '00000000000000000000000000000080');
  assert.deepEqual(await update(belowHighBit, true), [highBit, belowHighBit]);
  assert.deepEqual(cells(), { totalSupply: belowHighBit, ordinary: 0n });
  assert.equal(rawCell(), 'ffffffffffffffffffffffffffffff7f');
  await expectOverflowRejected(false);
  assert.deepEqual(cells(), { totalSupply: belowHighBit, ordinary: 0n });
  const beforeInactive = serializedState(state);
  assert.deepEqual(await update(0n, false), [belowHighBit, 0n]);
  assert.deepEqual(serializedState(state), beforeInactive);
  assert.equal(rawCell(), 'ffffffffffffffffffffffffffffff7f');

  const beforeMaximum = serializedState(state);
  assert.deepEqual(await update(maximum, true), [belowHighBit, maximum]);
  assert.notDeepEqual(serializedState(state), beforeMaximum, 'maximum update must change ledger bytes');
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  await expectOverflowRejected(true);
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  assert.deepEqual(await update(0n, false), [maximum, 0n]);
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  assert.deepEqual(await update(0n, true), [maximum, 0n]);
  assert.deepEqual(cells(), { totalSupply: 0n, ordinary: 0n });

  console.log(`Compact ${version}, runtime ${runtime.versionString}: Uint<128> Cell high-bit atom 00000000000000000000000000000080, below-high-bit atom ffffffffffffffffffffffffffffff7f, typed returns, typed rejection with unchanged serialized state, max, inactive zero, active zero and sibling checks passed`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
