import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/byte-aligned-uint128-cell.mjs <compactc-0.36.1> <compact-runtime-0.21.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.36\.1 \(7fa3a117c/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnight-ntwrk/compact-runtime');
assert.equal(runtimePackage.version, '0.21.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'byte-aligned-uint128-cell-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--skip-zk', join(fixtures, 'ByteAlignedUInt128Cell.compact'), generated]);
  const info = readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8');
  assert.match(info, /"compiler-commit": "7fa3a117c5e7efe9d2c51da04263e5f0b3509144"/);
  assert.match(info, /"maxval": 340282366920938463463374607431768211455/);
  assert.deepEqual(JSON.parse(info).ledger.map(({ name, storage, type }) =>
    [name, storage, type['type-name']]), [
    ['totalSupply', 'Cell', 'Uint'],
    ['ordinary', 'Cell', 'Uint'],
  ]);
  const link = join(generated, 'node_modules/@midnight-ntwrk/compact-runtime');
  mkdirSync(dirname(link), { recursive: true });
  symlinkSync(runtimeDirectory, link, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.21.0');
  const { Contract, ledger } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = initial.currentContractState.data;
  const maximum = (1n << 128n) - 1n;
  const overflow = maximum + 1n;
  const cellType = new runtime.CompactTypeUnsignedInteger(maximum, 16);
  assert.deepEqual(cellType.alignment(), [{ tag: 'atom', value: { tag: 'bytes', length: 16 } }]);
  const cells = () => ({ totalSupply: ledger(state).totalSupply, ordinary: ledger(state).ordinary });
  assert.deepEqual(cells(), { totalSupply: 0n, ordinary: 0n });

  async function update(amount, enabled) {
    const result = await contract.circuits.update(runtime.createCircuitContext({
      circuitId: 'update',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet,
      contractState: state,
      privateState: null,
    }), amount, enabled);
    state = result.context.callContext.currentQueryContext.state;
    return result.result;
  }

  assert.deepEqual(await update(maximum, true), [0n, maximum]);
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  await assert.rejects(update(overflow, true));
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  assert.deepEqual(await update(0n, false), [maximum, 0n]);
  assert.deepEqual(cells(), { totalSupply: maximum, ordinary: 0n });
  assert.deepEqual(await update(0n, true), [maximum, 0n]);
  assert.deepEqual(cells(), { totalSupply: 0n, ordinary: 0n });

  console.log(`Compact ${version}, runtime ${runtime.versionString}: Uint<128> Cell constructor, max, inactive zero, active zero, sibling and overflow checks passed`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
