// Writes the states of StateLayout.compact. Compact reads each state back from its bytes.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, mode] = process.argv.slice(2);
assert.ok(compactc && runtimePath && [undefined, '--write'].includes(mode),
  'usage: node tests/compact/state-layout.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [--write]');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = join(root, 'runtime/tests/fixtures/state-layout/compact.json');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });

const wideCells = 226;
const calledCells = [0, 1, 2, 112, 113, 114, 223, 224, 225];
const cellTypes = ['Boolean', 'Uint<64>', 'Bytes<32>'];
const cellType = (index) => cellTypes[index % cellTypes.length];
const wideSource = `pragma language_version 0.30;
${Array.from({ length: wideCells }, (_, index) =>
    `export ledger c${index}: ${cellType(index)};`).join('\n')}
export circuit put(${calledCells.map((index) => `v${index}: ${cellType(index)}`).join(', ')}): [] {
  ${calledCells.map((index) => `c${index} = disclose(v${index});`).join('\n  ')}
}
export circuit get(): [${calledCells.map(cellType).join(', ')}] {
  return [${calledCells.map((index) => `c${index}`).join(', ')}];
}
`;
const wideValues = [
  true, 2n ** 63n + 5n, Uint8Array.from({ length: 32 }, (_, byte) => 255 - byte),
  2n ** 40n + 7n, Uint8Array.from({ length: 32 }, (_, byte) => byte + 1), true,
  1n, new Uint8Array(32).fill(9), true,
];
const scratch = mkdtempSync(join(experiments, 'state-layout-'));
try {
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const wallet = '00'.repeat(32);
  const toHex = (data) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = data;
    return Buffer.from(snapshot.serialize()).toString('hex');
  };
  const fromHex = (hex) => runtime.ContractState.deserialize(Buffer.from(hex, 'hex')).data;
  const compile = async (source, name) => {
    const generated = join(scratch, name);
    execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);
    const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
    mkdirSync(dirname(runtimeLink), { recursive: true });
    symlinkSync(runtimeDirectory, runtimeLink, 'dir');
    const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
    const contract = new Contract({});
    const { currentContractState } =
      await contract.initialState(runtime.createConstructorContext(null, wallet));
    const run = async (circuitId, hex, ...args) => {
      const { result, context } = await contract.circuits[circuitId](runtime.createCircuitContext({
        circuitId, contractAddress: runtime.dummyContractAddress(),
        coinPublicKeyOrZswapState: wallet, contractState: fromHex(hex), privateState: null,
      }), ...args);
      return { result, state: toHex(context.callContext.currentQueryContext.state) };
    };
    return { initial: toHex(currentContractState.data), run };
  };
  const plainPath = join(root, 'tests/compact/StateLayout.compact');
  const { initial, run } = await compile(plainPath, 'plain');

  const secp = {
    x: 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n,
    y: 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n,
    identity: false,
  };
  const edwards = {
    x: 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51an,
    y: 0x6666666666666666666666666666666666666666666666666666666666666658n,
  };
  const values = {
    ready: true, count: 0x1234n, index: 2n ** 40n + 7n, part: 999n, large: 2n ** 127n + 5n,
    tag: 99n, hash: Uint8Array.from({ length: 32 }, (_, byte) => 255 - byte),
    b: 2n ** 256n - 2n ** 32n - 978n, c: 2n ** 252n + 3n, r: 2n ** 255n + 3n,
    p: secp, e: edwards, j: runtime.ecMulGenerator(5n),
  };
  const key = [values.ready, values.count, values.index];
  const put = (await run('put', initial, ...Object.values(values))).state;
  const { result } = await run('get', put, ...key);
  assert.deepEqual(result, [
    values.ready, values.count, values.part, values.large, values.tag, values.hash, values.b,
    values.c, values.p, values.e, values.j,
    { open: values.ready, share: values.part, link: values.j }, values.tag, values.r, true,
    { is_some: true, value: values.part }, values.count,
  ]);
  const clear = (await run('clear', put, ...key)).state;

  const widePath = join(scratch, 'StateLayoutWide.compact');
  writeFileSync(widePath, wideSource);
  const wide = await compile(widePath, 'wide');
  const widePut = (await wide.run('put', wide.initial, ...wideValues)).state;
  assert.deepEqual((await wide.run('get', widePut)).result, wideValues);

  const plain = (value) => value instanceof Uint8Array ? Buffer.from(value).toString('hex')
    : typeof value === 'bigint' ? value.toString()
    : value && typeof value === 'object'
      ? Object.fromEntries(Object.entries(value).map(([name, item]) => [name, plain(item)]))
      : value;
  const output = `${JSON.stringify({
    compiler: '0.38.0', runtime: runtimePackage.version, values: plain(values),
    states: { initial, put, clear },
    wide: {
      cells: wideCells, values: Object.fromEntries(
        calledCells.map((index, position) => [`v${index}`, plain(wideValues[position])])),
      states: { initial: wide.initial, put: widePut },
    },
  }, null, 2)}\n`;
  if (mode === '--write') {
    mkdirSync(dirname(fixture), { recursive: true });
    writeFileSync(fixture, output);
  }
  assert.equal(readFileSync(fixture, 'utf8'), output, 'recorded Compact states differ');
  console.log('Compact 0.38.0 reads its 17 and 226 fields and reproduces the recorded states');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
