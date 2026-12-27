import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath, mode] = process.argv.slice(2);
assert.ok(compactc && runtimePath && [undefined, '--write'].includes(mode),
  'usage: node tests/compact/foreign-keys.mjs <compactc-0.38.0> <compact-runtime-0.23.0> [--write]');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const fixture = join(root, 'runtime/tests/fixtures/foreign-keys/compact.json');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'foreign-keys-'));
try {
  const generated = join(scratch, 'compact');
  execFileSync(compactc, [
    '--feature-ledger-10', '--skip-zk', join(root, 'tests/compact/ForeignKeys.compact'), generated,
  ]);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const toHex = (data) => {
    const snapshot = new runtime.ContractState();
    snapshot.data = data;
    return Buffer.from(snapshot.serialize()).toString('hex');
  };
  const fromHex = (hex) => runtime.ContractState.deserialize(Buffer.from(hex, 'hex')).data;
  const update = async (hex, ...args) => {
    const { context } = await contract.circuits.update(runtime.createCircuitContext({
      circuitId: 'update', contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: wallet, contractState: fromHex(hex), privateState: null,
    }), ...args);
    return toHex(context.callContext.currentQueryContext.state);
  };

  const states = {};
  const { currentContractState } =
    await contract.initialState(runtime.createConstructorContext(null, wallet));
  let state = states.initial = toHex(currentContractState.data);
  const first = [5n, 3n, { x: 0n, y: 1n }, { x: 0n, y: 0n, identity: true }];
  const second = [
    9n * 2n ** 8n + 3n * 2n ** 200n, 6n * 2n ** 8n + 2n * 2n ** 216n,
    runtime.curve25519MulGenerator(1n), runtime.secp256k1MulGenerator(1n),
  ];
  for (const [name, keys, amount, leaf, removing] of [
    ['first', first, 10n, 0xa1, false],
    ['second', second, 5120n, 0xb2, false],
    ['removed', first, 30n, 0xc3, true],
  ]) {
    states[name] = state =
      await update(state, 7n, ...keys, amount, new Uint8Array(32).fill(leaf), removing);
  }
  const output = `${JSON.stringify({
    compiler: '0.38.0', runtime: runtimePackage.version, states,
  }, null, 2)}\n`;
  if (mode === '--write') {
    mkdirSync(dirname(fixture), { recursive: true });
    writeFileSync(fixture, output);
  }
  assert.equal(readFileSync(fixture, 'utf8'), output, 'recorded Compact states differ');
  console.log('Compact 0.38.0 reproduces the recorded states with foreign keys');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
