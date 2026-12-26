import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/asymmetric-uint-subtraction.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim(),
  /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');

const fixtures = dirname(fileURLToPath(import.meta.url));
const experiments = resolve(fixtures, '../../build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'asymmetric-uint-subtraction-'));
try {
  const source = join(fixtures, 'AsymmetricUintSubtraction.compact');
  const generated = join(scratch, 'compact');
  execFileSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated]);

  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  const circuit = info.circuits.find(({ name }) => name === 'subtractAsymmetric');
  assert.ok(circuit);
  assert.deepEqual(circuit.arguments.map(({ type }) => type), [
    { 'type-name': 'Uint', maxval: 255 },
    { 'type-name': 'Uint', maxval: 65535 },
  ]);
  assert.deepEqual(circuit['result-type'], { 'type-name': 'Uint', maxval: 255 });

  const narrowSource = join(scratch, 'NarrowAsymmetricUintSubtraction.compact');
  const narrowText = readFileSync(source, 'utf8').replace(
    'pure circuit subtractLeftBound(left: Uint<8>, right: Uint<16>): Uint<8>',
    'pure circuit subtractLeftBound(left: Uint<8>, right: Uint<16>): Uint<0..255>',
  );
  assert.notEqual(narrowText, readFileSync(source, 'utf8'));
  writeFileSync(narrowSource, narrowText);
  const narrowOutput = join(scratch, 'narrow');
  const narrow = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', narrowSource, narrowOutput], { encoding: 'utf8' });
  assert.notEqual(narrow.status, 0, 'maximum 254 helper result must reject');
  assert.equal(existsSync(narrowOutput), false);
  assert.match(narrow.stderr + narrow.stdout, /actual return type Uint<8>.*declared return type Uint<0\.\.255>/s);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const context = () => runtime.createCircuitContext({
    circuitId: 'subtractAsymmetric',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });

  assert.equal((await contract.circuits.subtractAsymmetric(context(), 255n, 0n)).result, 255n);
  assert.equal((await contract.circuits.subtractAsymmetric(context(), 255n, 255n)).result, 0n);
  await assert.rejects(contract.circuits.subtractAsymmetric(context(), 255n, 256n));
  console.log('asymmetric Uint subtraction: 255-0=255, 255-255=0, 255-256 rejects, maximum 254 declaration rejects');
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
