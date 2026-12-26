import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/unused-uint-subtraction.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const version = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(version, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
assert.equal(JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8')).version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'unused-uint-subtraction-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/UnusedUintSubtraction.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const info = JSON.parse(readFileSync(join(generated, 'compiler/contract-info.json'), 'utf8'));
  for (const [name, types] of [
    ['discard', ['Uint', 'Uint']], ['guarded', ['Uint', 'Uint', 'Boolean']],
  ]) {
    const circuit = info.circuits.find((item) => item.name === name);
    assert.ok(circuit, `${name} metadata`);
    assert.deepEqual(circuit.arguments.map((item) => item.type['type-name']), types);
    assert.deepEqual(circuit['result-type'], { 'type-name': 'Uint', maxval: 255 });
  }

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet),
  );
  const context = (circuitId) => runtime.createCircuitContext({
    circuitId, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });
  assert.equal((await contract.circuits.discard(context('discard'), 0n, 0n)).result, 7n);
  assert.equal((await contract.circuits.discard(context('discard'), 255n, 0n)).result, 7n);
  await assert.rejects(contract.circuits.discard(context('discard'), 3n, 5n));
  assert.equal((await contract.circuits.guarded(context('guarded'), 3n, 5n, false)).result, 7n);
  await assert.rejects(contract.circuits.guarded(context('guarded'), 3n, 5n, true));
  assert.equal((await contract.circuits.guarded(context('guarded'), 255n, 0n, true)).result, 7n);
  console.log(`Compact ${version} preserved discarded Uint8 underflow in both entries`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
