import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/curve25519-wire-roles.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1760-curve25519-wire-roles-'));
const baseModulus = (1n << 255n) - 19n;
const scalarModulus = (1n << 252n) + 27742317777372353535851937790883648493n;
const version = [0, 0];
const le32 = value => Uint8Array.from({ length: 32 }, (_, index) =>
  Number((value >> BigInt(index * 8)) & 255n));
const serialized = value => Uint8Array.of(...version, ...le32(value));

try {
  const source = join(root, 'tests/compact/Curve25519WireRoles.compact');
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const initial = currentContractState.data;
  const context = () => runtime.createCircuitContext({
    circuitId: 'roundTrip', contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: initial, privateState: null,
  });
  const cases = [];
  for (const [name, value] of [
    ['scalarModulus', scalarModulus],
    ['scalarModulusPlusOne', scalarModulus + 1n],
    ['baseModulus', baseModulus],
  ]) {
    const input = serialized(value);
    const call = await contract.circuits.roundTrip(context(), input);
    const [baseBytes, scalarBytes] = call.result;
    assert.deepEqual(baseBytes, serialized(value % baseModulus), `${name} Base reduction`);
    assert.deepEqual(scalarBytes, serialized(value % scalarModulus), `${name} Scalar reduction`);
    assert.equal(call.context.callContext.currentQueryContext.state.toString(), initial.toString());
    cases.push({ name, input: Array.from(input),
      baseBytes: Array.from(baseBytes), scalarBytes: Array.from(scalarBytes) });
  }
  assert.deepEqual(cases[0].baseBytes, cases[0].input,
    'q remains q as Base');
  assert.deepEqual(cases[0].scalarBytes, Array(34).fill(0),
    'q becomes zero as Scalar');
  await assert.rejects(contract.circuits.roundTrip(context(), serialized(scalarModulus).subarray(1)));
  await assert.rejects(contract.circuits.roundTrip(context(), Uint8Array.of(0, 1, ...le32(1n))),
    /deserialization version mismatch, expected 0\.0/);
  console.log(JSON.stringify({
    fixture: 'Curve25519WireRoles', compact: compilerVersion, runtime: runtimePackage.version,
    baseModulus: baseModulus.toString(), scalarModulus: scalarModulus.toString(),
    cases, rejectedLength: 33, otherVersionRejected: true, stateUnchanged: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
