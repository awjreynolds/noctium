import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/p256-wire-roles.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1785-p256-wire-roles-'));
const baseModulus = BigInt('0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff');
const scalarModulus = BigInt('0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551');
const serialized = (value, width) => Uint8Array.of(0, 0, ...le(value, width));
const le = (value, width) => Uint8Array.from({ length: width }, (_, index) =>
  Number((value >> BigInt(index * 8)) & 255n));

try {
  const source = join(root, 'tests/compact/P256WireRoles.compact');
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
  ]) {
    const input = serialized(value, 32);
    const call = await contract.circuits.roundTrip(context(), input);
    const [baseBytes, scalarBytes] = call.result;
    assert.deepEqual(baseBytes, serialized(value % baseModulus, 32), `${name} Base reduction`);
    assert.deepEqual(scalarBytes, serialized(value % scalarModulus, 33), `${name} Scalar reduction`);
    assert.equal(scalarBytes[34], 0, `${name} Scalar right padding`);
    assert.equal(call.context.callContext.currentQueryContext.state.toString(), initial.toString());
    cases.push({ name, input: Array.from(input),
      baseBytes: Array.from(baseBytes), scalarBytes: Array.from(scalarBytes) });
  }
  assert.deepEqual(cases[0].baseBytes, cases[0].input, 'q remains q as Base');
  assert.deepEqual(cases[0].scalarBytes, Array(35).fill(0), 'q becomes zero as Scalar');
  await assert.rejects(contract.circuits.roundTrip(context(), serialized(scalarModulus, 32).subarray(1)));
  await assert.rejects(contract.circuits.roundTrip(context(), Uint8Array.of(1, 0, ...le(1n, 32))),
    /deserialization version mismatch, expected 0\.0/);

  const shortSource = join(scratch, 'ShortScalar.compact');
  writeFileSync(shortSource, `pragma language_version 0.30;
import CompactStandardLibrary;
export pure circuit shortScalar(value: Secp256r1Scalar): Bytes<33> {
  return serialize<Secp256r1Scalar, 33>(value);
}
`);
  const shortCompile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', shortSource, join(scratch, 'short')],
    { encoding: 'utf8' });
  assert.notEqual(shortCompile.status, 0, 'Compact accepted width-33 P-256 Scalar serialization');
  assert.match(shortCompile.stderr || shortCompile.stdout,
    /actual serialized size 34 exceeds specified length 33 for type Secp256r1Scalar/);

  console.log(JSON.stringify({
    fixture: 'P256WireRoles', compact, runtime: runtimePackage.version,
    baseModulus: baseModulus.toString(), scalarModulus: scalarModulus.toString(),
    cases, rejectedInputWidth: 33, rejectedScalarSerializeWidth: 33, otherVersionRejected: true, stateUnchanged: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
