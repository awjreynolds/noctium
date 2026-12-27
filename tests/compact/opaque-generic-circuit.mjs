import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, rmdirSync, symlinkSync } from 'node:fs';

const [compactc, runtimeArgument] = process.argv.slice(2);
assert.ok(compactc && runtimeArgument,
  'usage: node tests/compact/opaque-generic-circuit.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimeArgument);

const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/,
  `expected pinned Compact 0.38.0 compiler, got ${compilerVersion}`);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0', 'expected pinned Compact runtime 0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/OpaqueGenericCircuit.compact');
const experiments = join(root, 'build/experiments/873-opaque-generic-circuit');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'run-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, `Compact compilation failed:\n${compile.stderr || compile.stdout}`);
  const contractInfoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const contractInfo = JSON.parse(contractInfoBytes);
  const signatures = contractInfo.circuits.map((circuit) => ({
    name: circuit.name,
    arguments: circuit.arguments.map((argument) => ({
      name: argument.name,
      typeName: argument.type['type-name'],
      tsType: argument.type.tsType,
    })),
    resultType: {
      typeName: circuit['result-type']['type-name'],
      tsType: circuit['result-type'].tsType,
    },
  }));
  assert.deepEqual(signatures, [
    { name: 'string_identity', arguments: [{ name: 'value', typeName: 'Opaque', tsType: 'string' }], resultType: { typeName: 'Opaque', tsType: 'string' } },
    { name: 'bytes_identity', arguments: [{ name: 'value', typeName: 'Opaque', tsType: 'Uint8Array' }], resultType: { typeName: 'Opaque', tsType: 'Uint8Array' } },
  ]);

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
  const context = circuitId => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });

  const text = 'A\0B';
  const textCall = await contract.circuits.string_identity(context('string_identity'), text);
  assert.equal(textCall.result, text);
  await assert.rejects(
    contract.circuits.string_identity(context('string_identity'), Uint8Array.of(0, 255, 0, 1)),
  );

  const bytes = Uint8Array.of(0, 255, 0, 1);
  const bytesCall = await contract.circuits.bytes_identity(context('bytes_identity'), bytes);
  assert.deepEqual([...bytesCall.result], [0, 255, 0, 1]);
  await assert.rejects(
    contract.circuits.bytes_identity(context('bytes_identity'), text),
  );

  console.log(JSON.stringify({
    fixture: 'OpaqueGenericCircuit',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    compactSourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    contractInfoSha256: createHash('sha256').update(contractInfoBytes).digest('hex'),
    signatures,
    string: [...new TextEncoder().encode(text)],
    bytes: [...bytesCall.result],
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
  try {
    rmdirSync(experiments);
  } catch (error) {
    if (error.code !== 'ENOENT' && error.code !== 'ENOTEMPTY') throw error;
  }
}
