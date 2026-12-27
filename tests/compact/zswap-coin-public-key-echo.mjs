import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zswap-coin-public-key-echo.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
mkdirSync(join(root, 'build/experiments'), { recursive: true });
const scratch = mkdtempSync(join(root, 'build/experiments/2156-zswap-key-echo-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/ZswapCoinPublicKeyEcho.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const infoBytes = readFileSync(join(generated, 'compiler/contract-info.json'));
  const info = JSON.parse(infoBytes);
  const circuit = info.circuits.find(({ name }) => name === 'echoKey');
  const keyType = {
    'type-name': 'Struct', name: 'ZswapCoinPublicKey',
    elements: [{ name: 'bytes', type: { 'type-name': 'Bytes', length: 32 } }],
  };
  assert.deepEqual(circuit.arguments, [{ name: 'key', type: keyType }]);
  assert.deepEqual(circuit['result-type'], keyType);

  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(
    runtime.createConstructorContext(null, wallet));
  const invoke = (key) => contract.circuits.echoKey(runtime.createCircuitContext({
    circuitId: 'echoKey',
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  }), key);
  const hex = (bytes) => Buffer.from(bytes).toString('hex');
  const keys = [Uint8Array.from({ length: 32 }, (_, i) => i + 1),
    Uint8Array.from({ length: 32 }, (_, i) => 255 - i)];
  const accepted = [];
  for (const bytes of keys) {
    const { result } = await invoke({ bytes });
    assert.deepEqual(Object.keys(result), ['bytes']);
    assert.deepEqual(result.bytes, bytes);
    accepted.push({ input: hex(bytes), result: hex(result.bytes), fields: Object.keys(result) });
  }
  let shortDiagnostic;
  try {
    await invoke({ bytes: keys[0].subarray(0, 31) });
    assert.fail('Compact accepted a 31-byte ZswapCoinPublicKey');
  } catch (error) {
    assert.match(String(error), /echoKey argument 1.*expected value of type struct ZswapCoinPublicKey<bytes: Bytes<32>>/s);
    shortDiagnostic = String(error).split(' but received ')[0];
  }
  console.log(JSON.stringify({
    compiler, runtime: runtime.versionString,
    contractInfoSha256: createHash('sha256').update(infoBytes).digest('hex'),
    argument: circuit.arguments[0], resultType: circuit['result-type'],
    accepted, shortDiagnostic,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
