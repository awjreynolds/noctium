import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/mixed-opaque-returns.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/MixedOpaqueReturns.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'mixed-opaque-returns-'));

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {
    cwd: root, encoding: 'utf8',
  });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  assert.equal(runtime.versionString, '0.23.0');
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const walletKey = '00'.repeat(32);
  const initial = await contract.initialState(runtime.createConstructorContext(null, walletKey));
  const initialState = initial.currentContractState.data;
  const invoke = async (digest, scalar) => {
    const context = runtime.createCircuitContext({
      circuitId: 'compute',
      contractAddress: runtime.dummyContractAddress(),
      coinPublicKeyOrZswapState: walletKey,
      contractState: initialState,
      privateState: null,
    });
    const call = await contract.circuits.compute(context, digest, scalar);
    return call.result;
  };

  const order = 6554484396890773809930967563523245729705921265872317281365359162392183254199n;
  const cases = [];
  for (const [secretByte, scalar] of [[0, 7n], [9, order - 1n]]) {
    const secret = Uint8Array.from({ length: 32 }, () => secretByte);
    const digest = Uint8Array.from(createHash('sha256').update(secret).digest());
    const expectedPoint = runtime.ecMulGenerator(scalar);
    const result = await invoke(digest, scalar);
    assert.deepEqual(result, [digest, scalar, expectedPoint, 7n]);
    cases.push({
      secret: Array.from(secret),
      scalar: scalar.toString(),
      digest: Array.from(result[0]),
      point: {x: result[2].x.toString(), y: result[2].y.toString()},
      marker: result[3].toString(),
    });
  }
  console.log(JSON.stringify({
    fixture: 'MixedOpaqueReturns.compute',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    outputOrder: ['Bytes32', 'JubjubScalar', 'JubjubPoint', 'Field'],
    cases,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
