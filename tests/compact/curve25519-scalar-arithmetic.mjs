import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/curve25519-scalar-arithmetic.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], {encoding: 'utf8'}).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/Curve25519ScalarArithmetic.compact');
const mixedSource = join(root, 'tests/compact/Curve25519ScalarArithmeticMixed.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, {recursive: true});
const scratch = mkdtempSync(join(experiments, '1862-curve25519-scalar-arithmetic-'));
const modulus = (1n << 252n) + 27742317777372353535851937790883648493n;
const le32 = number => Uint8Array.from({length: 32}, (_, i) =>
  Number((number >> BigInt(8 * i)) & 255n));
const hex = number => Buffer.from(le32(number)).toString('hex');
const sha256 = path => createHash('sha256').update(readFileSync(path)).digest('hex');

try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], {encoding: 'utf8'});
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), {recursive: true});
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const {Contract} = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const {currentContractState} = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const name = 'arithmetic';
  const context = runtime.createCircuitContext({
    circuitId: name, contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet, contractState: currentContractState.data,
    privateState: null,
  });
  const result = (await contract.circuits[name](context, modulus - 1n, 1n, 0n)).result;
  assert.deepEqual(result, [0n, modulus - 1n, 1n]);

  const rejectedPath = join(scratch, 'mixed');
  const rejected = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', mixedSource, rejectedPath], {encoding: 'utf8'});
  assert.notEqual(rejected.status, 0);
  assert.match(rejected.stderr || rejected.stdout,
    /incompatible combination of types Curve25519Base and Curve25519Scalar for binary arithmetic/);
  assert.equal(existsSync(rejectedPath), false);

  console.log(JSON.stringify({
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    sourceSha256: sha256(source),
    mixedSourceSha256: sha256(mixedSource),
    signature: {
      inputs: ['Curve25519Scalar', 'Curve25519Scalar', 'Curve25519Scalar'],
      outputs: ['Curve25519Scalar', 'Curve25519Scalar', 'Curve25519Scalar'],
    },
    modulus: modulus.toString(),
    inputHex: [hex(modulus - 1n), hex(1n), hex(0n)],
    outputHex: result.map(hex),
    outputDecimal: result.map(String),
    mixedDiagnostic: (rejected.stderr || rejected.stdout).trim(),
    mixedArtifactAbsent: true,
  }, null, 2));
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
