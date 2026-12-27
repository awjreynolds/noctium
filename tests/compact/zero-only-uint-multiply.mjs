import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/zero-only-uint-multiply.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'zero-only-uint-multiply-'));
const names = ['ZeroOnlyUintMultiply', 'ZeroOnlyUintMultiplyInvalid'];
const source = name => join(root, `tests/compact/${name}.compact`);
const sourceSha256 = name => createHash('sha256').update(readFileSync(source(name))).digest('hex');
const compile = name => {
  const output = join(scratch, name);
  const result = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source(name), output], { encoding: 'utf8' });
  return { output, status: result.status, diagnostic: (result.stderr || result.stdout).trim() };
};
try {
  const accepted = compile(names[0]);
  assert.equal(accepted.status, 0, accepted.diagnostic);
  const info = JSON.parse(readFileSync(join(accepted.output, 'compiler/contract-info.json'), 'utf8'));
  const compare = info.circuits.find(({ name }) => name === 'compare');
  const widen = info.circuits.find(({ name }) => name === 'widen');
  assert.deepEqual(compare.arguments[1].type, { 'type-name': 'Uint', maxval: 0 });
  assert.deepEqual(compare['result-type'], { 'type-name': 'Uint', maxval: 0 });
  assert.deepEqual(widen['result-type'], { 'type-name': 'Field' });

  const rejected = compile(names[1]);
  assert.equal(rejected.status, 255);
  assert.match(rejected.diagnostic,
    /ZeroOnlyUintMultiplyInvalid\.compact line 5 char 10:\s+resulting value might exceed largest representable Uint value/);
  assert.equal(existsSync(rejected.output), false);

  const runtimeLink = join(accepted.output, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { Contract } = await import(pathToFileURL(join(accepted.output, 'contract/index.js')).href);
  const contract = new Contract({});
  const wallet = '00'.repeat(32);
  const { currentContractState } = await contract.initialState(runtime.createConstructorContext(null, wallet));
  const context = circuitId => runtime.createCircuitContext({
    circuitId,
    contractAddress: runtime.dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  });
  const maximum = (1n << 248n) - 1n;
  const zeroInput = (await contract.circuits.compare(context('compare'), 0n, 0n)).result;
  const maximumInput = (await contract.circuits.compare(context('compare'), maximum, 0n)).result;
  assert.equal(zeroInput, 0n);
  assert.equal(maximumInput, 0n);
  await assert.rejects(contract.circuits.compare(context('compare'), maximum, 1n));
  let compareAdmissionDiagnostic;
  await assert.rejects(contract.circuits.compare(context('compare'), maximum + 1n, 0n), error => {
    compareAdmissionDiagnostic = String(error);
    return true;
  });
  const compareExpectedDiagnostic = `CompactError: type error: compare argument 1 at ZeroOnlyUintMultiply.compact line 4 char 1; expected value of type Uint<0..${maximum + 1n}> but received ${maximum + 1n}n`;
  assert.equal(compareAdmissionDiagnostic, compareExpectedDiagnostic);
  const widened = (await contract.circuits.widen(context('widen'), maximum, 3n)).result;
  const widenedZero = (await contract.circuits.widen(context('widen'), maximum, 0n)).result;
  assert.equal(widened, maximum * 3n);
  assert.equal(widenedZero, 0n);
  let widenAdmissionDiagnostic;
  await assert.rejects(contract.circuits.widen(context('widen'), 0n, 4n), error => {
    widenAdmissionDiagnostic = String(error);
    return true;
  });
  const widenExpectedDiagnostic = 'CompactError: type error: widen argument 2 at ZeroOnlyUintMultiply.compact line 8 char 1; expected value of type Uint<0..4> but received 4n';
  assert.equal(widenAdmissionDiagnostic, widenExpectedDiagnostic);

  console.log(JSON.stringify({
    compiler,
    runtime: runtimePackage.version,
    sources: Object.fromEntries(names.map(name => [name, sourceSha256(name)])),
    maximum: maximum.toString(),
    zeroOnlyResultMaximum: 0,
    cases: [{ value: '0', result: zeroInput.toString() },
      { value: maximum.toString(), result: maximumInput.toString() }],
    rejectedZeroInput: '1',
    widened: widened.toString(),
    widenedZero: widenedZero.toString(),
    admission: {
      compareValue: (maximum + 1n).toString(),
      compareDiagnostic: compareAdmissionDiagnostic,
      widenFactor: '4',
      widenDiagnostic: widenAdmissionDiagnostic,
    },
    rejection: { diagnostic: rejected.diagnostic, outputDirectoryAbsent: true },
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
