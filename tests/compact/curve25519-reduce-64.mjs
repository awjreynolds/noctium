import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/curve25519-reduce-64.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimeDirectory = resolve(runtimePath);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.name, '@midnightntwrk/compact-runtime-v2');
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/Curve25519Reduce64.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'curve25519-reduce-64-'));
try {
  const generated = join(scratch, 'compact');
  const compiled = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compiled.status, 0, 'Compact compilation failed:\n' + (compiled.stderr || compiled.stdout));
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { createCircuitContext, createConstructorContext, dummyContractAddress } = await import(
    pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href,
  );
  const { Contract } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const wallet = '00'.repeat(32);
  const contract = new Contract({});
  const { currentContractState } = await contract.initialState(createConstructorContext(null, wallet));
  const invoke = input => contract.circuits.reduce(createCircuitContext({
    circuitId: 'reduce',
    contractAddress: dummyContractAddress(),
    coinPublicKeyOrZswapState: wallet,
    contractState: currentContractState.data,
    privateState: null,
  }), input);

  const modulus = (1n << 252n) + 27742317777372353535851937790883648493n;
  const asInteger = bytes => bytes.reduceRight((value, byte) => (value << 8n) + BigInt(byte), 0n);
  const littleEndian32 = value => Uint8Array.from({ length: 32 }, (_, index) =>
    Number((value >> (8n * BigInt(index))) & 255n));
  const cases = [
    ['zero', new Uint8Array(64)],
    ['allFf', new Uint8Array(64).fill(255)],
    ['highByte', Uint8Array.from({ length: 64 }, (_, index) => Number(index === 32))],
  ];
  const rows = {};
  for (const [name, input] of cases) {
    const { result } = await invoke(input);
    const expected = littleEndian32(asInteger(input) % modulus);
    assert.deepEqual(result, expected);
    rows[name] = {
      inputHex: Buffer.from(input).toString('hex'),
      resultHex: Buffer.from(result).toString('hex'),
    };
  }
  assert.equal(rows.allFf.resultHex,
    '000f9c44e31106a447938568a71b0ed065bef517d273ecce3d9a307c1b419903');
  await assert.rejects(invoke(new Uint8Array(63)), /length|size|64|bytes/i);
  console.log(JSON.stringify({
    fixture: 'Curve25519Reduce64',
    compact: compilerVersion,
    runtime: runtimePackage.version,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    scalarModulusDecimal: modulus.toString(),
    cases: rows,
    shortInputRejected: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
