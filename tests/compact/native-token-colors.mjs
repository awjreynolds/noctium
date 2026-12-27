import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from 'node:fs';

const [compactc, runtimePath] = process.argv.slice(2);
assert.ok(compactc && runtimePath,
  'usage: node tests/compact/native-token-colors.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const runtimeDirectory = resolve(runtimePath);
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const source = join(root, 'tests/compact/NativeTokenColors.compact');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, 'native-token-colors-'));
try {
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(runtimeDirectory, runtimeLink, 'dir');
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const domain = Uint8Array.from({ length: 32 }, (_, index) => index + 1);
  const cases = [
    [domain, Uint8Array.from({ length: 32 }, (_, index) => index + 1)],
    [domain, new Uint8Array(32).fill(0xa5)],
    [new Uint8Array(32), new Uint8Array(32).fill(255)],
    [new Uint8Array(32).fill(255), new Uint8Array(32)],
  ];
  assert.deepEqual(pureCircuits.nativeTokenValue(), new Uint8Array(32));
  const results = cases.map(([separator, address]) => ({
    domain: Buffer.from(separator).toString('hex'),
    contractAddress: Buffer.from(address).toString('hex'),
    tokenColor: Buffer.from(pureCircuits.deriveTokenColor(separator, address)).toString('hex'),
  }));
  assert.equal(new Set(results.map(({ tokenColor }) => tokenColor)).size, cases.length);
  assert.deepEqual(results.map(({ tokenColor }) => tokenColor), [
    'f134d9173e664429ea3152bf6097ed6daa96b76357737c1442a008b9ce3e4d3f',
    '91592370010382a8902fc27fa786031af985768817d249f35c77b3678271cd42',
    'ee4c98312eda93944f99b1462f74552d15fe1224e31533dd4ceaf50950a547d9',
    '6290fa06dfb79c6071d8234f95bf3733d8902046bdda1c7a823655ad9c80accf',
  ]);
  console.log(JSON.stringify({
    fixture: 'NativeTokenColors', compact: compilerVersion,
    nativeToken: '00'.repeat(32), cases: results,
  }));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
