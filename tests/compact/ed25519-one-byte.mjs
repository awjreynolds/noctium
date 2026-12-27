import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory, resultPath] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory && resultPath,
  'usage: node tests/compact/ed25519-one-byte.mjs <compactc-0.38.0> <compact-runtime-0.23.0> <results.json>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1634-ed25519-compact-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/Ed25519OneByte.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const { ed25519 } = await import(pathToFileURL(resolve(runtimeDirectory,
    '../../@noble/curves/ed25519.js')).href);
  const point = (hex) => ed25519.Point.fromHex(hex).toAffine();
  const scalar = (hex) => BigInt(`0x${Buffer.from(hex, 'hex').reverse().toString('hex')}`);
  // RFC 8032 section 7.1, test 2. R and S are the two signature halves.
  const signature = {
    r: point('92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da'),
    s: scalar('085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00'),
  };
  const key = point('3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c');
  assert.equal(pureCircuits.verifyOneByte(new Uint8Array([0x72]), signature, key), true);
  assert.equal(pureCircuits.verifyOneByte(new Uint8Array([0x73]), signature, key), false);

  // The existing empty-message vector is a control for the same helper.
  const emptySignature = {
    r: point('e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155'),
    s: scalar('5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b'),
  };
  const emptyKey = point('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a');
  assert.equal(pureCircuits.verifyEmpty(new Uint8Array(), emptySignature, emptyKey), true);
  writeFileSync(resultPath, JSON.stringify({
    compiler: compilerVersion, runtime: runtimePackage.version,
    message: '72', changedMessage: '73',
    r: '92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da',
    s: '085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00',
    key: '3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c',
    valid: true, changedValid: false, emptyControl: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
