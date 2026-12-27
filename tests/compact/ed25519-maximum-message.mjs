import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory, resultPath] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory && resultPath,
  'usage: node tests/compact/ed25519-maximum-message.mjs <compactc-0.38.0> <compact-runtime-0.23.0> <results.json>');
const compilerVersion = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compilerVersion, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1752-ed25519-compact-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/Ed25519MaximumMessage.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const { ed25519 } = await import(pathToFileURL(resolve(runtimeDirectory,
    '../../@noble/curves/ed25519.js')).href);
  const message = Uint8Array.from({ length: 960 }, (_, index) => (19 + index * 73) & 255);
  const changedMessage = Uint8Array.from(message);
  changedMessage[959] ^= 1;
  const seed = createHash('sha256').update('Noctium issue 1752 public synthetic Ed25519 seed').digest();
  // The host library signs independently of either verifier.
  const publicKey = ed25519.getPublicKey(seed);
  const signatureBytes = ed25519.sign(message, seed);
  assert.equal(ed25519.verify(signatureBytes, message, publicKey), true);
  assert.equal(ed25519.verify(signatureBytes, changedMessage, publicKey), false);
  const hex = (value) => Buffer.from(value).toString('hex');
  const point = (value) => ed25519.Point.fromHex(hex(value)).toAffine();
  const scalar = (value) => BigInt(`0x${Buffer.from(value).reverse().toString('hex')}`);
  const signature = { r: point(signatureBytes.slice(0, 32)), s: scalar(signatureBytes.slice(32)) };
  const key = point(publicKey);
  assert.equal(pureCircuits.verifyMaximumMessage(message, signature, key), true);
  assert.equal(pureCircuits.verifyMaximumMessage(changedMessage, signature, key), false);

  // Compact admits 961 bytes. This is a separate observation from Noctium's source limit.
  const beyondMessage = Uint8Array.from({ length: 961 }, (_, index) => (19 + index * 73) & 255);
  const beyondSignatureBytes = ed25519.sign(beyondMessage, seed);
  const beyondSignature = {
    r: point(beyondSignatureBytes.slice(0, 32)),
    s: scalar(beyondSignatureBytes.slice(32)),
  };
  assert.equal(pureCircuits.verifyBeyondNoctiumMaximum(beyondMessage, beyondSignature, key), true);

  const result = {
    compiler: compilerVersion,
    runtime: runtimePackage.version,
    seedDerivation: 'SHA-256 of Noctium issue 1752 public synthetic Ed25519 seed',
    messageDerivation: 'byte[i] = (19 + 73*i) mod 256, i = 0..959',
    message: hex(message), changedMessage: hex(changedMessage),
    key: hex(publicKey), r: hex(signatureBytes.slice(0, 32)), s: hex(signatureBytes.slice(32)),
    valid: true, changedValid: false,
    compact961Admitted: true,
    compact961Message: hex(beyondMessage),
    compact961R: hex(beyondSignatureBytes.slice(0, 32)),
    compact961S: hex(beyondSignatureBytes.slice(32)),
    compact961Valid: true,
    sourceSha256: createHash('sha256').update(readFileSync(source)).digest('hex'),
    compactArtifactSha256: createHash('sha256').update(readFileSync(join(generated, 'contract/index.js'))).digest('hex'),
  };
  const fixture = JSON.parse(readFileSync(join(root, 'tests/fixtures/ed25519-maximum-message.json')));
  const digest = (value) => createHash('sha256').update(value).digest('hex');
  assert.equal(digest(message), fixture.messageSha256);
  assert.equal(digest(changedMessage), fixture.changedMessageSha256);
  assert.equal(digest(beyondMessage), fixture.compact961MessageSha256);
  for (const field of ['message', 'changedMessage', 'key', 'r', 's', 'compact961Message']) {
    assert.equal(result[field], fixture[field]);
  }
  assert.equal(result.compact961R, fixture.compact961R);
  assert.equal(result.compact961S, fixture.compact961S);
  assert.equal(result.sourceSha256, fixture.compactSourceSha256);
  assert.equal(result.compactArtifactSha256, fixture.compactArtifactSha256);
  writeFileSync(resultPath, JSON.stringify(result, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
