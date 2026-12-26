import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory, resultPath] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory && resultPath,
  'usage: node tests/compact/jubjub-schnorr-identity.mjs <compactc-0.38.0> <runtime-0.23.0> <results.json>');
const compiler = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compiler, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1630-schnorr-compact-'));
try {
  const generated = join(scratch, 'compact');
  const source = join(root, 'tests/compact/JubjubSchnorrIdentity.compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { JUBJUB_SCALAR_MODULUS: order } = await import(pathToFileURL(join(runtimeDirectory,
    'dist/constants.js')).href);
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const key = runtime.jubjubSchnorrVerifyingKey(3n);
  const messages = [11n, 22n];
  const changed = [12n, 22n];
  const signatureFor = (nonce) => {
    const announcement = runtime.jubjubSchnorrVerifyingKey(nonce);
    const challenge = runtime.transientHash(
      new runtime.CompactTypeVector(6, runtime.CompactTypeField),
      [announcement.x, announcement.y, key.x, key.y, ...messages],
    ) % order;
    return { announcement, response: (nonce + challenge * 3n) % order };
  };
  const normalized = (point) => ({ x: String(point.x), y: String(point.y) });
  const cases = [
    ['retained-public', 5n],
    ['identity-announcement', 0n],
  ].map(([id, nonce]) => {
    const signature = signatureFor(nonce);
    assert.equal(pureCircuits.verify(messages, signature, key), true, id);
    assert.equal(pureCircuits.verify(changed, signature, key), false, id);
    // This compiler reduces the response, so response + order is another encoding that verifies.
    const reduced = { ...signature, response: signature.response + order };
    assert.equal(pureCircuits.verify(messages, reduced, key), true, id);
    return {
      id, messages: messages.map(String), changed: changed.map(String),
      key: normalized(key), announcement: normalized(signature.announcement),
      response: String(signature.response), reducedResponse: String(reduced.response),
      valid: true, changedValid: false,
    };
  });
  const identityKey = runtime.jubjubSchnorrVerifyingKey(0n);
  assert.deepEqual(normalized(identityKey), { x: '0', y: '1' });
  assert.throws(() => pureCircuits.verify(messages, signatureFor(5n), identityKey), /identity/i);
  writeFileSync(resultPath, JSON.stringify({
    compiler, runtime: runtimePackage.version, cases, identityPublicKeyRejected: true,
    reducedResponseAccepted: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
