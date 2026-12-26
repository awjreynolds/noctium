import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';

const [compactc, runtimeDirectory] = process.argv.slice(2);
assert.ok(compactc && runtimeDirectory,
  'usage: node tests/compact/jubjub-schnorr-1020.mjs <compactc-0.38.0> <compact-runtime-0.23.0>');
const compact = execFileSync(compactc, ['--version'], { encoding: 'utf8' }).trim();
assert.match(compact, /^0\.38\.0 \(d542da7d7/);
const runtimePackage = JSON.parse(readFileSync(join(runtimeDirectory, 'package.json'), 'utf8'));
assert.equal(runtimePackage.version, '0.23.0');

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const experiments = join(root, 'build/experiments');
mkdirSync(experiments, { recursive: true });
const scratch = mkdtempSync(join(experiments, '1784-jubjub-schnorr-1020-'));
try {
  const source = join(root, 'tests/compact/JubjubSchnorr1020.compact');
  const generated = join(scratch, 'compact');
  const compile = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', source, generated], { encoding: 'utf8' });
  assert.equal(compile.status, 0, compile.stderr || compile.stdout);
  const runtimeLink = join(generated, 'node_modules/@midnightntwrk/compact-runtime-v2');
  mkdirSync(dirname(runtimeLink), { recursive: true });
  symlinkSync(resolve(runtimeDirectory), runtimeLink, 'dir');

  const runtime = await import(pathToFileURL(join(runtimeDirectory, 'dist/index.js')).href);
  const { JUBJUB_SCALAR_MODULUS: order } = await import(pathToFileURL(join(runtimeDirectory,
    'dist/constants.js')).href);
  const { pureCircuits } = await import(pathToFileURL(join(generated, 'contract/index.js')).href);
  const messages = Array.from({ length: 1020 }, (_, index) => BigInt(index + 1));
  const changed = messages.slice();
  changed[1019] = 1021n;
  const signingKey = 3n;
  const nonce = 5n;
  const key = runtime.jubjubSchnorrVerifyingKey(signingKey);
  const announcement = runtime.jubjubSchnorrVerifyingKey(nonce);
  const challenge = runtime.transientHash(
    new runtime.CompactTypeVector(1024, runtime.CompactTypeField),
    [announcement.x, announcement.y, key.x, key.y, ...messages],
  ) % order;
  const signature = { announcement, response: (nonce + challenge * signingKey) % order };
  assert.equal(pureCircuits.verifySchnorr(messages, signature, key), true);
  assert.equal(pureCircuits.verifySchnorr(changed, signature, key), false);
  const normalized = point => ({ x: String(point.x), y: String(point.y) });
  const messageValues = messages.map(String);

  const largerSource = join(scratch, 'JubjubSchnorr1021.compact');
  writeFileSync(largerSource, readFileSync(source, 'utf8').replaceAll('1020', '1021'));
  const larger = spawnSync(compactc, ['--feature-ledger-10', '--skip-zk', largerSource, join(scratch, 'larger')],
    { encoding: 'utf8' });
  assert.equal(larger.status, 0, 'pinned Compact source rejected Vector<1021, Field>');

  console.log(JSON.stringify({
    fixture: 'JubjubSchnorr1020.verifySchnorr', compact, runtime: runtimePackage.version,
    signingKey: String(signingKey), nonce: String(nonce),
    messages: messageValues,
    messageJsonSha256: createHash('sha256').update(JSON.stringify(messageValues)).digest('hex'),
    changedLast: String(changed[1019]),
    key: normalized(key), announcement: normalized(announcement),
    response: String(signature.response), valid: true, changedValid: false,
    compactAdmits1021Source: true,
  }, null, 2));
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
