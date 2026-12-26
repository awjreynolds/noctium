import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { versionString } from '@midnightntwrk/compact-runtime-v2';
import { pureCircuits } from './compact/contract/index.js';

const compactVersion = process.argv[2];
assert.match(compactVersion, /^0\.38\.0 \(d542da7d7/);
assert.equal(versionString, '0.23.0');

const metadata = readFileSync(new URL('./compact/compiler/contract-info.json', import.meta.url));
const { circuits } = JSON.parse(metadata);
const widths = [['sha111', 111, 64], ['sha112', 112, 64],
  ['keccak135', 135, 32], ['keccak136', 136, 32]];
const bytesType = (length) => ({ 'type-name': 'Bytes', length });
assert.deepEqual(circuits, widths.map(([name, width, digestWidth]) => ({
  name, pure: true, proof: false,
  arguments: [{ name: 'payload', type: bytesType(width) }],
  'result-type': bytesType(digestWidth),
})));

const input = (width) => Uint8Array.from({ length: width }, (_, index) => index);
const observe = (entry, bytes, digestWidth, changed) => {
  const digest = pureCircuits[entry](bytes);
  assert.equal(digest.length, digestWidth);
  return { entry, input: Array.from(bytes), digest: Buffer.from(digest).toString('hex'), changed };
};
const results = [];
for (const [entry, width, digestWidth] of widths) {
  const original = input(width);
  const first = observe(entry, original, digestWidth, false);
  const changed = input(width);
  changed[width - 1] ^= 128;
  const second = observe(entry, changed, digestWidth, true);
  assert.notEqual(first.digest, second.digest);
  assert.throws(() => pureCircuits[entry](input(width - 1)), new RegExp(String(width)));
  results.push(first, second);
}
console.log(JSON.stringify({ compactVersion, runtime: versionString, layouts: circuits,
  metadataSha256: createHash('sha256').update(metadata).digest('hex'),
  results, wrongWidthRejected: true }));
