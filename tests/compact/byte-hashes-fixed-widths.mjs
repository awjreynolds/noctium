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
const bytesType = (length) => ({ 'type-name': 'Bytes', length });
const output = { 'type-name': 'Tuple', types: [bytesType(64), bytesType(32)] };
const widths = [['hashEmpty', 0], ['hash31', 31], ['hash32', 32], ['hash33', 33]];
assert.deepEqual(circuits, widths.map(([name, length]) => ({
  name, pure: true, proof: false, arguments: [{name: 'payload', type: bytesType(length)}],
  'result-type': output,
})));

const input = (width) => Uint8Array.from({ length: width }, (_, index) => index);
const observe = (entry, bytes) => {
  const [sha, keccak] = pureCircuits[entry](bytes);
  assert.equal(sha.length, 64);
  assert.equal(keccak.length, 32);
  return {entry, input: Array.from(bytes), sha: Buffer.from(sha).toString('hex'),
    keccak: Buffer.from(keccak).toString('hex')};
};
const results = widths.map(([entry, width]) => observe(entry, input(width)));
const changed = input(33);
changed[32] ^= 128;
const changedResult = observe('hash33', changed);
assert.notEqual(changedResult.sha, results[3].sha);
assert.notEqual(changedResult.keccak, results[3].keccak);
assert.throws(() => observe('hash33', input(32)), /33/);

console.log(JSON.stringify({compactVersion, runtime: versionString, layouts: circuits,
  metadataSha256: createHash('sha256').update(metadata).digest('hex'),
  results: [...results, changedResult], wrongWidthRejected: true}));
