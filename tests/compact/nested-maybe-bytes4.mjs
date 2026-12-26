import assert from 'node:assert/strict';
import { versionString } from '@midnightntwrk/compact-runtime-v2';
import { pureCircuits } from './compact/contract/index.js';

const compactVersion = process.argv[2];
assert.match(compactVersion, /^0\.38\.0 \(d542da7d7/);
assert.equal(versionString, '0.23.0');
const value = [1, 145, 37, 255];
const cases = [
  [false, true, false, false, [0, 0, 0, 0]],
  [true, false, true, false, [0, 0, 0, 0]],
  [true, true, true, true, value],
];
const observations = cases.map(([outer, inner, outerTag, innerTag, bytes]) => {
  const result = pureCircuits.inspect(outer, inner, Uint8Array.from(value));
  assert.deepEqual(result, {
    is_some: outerTag, value: { is_some: innerTag, value: Uint8Array.from(bytes) },
  });
  return {outer, inner, outerTag: result.is_some, innerTag: result.value.is_some,
    bytes: Array.from(result.value.value)};
});
console.log(JSON.stringify({compactVersion, runtime: versionString, value, observations}));
