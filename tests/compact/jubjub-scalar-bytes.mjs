import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const order = 6554484396890773809930967563523245729705921265872317281365359162392183254199n;
const bytes = value => Uint8Array.from({ length: 32 },
  (_, index) => Number((value >> BigInt(index * 8)) & 255n));

await withCompact('jubjub-scalar-bytes', async ({ accepted, refused, load }) => {
  const { pureCircuits } = await load(accepted('casts',
    'export pure circuit encode(x: JubjubScalar): Bytes<32> { return x as Bytes<32>; }'
    + 'export pure circuit decode(x: Bytes<32>): JubjubScalar { return x as JubjubScalar; }'));
  for (const value of [0n, 7n, order - 1n]) {
    assert.deepEqual(pureCircuits.encode(value), bytes(value));
    assert.equal(pureCircuits.decode(bytes(value)), value);
  }
  const reduced = [[order, 0n], [order + 7n, 7n], [2n ** 256n - 1n, (2n ** 256n - 1n) % order]];
  for (const [value, expected] of reduced) {
    assert.equal(pureCircuits.decode(bytes(value)), expected);
  }
  refused('narrow',
    'export pure circuit f(x: Bytes<31>): JubjubScalar { return x as JubjubScalar; }',
    'cannot cast from type Bytes<31> to type JubjubScalar');
  return { roundTrips: 3, reduced: reduced.map(([, expected]) => String(expected)) };
});
