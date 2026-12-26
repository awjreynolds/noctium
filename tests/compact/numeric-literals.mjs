import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const largestUint = 256n ** 31n - 1n;
const largestField =
  52435875175126190479447740508185965837690552500527637822603658699938581184512n;
const field = literal => `export pure circuit value(): Field { return ${literal} as Field; }`;

await withCompact('numeric-literals', async ({ accepted, refused, load }) => {
  const values = [['7091', 7091n], ['0x8f0a', 36618n], ['0X8F0A', 36618n], ['0o5073', 2619n],
    ['0b1101001', 105n], [String(largestUint), largestUint],
    [String(largestUint + 1n), largestUint + 1n], [String(largestField), largestField]];
  for (const [index, [literal, expected]] of values.entries()) {
    const { pureCircuits } = await load(accepted(`accepted${index}`, field(literal)));
    assert.equal(pureCircuits.value(), expected, literal);
  }
  refused('leading-zero', field('007'), 'leading 0 must be followed by');
  refused('separator', field('1_000'), 'parse error: found "_000"');
  refused('past-the-field', field(largestField + 1n), 'is out of Field range');
  refused('past-every-uint', `export pure circuit value(): Field { return ${largestUint + 1n}; }`,
    'is larger than the largest representable Uint');

  const text = 'export pure circuit exact(): Bytes<4> { return "a\\n\\u00e9"; }'
    + 'export pure circuit padded(): Bytes<5> { return pad(5, \'abc\'); }'
    + 'export pure circuit empty(): Bytes<2> { return pad(2, \'\'); }';
  const { pureCircuits } = await load(accepted('text', text));
  assert.deepEqual([...pureCircuits.exact()], [97, 10, 0xc3, 0xa9]);
  assert.deepEqual([...pureCircuits.padded()], [97, 98, 99, 0, 0]);
  assert.deepEqual([...pureCircuits.empty()], [0, 0]);
  refused('short-pad', 'export pure circuit value(): Bytes<2> { return pad(2, \'abc\'); }',
    'cannot pad "abc" to length 2');
  return { values: values.map(([literal]) => literal), refused: 5 };
});
