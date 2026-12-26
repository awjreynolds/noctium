import assert from 'node:assert/strict';
import { withCompact } from './support/compiler.mjs';

const pure = (type, body = 'return x;') => `export pure circuit f(x: ${type}): ${type} { ${body} }`;

await withCompact('value-limits', async ({ accepted, refused, load }) => {
  const { pureCircuits } = await load(accepted('widest', pure('Uint<248>')));
  assert.equal(pureCircuits.f(2n ** 248n - 1n), 2n ** 248n - 1n);
  assert.throws(() => pureCircuits.f(2n ** 248n), /Uint<0\.\.4523/);
  accepted('widest-range', pure(`Uint<0..${2n ** 248n}>`));
  accepted('longest-bytes', pure('Bytes<16777216>'));
  accepted('longest-vector', pure('Vector<16777216, Field>'));
  accepted('loop', 'export ledger count: Counter;'
    + 'export circuit f(): [] { for (const i of 0..4096) { count += 1; } }');
  accepted('high-loop', 'export pure circuit f(): [] { for (const i of 16777217..16777219) {} }');
  refused('wide', pure('Uint<249>'), 'Uint width 249 exceeds the maximum Uint width 248');
  refused('wide-range', pure(`Uint<0..${2n ** 248n + 1n}>`), 'exceeds the limit of');
  refused('long-bytes', pure('Bytes<16777217>'), 'exceeds the maximum supported length 16777216');
  refused('long-vector', pure('Vector<16777217, Field>'),
    'exceeds the maximum supported length 16777216');
  refused('long-loop', 'export pure circuit f(): [] { for (const i of 0..16777217) {} }',
    'exceeds the maximum vector size 16777216');
  return { uintBits: 248, elements: 16777216, loopCompiled: 4096, refused: 5 };
});
