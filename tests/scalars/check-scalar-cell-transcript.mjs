import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { Zkir, check, ledger } from '../../scripts/zkir/relation.mjs';

const [circuitPath, ...extra] = process.argv.slice(2);
if (!circuitPath || extra.length) {
  throw Error('Usage: node tests/scalars/check-scalar-cell-transcript.mjs CIRCUIT.zkir');
}

const relation = Zkir.fromJson(await readFile(circuitPath, 'utf8'));
const material = { ir: relation.serialize(), proverKey: new Uint8Array(), verifierKey: new Uint8Array() };
const provider = { lookupKey: async () => material };

const empty = { value: [], alignment: [] };
const field = number => ({
  value: ledger.bigIntToValue(number),
  alignment: [{ tag: 'atom', value: { tag: 'field' } }],
});
const bytes = (number, length) => ({
  value: ledger.bigIntToValue(number),
  alignment: [{ tag: 'atom', value: { tag: 'bytes', length } }],
});
const push = (content, storage = false) => ({
  push: { storage, value: { tag: 'cell', content } },
});
const read = result => ({ popeq: { cached: false, result } });
const dup = { dup: { n: 0 } };
const targetCell = {
  idx: { cached: false, pushPath: false, path: [{ tag: 'value', value: bytes(0n, 1) }] },
};

// Start with total 10 and add delta 3. The write and committed return
// both carry 13. Change each read expectation without changing the write
// operand, public delta, or committed return.
const operations = (before, after) => [
  push(field(3n)), read(field(3n)),
  dup, targetCell, read(bytes(before, 2)),
  push(bytes(0n, 1)), push(bytes(13n, 2), true), { ins: { cached: false, n: 1 } },
  dup, targetCell, read(bytes(after, 2)),
];
const preimage = (before, after) => ledger.proofDataIntoSerializedPreimage(
  empty, field(13n), operations(before, after), [], 'noctium/scalar-cell-transcript',
);

const activity = await check(preimage(10n, 13n), provider);
assert.equal(activity.length, operations(10n, 13n).length);
const rejections = [];
for (const [name, before, after, expected] of [
  ['changed-before', 11n, 13n, /Public transcript input mismatch/],
  ['changed-after', 10n, 14n, /Communications commitment mismatch/],
]) {
  const tampered = preimage(before, after);
  await assert.rejects(() => check(tampered, provider), expected);
  rejections.push(name);
}

console.log(JSON.stringify({
  initialTotal: 10,
  delta: 3,
  committedReturn: 13,
  activityGroups: activity.length,
  honestAccepted: true,
  rejectedCases: rejections,
}));
