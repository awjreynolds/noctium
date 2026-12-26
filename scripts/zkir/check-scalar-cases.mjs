// Check raw witnesses against compiled circuits with the official ZKIR package.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {join} from 'node:path';
import {relation} from './relation.mjs';

const [directory, casesPath, ...extra] = process.argv.slice(2);
if (!directory || extra.length) {
  throw Error('Usage: node scripts/zkir/check-scalar-cases.mjs EMITTED_DIRECTORY [CASES_JSON]');
}
const defaultCases = new URL('../../tests/scalars/constraint-cases.json', import.meta.url);
const cases = JSON.parse(await readFile(casesPath ?? defaultCases, 'utf8'));
assert(cases.length > 0, 'The case file holds no case');
const circuits = new Map();
const results = [];
for (const test of cases) {
  assert.match(test.circuit, /^[A-Za-z][A-Za-z0-9]*$/);
  if (!circuits.has(test.circuit)) {
    const source = await readFile(join(directory, `${test.circuit}.zkir`), 'utf8');
    circuits.set(test.circuit, relation(source));
  }
  let failure;
  let activity;
  try { activity = await circuits.get(test.circuit).run(test); } catch (error) { failure = error; }
  assert.equal(!failure, test.accepted, `${test.id}: ${failure ?? 'invalid raw witness accepted'}`);
  if (!failure) assert.equal(activity.length, test.activityGroups, `${test.id}: activity groups`);
  results.push({id: test.id, accepted: !failure});
}
console.log(JSON.stringify({
  scope: 'raw-witness checks of Lean-generated circuits; no proof or ledger submission',
  cases: results,
}, null, 2));
