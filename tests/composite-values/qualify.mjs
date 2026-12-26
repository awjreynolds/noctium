// Check and optionally prove the aggregate relation. This is not ledger acceptance.
import assert from 'node:assert/strict';
import {readFile, writeFile} from 'node:fs/promises';
import {join} from 'node:path';
import {checker, prove, relation, sha256} from '../../scripts/zkir/relation.mjs';

const [directory, mode = 'check', otherVerifier] = process.argv.slice(2);
if (!directory || !['check', 'prove'].includes(mode) ||
    (mode === 'prove') !== Boolean(otherVerifier)) {
  throw Error('Usage: node tests/composite-values/qualify.mjs DIRECTORY ' +
    '[check | prove VERIFIER_KEY_OF_ANOTHER_CIRCUIT]');
}
const json = async path => JSON.parse(await readFile(path, 'utf8'));
const fixture = name => new URL(`../../runtime/tests/fixtures/aggregates/${name}`, import.meta.url);
const source = await readFile(join(directory, 'aggregate.zkir'), 'utf8');
const circuit = relation(source);
const cases = await json(join(directory, 'cases.json'));
const nativeSchema = await json(join(directory, 'native-schema.json'));
assert.deepEqual(nativeSchema, await json(fixture('schema.json')),
  'native and host schema traversal differ');
assert.deepEqual(cases[0].private.slice(0, -1), await json(fixture('leaves.json')),
  'native and host leaf order differs');

const results = [];
for (const test of cases) {
  let failure;
  let activity;
  try { activity = await circuit.run(test); } catch (error) { failure = error; }
  assert.equal(!failure, test.accepted,
    `${test.id}: ${failure?.message ?? 'invalid witness accepted'}`);
  if (!failure) assert.equal(activity.length, test.activityGroups, test.id);
  results.push({id: test.id, accepted: !failure});
}
// Separately change the Impact-bound output sequence, leaving public inputs valid.
const changed = {...cases[0], publicInputs: [...cases[0].publicInputs]};
changed.publicInputs[changed.publicReads.length] = '201';
await assert.rejects(() => circuit.run(changed));
results.push({id: 'TYV-CHANGED-BOUND-OUTPUT', accepted: false});

const evidence = {
  scope: 'typed backend standalone aggregate relation; no ledger acceptance',
  ...checker, k: circuit.k, sourceSha256: sha256(source), binarySha256: sha256(circuit.ir),
  schemaSha256: sha256(JSON.stringify(nativeSchema)), hostSchemaAndLeafOrderMatch: true,
  cases: results,
};
if (mode === 'prove') {
  const proof = await prove(circuit, cases[0],
    join(directory, 'aggregate.prover'), join(directory, 'aggregate.verifier'), otherVerifier);
  await writeFile(join(directory, 'aggregate.proof'), proof, {mode: 0o600});
  evidence.proof = {bytes: proof.length, sha256: sha256(proof), otherVerifierKeyRefused: true};
  await writeFile(join(directory, 'qualification.json'), JSON.stringify(evidence, null, 2) + '\n');
}
console.log(JSON.stringify(evidence, null, 2));
