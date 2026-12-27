// Check and optionally prove the typed helper relation and its direct equivalent.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {readFile, writeFile} from 'node:fs/promises';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {checker, prove, relation, sha256} from '../../scripts/zkir/relation.mjs';

const [directory, mode = 'check', otherVerifier] = process.argv.slice(2);
if (!directory || !['check', 'prove'].includes(mode) ||
    (mode === 'prove') !== Boolean(otherVerifier)) {
  throw Error('Usage: node tests/helpers/qualify.mjs DIRECTORY ' +
    '[check | prove VERIFIER_KEY_OF_ANOTHER_CIRCUIT]');
}
const committedHead = () => execFileSync('python3', ['-B',
  fileURLToPath(new URL('../../scripts/run_identity.py', import.meta.url)), '--commit'],
{encoding: 'utf8'}).trim();
const commit = mode === 'prove' ? committedHead() : undefined;
const witness = ({expected, secret, output}) =>
  ({private: [secret], publicInputs: [expected, output], publicReads: [expected]});
const cases = [
  {id: 'FN-NATIVE-VALID', expected: 49, secret: 7, output: 49, accepted: true},
  {id: 'FN-NATIVE-ZERO', expected: 0, secret: 0, output: 0, accepted: true},
  {id: 'FN-NATIVE-WRONG-SECRET', expected: 49, secret: 8, output: 49, accepted: false},
  {id: 'FN-NATIVE-WRONG-PUBLIC', expected: 50, secret: 7, output: 50, accepted: false},
  {id: 'FN-NATIVE-WRONG-OUTPUT', expected: 49, secret: 7, output: 50, accepted: false},
];
const evidence = {
  scope: 'scalar typed helpers and direct relation; no general compiler preservation or ledger claim',
  commit, ...checker, relations: [],
};
let directBytes;
for (const name of ['helperDirect', 'helperComposed']) {
  const source = await readFile(join(directory, `${name}.zkir`), 'utf8');
  const circuit = relation(source);
  directBytes ??= circuit.ir;
  assert.deepEqual(circuit.ir, directBytes, 'helper and direct native relations differ');
  const results = [];
  for (const test of cases) {
    let activity;
    try { activity = await circuit.run(witness(test)); } catch { activity = undefined; }
    assert.equal(activity !== undefined, test.accepted, `${name}/${test.id}`);
    if (activity) assert.equal(activity.length, 2);
    results.push({id: test.id, accepted: test.accepted});
  }
  const record = {name, k: circuit.k, sourceSha256: sha256(source),
    binarySha256: sha256(circuit.ir), cases: results};
  if (mode === 'prove') {
    const proof = await prove(circuit, witness(cases[0]),
      join(directory, `${name}.prover`), join(directory, `${name}.verifier`), otherVerifier);
    await writeFile(join(directory, `${name}.proof`), proof, {mode: 0o600});
    record.proof = {bytes: proof.length, sha256: sha256(proof), otherVerifierKeyRefused: true};
  }
  evidence.relations.push(record);
}
evidence.identicalNativeRelations = true;
if (mode === 'prove') assert.equal(committedHead(), commit, 'the checkout changed during the run');
await writeFile(join(directory, `helper-${mode}-evidence.json`),
  JSON.stringify(evidence, null, 2) + '\n');
console.log(JSON.stringify(evidence, null, 2));
