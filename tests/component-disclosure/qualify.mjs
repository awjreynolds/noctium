// Check and optionally prove the compiled component and helper relation.
import assert from 'node:assert/strict';
import {readFile, writeFile} from 'node:fs/promises';
import {join} from 'node:path';
import {checker, prove, relation, sha256} from '../../scripts/zkir/relation.mjs';

const [directory, mode = 'check', otherVerifier] = process.argv.slice(2);
if (!directory || !['check', 'prove'].includes(mode) ||
    (mode === 'prove') !== Boolean(otherVerifier)) {
  throw Error('Usage: node tests/component-disclosure/qualify.mjs ARTIFACTS ' +
    '[check | prove VERIFIER_KEY_OF_ANOTHER_CIRCUIT]');
}
const circuit = relation(await readFile(join(directory, 'componentRelease.zkir'), 'utf8'));
const honest = {
  private: ['9', '11', '13'], // payload.balance, payload.nonce, provider witness
  publicInputs: ['9', '13'], // result.balance and result.nonce
  publicReads: [],
};
assert.equal((await circuit.run(honest)).length, 1);
await assert.rejects(() => circuit.run({...honest, publicInputs: ['10', '13']}));
await assert.rejects(() => circuit.run({...honest, publicInputs: ['9', '14']}));
await assert.rejects(() => circuit.run({...honest, private: ['9', '11', '14']}));

const evidence = {
  scope: 'disclosed composite result through a source helper and provider input; no ledger acceptance',
  ...checker,
  relationK: circuit.k,
  relationSha256: sha256(circuit.ir),
  checkerAccepted: true,
  tamperedPublicOutputRejected: true,
  changedProviderWitnessRejected: true,
};
if (mode === 'prove') {
  const proof = await prove(circuit, honest,
    join(directory, 'componentRelease.prover'), join(directory, 'componentRelease.verifier'),
    otherVerifier);
  await writeFile(join(directory, 'componentRelease.proof'), proof, {mode: 0o600});
  evidence.proof = {bytes: proof.length, sha256: sha256(proof), otherVerifierKeyRefused: true};
  await writeFile(join(directory, 'component-disclosure-evidence.json'),
    JSON.stringify(evidence, null, 2) + '\n');
}
console.log(JSON.stringify(evidence, null, 2));
