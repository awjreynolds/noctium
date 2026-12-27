// Prove one valid witness for a generic specialization with the local proof server.
import assert from 'node:assert/strict';
import {readFile, writeFile} from 'node:fs/promises';
import {join, resolve, sep} from 'node:path';
import {fileURLToPath} from 'node:url';
import {prove, relation, sha256} from '../../scripts/zkir/relation.mjs';

const witnesses = {
  genericAddSmall: {private: ['7', '8'], publicInputs: ['15', '15'], publicReads: ['15']},
  genericAddWide: {private: ['100', '155'], publicInputs: ['255', '255'], publicReads: ['255']},
};
const [artifacts, name = 'genericAddSmall'] = process.argv.slice(2);
if (!artifacts || !Object.hasOwn(witnesses, name)) {
  throw Error('Usage: node tests/generics/prove-native.mjs OUTPUT_DIRECTORY ' +
    '[genericAddSmall|genericAddWide]');
}
const other = Object.keys(witnesses).find(key => key !== name);
const directory = resolve(artifacts);
const repository = resolve(fileURLToPath(new URL('../..', import.meta.url)));
assert.ok(directory.startsWith(join(repository, 'build') + sep) ||
  !(directory + sep).startsWith(repository + sep),
  'the proof output directory must be under build/ or outside the repository');
const circuit = relation(await readFile(join(directory, `${name}.zkir`), 'utf8'));
assert.equal((await circuit.run(witnesses[name])).length, 2,
  'both public input and result impacts must match');
const proof = await prove(circuit, witnesses[name],
  ...[`${name}.prover`, `${name}.verifier`, `${other}.verifier`]
    .map(file => join(directory, 'keys', file)));
await writeFile(join(directory, `${name}.proof`), proof, {mode: 0o600});
console.log(JSON.stringify({circuit: name, k: circuit.k, proofBytes: proof.length,
  proofSha256: sha256(proof), otherVerifierKeyRefused: true}));
