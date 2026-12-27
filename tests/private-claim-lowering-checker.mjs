// Qualify the official checker on the compiled claim. The compiler, model and proofs are Lean.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtemp, readFile, rm, writeFile} from 'node:fs/promises';
import {statSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
const [artifactPath, nativeCli, ...extra] = process.argv.slice(2);
if (!artifactPath || extra.length) {
  throw Error('Usage: node tests/private-claim-lowering-checker.mjs claimRelation.zkir [ZKIR_CLI]');
}
const params = process.env.MIDNIGHT_PP;
if (nativeCli && (!params || !statSync(params, {throwIfNoEntry: false})?.isDirectory())) {
  throw Error('set MIDNIGHT_PP to the verified proving parameter directory');
}
const {checker, ledger, prove, relation, sha256} = await import('../scripts/zkir/relation.mjs');
const field = {tag: 'atom', value: {tag: 'field'}};
const hash = values => ledger.valueToBigInt(
  ledger.transientHash(values.map(() => field), values.flatMap(ledger.bigIntToValue)));
const secret = 42n, campaign = 9n, sibling0 = 17n, sibling1 = 23n;
const leaf = hash([1n, secret, campaign]);
const node = hash([2n, leaf, sibling0]);
const root = hash([2n, sibling1, node]);
const nullifier = hash([3n, secret, campaign]);
const source = await readFile(artifactPath);
const artifact = JSON.parse(source);
assert.equal(artifact.instructions.length, 27);
assert.equal(artifact.do_communications_commitment, false);
const base = {private: [secret, sibling0, sibling1, 0n, 1n],
  publicReads: [root, campaign, nullifier], publicInputs: [root, campaign, nullifier, nullifier]};
const fixture = (id, changes = {}, accepted = false, circuit = artifact) => ({id, ...structuredClone(base), ...changes, accepted, circuit});
const missing = structuredClone(artifact);
missing.instructions = missing.instructions.filter(op => !(op.op === 'assert' && op.cond === '%v7'));
const swapped = structuredClone(artifact);
const selector = swapped.instructions.find(op => op.output === '%v1');
[selector.a, selector.b] = [selector.b, selector.a];
const swappedRoot = hash([2n, sibling1, hash([2n, sibling0, sibling0])]);
const cases = [
  fixture('valid-source-claim', {}, true),
  fixture('wrong-direction', {private: [secret, sibling0, sibling1, 1n, 1n]}),
  fixture('non-boolean-direction', {private: [secret, sibling0, sibling1, 2n, 1n]}),
  fixture('wrong-root', {publicReads: [root + 1n, campaign, nullifier], publicInputs: [root + 1n, campaign, nullifier, nullifier]}),
  fixture('wrong-nullifier', {publicReads: [root, campaign, nullifier + 1n], publicInputs: [root, campaign, nullifier + 1n, nullifier + 1n]}),
  fixture('wrong-final-impact-return', {publicInputs: [root, campaign, nullifier, nullifier + 1n]}),
  fixture('missing-root-assert-admits-wrong-root', {publicReads: [root + 1n, campaign, nullifier], publicInputs: [root + 1n, campaign, nullifier, nullifier]}, true, missing),
  fixture('swapped-path-rejects-original-witness', {}, false, swapped),
  fixture('swapped-path-admits-different-relation', {publicReads: [swappedRoot, campaign, nullifier], publicInputs: [swappedRoot, campaign, nullifier, nullifier]}, true, swapped),
];
const results = [];
for (const test of cases) {
  const circuit = relation(JSON.stringify(test.circuit));
  let failure;
  let activity;
  try { activity = await circuit.run(test); } catch (error) { failure = error; }
  assert.equal(!failure, test.accepted, `${test.id}: ${failure ?? 'unexpected acceptance'}`);
  results.push({id: test.id, checkerAccepted: !failure, impactGroups: activity?.length,
    error: failure ? String(failure.message ?? failure) : undefined});
}
let proof;
if (nativeCli) {
  const directory = await mkdtemp(join(tmpdir(), 'noctium-lowering-prover-'));
  try {
    const keys = async (name, text) => {
      const input = join(directory, `${name}.zkir`);
      await writeFile(input, text);
      execFileSync(resolve(nativeCli), ['compile', input, `${input}.prover`, `${input}.verifier`],
        {stdio: 'pipe', timeout: 120_000,
          env: {...process.env, MIDNIGHT_PP: resolve(params), MIDNIGHT_PARAM_SOURCE: 'file:///unavailable/'}});
      return [`${input}.prover`, `${input}.verifier`];
    };
    const [, otherVerifier] = await keys('swapped', JSON.stringify(swapped));
    const bytes = await prove(relation(source.toString()), cases[0],
      ...await keys('claim', source), otherVerifier);
    proof = {nativeKeygenSucceeded: true, otherVerifierKeyRefused: true, proofBytes: bytes.length,
      proofSha256: sha256(bytes)};
  } finally { await rm(directory, {recursive: true, force: true}); }
}
const run = JSON.parse(execFileSync('python3', ['-B',
  fileURLToPath(new URL('../scripts/run_identity.py', import.meta.url)),
  resolve(artifactPath, '../noctium.json')]));
console.log(JSON.stringify({
  scope: 'official checker on the claim; no ledger call, byte certificate or witness soundness proof',
  ...checker,
  artifactSha256: sha256(source),
  outputBinding: 'Final Impact authenticates the returned nullifier. ' +
    'Standalone Output alone is a host observation.',
  publicDevelopmentFixture: {secret: String(secret), campaign: String(campaign),
    siblings: [String(sibling0), String(sibling1)], directions: [0, 1], leaf: String(leaf),
    node: String(node), root: String(root), nullifier: String(nullifier)},
  cases: results, proof, run,
}, null, 2));
