import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

export const profile = 'midnight-ledger-10-zkir-4.0.0-rc.2';
export const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');

export function finalizedCall(recordPath, { label, entrypoint, source, circuit, plan }) {
  const record = JSON.parse(readFileSync(recordPath, 'utf8'));
  assert.equal(record.target, profile, 'the record is of another ledger');
  const artifact = record.artifacts?.[label];
  assert.ok(artifact, `the record has no artifact ${label}`);
  assert.equal(artifact.entrypoint, entrypoint);
  assert.equal(record.sourceSha256[source], sha256(source), 'the record is of another source');
  assert.equal(artifact.circuitSha256, sha256(circuit), 'the record is of another circuit');
  assert.equal(artifact.impactPlanSha256, sha256(plan), 'the record is of another plan');
  assert.equal(artifact.profileSha256, sha256(`profiles/${profile}-target.json`));
  for (const field of ['compilerDigest', 'manifestSha256']) {
    assert.match(artifact[field] ?? '', /^[0-9a-f]{64}$/, `the record has no valid ${field}`);
  }
  assert.match(artifact.verifierKeySha256, /^[0-9a-f]{64}$/);
  const [deployment, call] = record.transactions;
  assert.deepEqual(record.transactions.map(({ event, outcome }) => [event, outcome]),
    [['ContractDeploy', 'TxApplied'], ['ContractCall', 'TxApplied']]);
  assert.equal(call.contractAddress, deployment.contractAddress);
  assert.ok(call.height > deployment.height, 'the call is not after the deployment');
  assert.notEqual(call.stateSha256, deployment.stateSha256, 'the call changed no state');
  return { manifestSha256: artifact.manifestSha256, transactionId: call.transactionId };
}
