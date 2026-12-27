import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import test from 'node:test';
import { finalizedCall, profile, sha256 } from './finalized-call.mjs';

const source = 'tests/NativeCaller.lean';
const [circuit, plan] = ['tests/compact/Caller.compact', 'tests/compact/Checkpoint.compact'];
const operation = { label: 'lookup', entrypoint: 'NativeCaller.lookup', source, circuit, plan };
const step = (event, height, state) => ({ event, outcome: 'TxApplied', height,
  contractAddress: 'aa'.repeat(32), transactionId: `${height}`.repeat(64), stateSha256: state.repeat(64) });
const record = () => ({
  target: profile,
  sourceSha256: { [source]: sha256(source) },
  artifacts: { lookup: { entrypoint: operation.entrypoint, manifestSha256: 'b'.repeat(64),
    compilerDigest: 'd'.repeat(64),
    circuitSha256: sha256(circuit), impactPlanSha256: sha256(plan),
    profileSha256: sha256(`profiles/${profile}-target.json`), verifierKeySha256: 'c'.repeat(64) } },
  transactions: [step('ContractDeploy', 4, '1'), step('ContractCall', 7, '2')],
});

function check(change) {
  mkdirSync('build/experiments', { recursive: true });
  const directory = mkdtempSync('build/experiments/finalized-call-');
  try {
    const value = record();
    change(value);
    writeFileSync(join(directory, 'record.json'), JSON.stringify(value));
    return finalizedCall(join(directory, 'record.json'), operation);
  } finally {
    rmSync(directory, { recursive: true });
  }
}

test('a record of the current ledger gives its call', () => {
  assert.deepEqual(check(() => {}), { manifestSha256: 'b'.repeat(64), transactionId: '7'.repeat(64) });
});

const refused = {
  'a Ledger 9 record': [(r) => { r.target = 'midnight-ledger-9-zkir-3.2.1'; }, /another ledger/],
  'another operation': [(r) => { r.artifacts = { other: r.artifacts.lookup }; }, /no artifact lookup/],
  'another entry point': [(r) => { r.artifacts.lookup.entrypoint = 'NativeCaller.other'; }, /NativeCaller\.other/],
  'another source': [(r) => { r.sourceSha256[source] = '0'.repeat(64); }, /another source/],
  'another circuit': [(r) => { r.artifacts.lookup.circuitSha256 = '0'.repeat(64); }, /another circuit/],
  'another plan': [(r) => { r.artifacts.lookup.impactPlanSha256 = '0'.repeat(64); }, /another plan/],
  'another profile file': [(r) => { r.artifacts.lookup.profileSha256 = '0'.repeat(64); }, /strictly equal/],
  'no compiler digest': [(r) => { delete r.artifacts.lookup.compilerDigest; }, /^the record has no valid compilerDigest$/],
  'a compiler digest of another length': [(r) => { r.artifacts.lookup.compilerDigest = 'd'.repeat(40); },
    /^the record has no valid compilerDigest$/],
  'no manifest digest': [(r) => { delete r.artifacts.lookup.manifestSha256; }, /^the record has no valid manifestSha256$/],
  'no verifier key': [(r) => { delete r.artifacts.lookup.verifierKeySha256; }, /string/],
  'no call': [(r) => { r.transactions.pop(); }, /deep-equal/],
  'a failed call': [(r) => { r.transactions[1].outcome = 'TxPartialSuccess'; }, /deep-equal/],
  'a call of another contract': [(r) => { r.transactions[1].contractAddress = 'dd'.repeat(32); }, /strictly equal/],
  'a call before the deployment': [(r) => { r.transactions[1].height = 3; }, /not after the deployment/],
  'a call in the block of the deployment': [(r) => { r.transactions[1].height = 4; }, /not after the deployment/],
  'a call that changes no state': [(r) => { r.transactions[1].stateSha256 = '1'.repeat(64); }, /changed no state/],
};
for (const [name, [change, message]] of Object.entries(refused)) {
  test(`${name} is refused`, () => assert.throws(() => check(change), { message }));
}
