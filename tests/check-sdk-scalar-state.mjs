// node tests/check-sdk-scalar-state.mjs [--bundle DIR] [--report DIR]
// Exercise the semantic checks behind the public file pins with real Ledger 9 values.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {parseArgs} from 'node:util';
import {checkBundleIdentity, checkReportIdentity, checkTransition, decodeState, review}
  from '../scripts/proofs/check-sdk-scalar-state.mjs';

const {values} = parseArgs({options: {bundle: {type: 'string'}, report: {type: 'string'}}});
const baseline = review({...values, retained: true});
assert.equal(baseline.retainedReceiptConsistency, true);
assert.equal(baseline.receiptsAuthenticated, false);
assert.equal(baseline.currentDeploymentVerified, false);
assert.equal(baseline.releaseApproved, false);
assert.equal(baseline.auditedStateConsistency, values.report === undefined ? undefined : true);
const fixture = path => readFileSync(new URL('./witness62-public/' + path, import.meta.url));
const deploy = fixture('states/321-deploy.bin');
const call = fixture('states/321-call.bin');
const subject = JSON.parse(readFileSync(new URL('../docs/development/sdk-scalar-localnet-2026-12-17.json',
  import.meta.url)))[0].operationProfile;
const historical = JSON.parse(fixture('bundles/321-scalar.manifest.json'));
const entries = new Map(historical.entries.map(row => [row.role, row]));

let rejected = 0;
function reject(run, reason) {
  assert.throws(run, reason);
  rejected++;
}

reject(() => checkTransition(call, deploy), /total field/);
reject(() => checkTransition(deploy, deploy), /total field/);
reject(() => decodeState(call.subarray(1), 14n), Error);
reject(() => decodeState(Buffer.concat([call, Buffer.of(0)]), 14n), Error);
function mutate(change, reason) {
  const state = decodeState(call, 14n);
  change(state);
  const altered = state.serialize();
  assert.notDeepEqual(altered, new Uint8Array(call));
  reject(() => checkTransition(deploy, altered), reason);
}
mutate(state => state.setOperation('extra', state.operation('claim')), /operation set/);
mutate(state => {
  // Modify key material inside the tagged serialization, keeping the enclosing state canonical.
  const claim = state.operation('claim');
  const key = claim.verifierKey;
  key[100] ^= 1;
  claim.verifierKey = key;
  state.setOperation('claim', claim);
}, /installed verifier key/);
mutate(state => {
  const data = state.data;
  state.data = new data.constructor(data.state.arrayPush(data.state.asArray()[0]));
}, /state layout/);
mutate(state => {
  const authority = state.maintenanceAuthority;
  state.maintenanceAuthority = new authority.constructor(authority.committee, authority.threshold, authority.counter + 1n);
}, /change outside total/);

// Historical source and plan identities are not current K7 operation identities.
reject(() => checkBundleIdentity(historical, entries, subject), /source identity/);
if (values.bundle !== undefined) {
  const manifest = JSON.parse(readFileSync(join(values.bundle, 'manifest.json')));
  for (const [role, reason] of [['source', /source identity/], ['profile', /target identity/],
    ['verifierKey', /bundle verifier key/], ['plan', /plan identity/], ['circuit', /circuit identity/],
    ['witnessBinding', /witnessBinding identity/], ['witnessControl', /witnessControl identity/]]) {
    const changed = structuredClone(manifest);
    changed.entries.find(item => item.role === role).sha256 = '0'.repeat(64);
    reject(() => checkBundleIdentity(changed, entries, subject), reason);
  }
  manifest.entries.push(manifest.entries[0]);
  reject(() => checkBundleIdentity(manifest, entries, subject), /duplicate bundle role/);
}
if (values.report !== undefined) {
  const report = JSON.parse(readFileSync(join(values.report, 'proof-profile.json')));
  const check = changed => checkReportIdentity(changed, entries, subject);
  reject(() => check({...report, operation: 'TypedWitness.PairWitness.claim'}), /proof subject/);
  reject(() => check({...report, roles: report.roles.slice(1)}), /proof roles/);
  for (const [index, file, reason] of [
    [0, 'bindings/typescript/TypedWitness.ScalarWitness.claim.ts', /proof binding/],
    [1, 'TypedWitness.ScalarWitness.claim.impact.json', /proof plan/],
    [2, 'TypedWitness.ScalarWitness.claim.zkir', /proof circuit/],
    [3, 'TypedWitness.ScalarWitness.claim.witness.control.json', /proof witnessControl/],
  ]) {
    const changed = structuredClone(report);
    changed.roles[index].provenance.artifactSha256[file] = '0'.repeat(64);
    reject(() => check(changed), reason);
  }
}
console.log('ScalarWitness public states and historical receipt consistency passed. Rejected %d mutations.', rejected);
