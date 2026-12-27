import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {parseArgs} from 'node:util';
import {checkBundleIdentity, checkReportIdentity, checkTransition, decodeState, review, states}
  from '../scripts/proofs/check-sdk-scalar-state.mjs';

const {values} = parseArgs({options: {bundle: {type: 'string'}, report: {type: 'string'}}});
const op = 'TypedWitness.ScalarWitness.claim';
const profile = 'midnight-ledger-10-zkir-4.0.0-rc.2';
const baseline = review(values);
assert.deepEqual(baseline.total, [0, 14, 18]);
assert.equal(baseline.receiptsAuthenticated, false);
assert.equal(baseline.currentDeploymentVerified, false);
assert.equal(baseline.releaseApproved, false);
const fixture = name => readFileSync(new URL('./fixtures/scalar-witness/' + name, import.meta.url));
const deploy = fixture('deployment.bin');
const call = fixture('call.bin');
const second = fixture('second-call.bin');

let rejected = 0;
function reject(run, reason) {
  assert.throws(run, reason);
  rejected++;
}

reject(() => checkTransition(call, deploy, 0n, 14n), /total cell/);
reject(() => checkTransition(deploy, deploy, 0n, 14n), /total cell/);
reject(() => checkTransition(deploy, second, 0n, 14n), /total cell/);
reject(() => decodeState(call.subarray(1), 14n), Error);
reject(() => decodeState(Buffer.concat([call, Buffer.of(0)]), 14n), Error);
function mutate(change, reason) {
  const state = decodeState(call, 14n);
  change(state);
  const altered = state.serialize();
  assert.notDeepEqual(altered, new Uint8Array(call));
  reject(() => checkTransition(deploy, altered, 0n, 14n), reason);
}
mutate(state => state.setOperation('extra', state.operation('claim')), /operation set/);
mutate(state => {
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
for (const [value, length] of [[14, undefined], [14, 2], [15, 1]]) {
  const tag = length ? {tag: 'bytes', length} : {tag: 'field'};
  mutate(state => {
    const {constructor: Charged, state: {constructor: StateValue}} = state.data;
    const cell = StateValue.newCell({value: [Uint8Array.of(value)], alignment: [{tag: 'atom', value: tag}]});
    state.data = new Charged(StateValue.newArray().arrayPush(cell));
  }, /total cell/);
}
mutate(state => {
  const authority = state.maintenanceAuthority;
  state.maintenanceAuthority = new authority.constructor(authority.committee, authority.threshold, authority.counter + 1n);
}, /change outside total/);

function rejectBundles(manifest) {
  checkBundleIdentity(manifest);
  for (const [role, reason] of [['circuit', /circuit identity/], ['verifierKey', /bundle verifier key/]]) {
    const changed = structuredClone(manifest);
    changed.entries.find(item => item.role === role).sha256 = '0'.repeat(64);
    reject(() => checkBundleIdentity(changed), reason);
  }
  reject(() => checkBundleIdentity({...manifest, profile: 'midnight-ledger-9-zkir-3.2.1'}), /ledger profile/);
  reject(() => checkBundleIdentity({...manifest, entries: [...manifest.entries, manifest.entries[0]]}),
    /duplicate bundle role/);
}

function rejectReports(report) {
  checkReportIdentity(report);
  reject(() => checkReportIdentity({...report, operation: 'TypedWitness.PairWitness.claim'}), /proof subject/);
  reject(() => checkReportIdentity({...report, profile: {name: 'midnight-ledger-9-zkir-3.2.1'}}), /proof profile/);
  reject(() => checkReportIdentity({...report, roles: report.roles.slice(1)}), /proof roles/);
  report.roles.forEach((_, index) => {
    const changed = structuredClone(report);
    changed.roles[index].provenance.artifactSha256[op + '.zkir'] = '0'.repeat(64);
    reject(() => checkReportIdentity(changed), /proof circuit/);
  });
}

rejectBundles(values.bundle === undefined
  ? {profile, entries: [{role: 'circuit', name: op + '.zkir', sha256: states.circuitSha256},
      {role: 'verifierKey', name: 'entrypoint.verifier', sha256: states.verifierKeySha256}]}
  : JSON.parse(readFileSync(join(values.bundle, 'manifest.json'))));
rejectReports(values.report === undefined
  ? {operation: op, profile: {name: profile}, roles: ['functional', 'privacy', 'native-soundness', 'native-completeness']
      .map(role => ({role, provenance: {artifactSha256: {[op + '.zkir']: states.circuitSha256}}}))}
  : JSON.parse(readFileSync(join(values.report, 'proof-profile.json'))));
console.log('ScalarWitness public states passed. Rejected %d mutations.', rejected);
