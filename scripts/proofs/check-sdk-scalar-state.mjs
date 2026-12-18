// Offline Ledger 9 check of two public ScalarWitness states. Neither state
// authenticates a transaction, network, caller, receipt or deployment.
// Use scripts/zkir's locked ledger-v9, or point NODE_PATH at its installation.
// node scripts/proofs/check-sdk-scalar-state.mjs [--retained] [--bundle DIR] [--report DIR]
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {parseArgs} from 'node:util';

const root = fileURLToPath(new URL('../../', import.meta.url));
const require = createRequire(new URL('../zkir/package.json', import.meta.url));
const ledger = pathToFileURL(require.resolve('@midnight-ntwrk/ledger-v9'));
const locked = JSON.parse(readFileSync(join(root, 'scripts/zkir/package-lock.json')));
const version = JSON.parse(readFileSync(new URL('package.json', ledger))).version;
assert.equal(version, '1.0.2');
assert.equal(version, locked.packages['node_modules/@midnight-ntwrk/ledger-v9'].version);
const {ContractState, ChargedState, StateValue, bigIntToValue} = await import(ledger.href);

const op = 'TypedWitness.ScalarWitness.claim';
const profile = 'midnight-ledger-9-zkir-3.2.1';
const fixture = join(root, 'tests/witness62-public');
const deployPin = 'affbcd6f2b192893bb0d5b777a01446dffdb097b48af27f5aa0f2539a9cbfd4e';
const callPin = 'f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600';
const keyPin = '68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482';
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const field = n => ({value: bigIntToValue(n), alignment: [{tag: 'atom', value: {tag: 'field'}}]});

function pinned(path, pin) {
  const bytes = readFileSync(path);
  assert.equal(sha(bytes), pin, 'file digest ' + path);
  return bytes;
}

export function decodeState(bytes, total) {
  const raw = new Uint8Array(bytes);
  const state = ContractState.deserialize(raw);
  assert.deepEqual(state.serialize(), raw, 'noncanonical contract state');
  assert.deepEqual(state.operations(), ['claim'], 'operation set');
  assert.equal(sha(state.operation('claim').verifierKey), keyPin, 'installed verifier key');
  const cells = state.data.state.asArray();
  assert.equal(cells.length, 1, 'state layout');
  assert.deepEqual(cells[0].asCell(), field(total), 'total field');
  return state;
}

export function checkTransition(deploy, call) {
  const before = decodeState(deploy, 0n);
  const after = decodeState(call, 14n);
  // Preserve the complete operation, maintenance authority and balances.
  before.data = new ChargedState(StateValue.newArray().arrayPush(StateValue.newCell(field(14n))));
  assert.deepEqual(before.serialize(), after.serialize(), 'change outside total');
}

function entries(manifest) {
  assert.equal(manifest.profile, profile, 'ledger profile');
  const rows = new Map(manifest.entries.map(row => [row.role, row]));
  assert.equal(rows.size, manifest.entries.length, 'duplicate bundle role');
  assert.equal(rows.get('verifierKey').sha256, keyPin, 'bundle verifier key');
  return rows;
}

// This display-only historical manifest has a different compiler, source,
// metadata and plan. Only compare the payloads shared by the two fixtures.
const shared = {circuit: '.zkir', witnessBinding: '.witness.json', witnessControl: '.witness.control.json'};
export function checkBundleIdentity(manifest, historical, subject) {
  const rows = entries(manifest);
  assert.equal(rows.get('source').sha256, subject.sourceSha256, 'source identity');
  assert.equal(rows.get('profile').sha256, subject.targetSha256, 'target identity');
  assert.equal(rows.get('plan').name, op + '.impact.json', 'plan operation');
  assert.equal(rows.get('plan').sha256, subject.planSha256, 'plan identity');
  for (const [role, suffix] of Object.entries(shared)) {
    assert.equal(rows.get(role).name, op + suffix, 'operation artifact');
    assert.equal(rows.get(role).sha256, historical.get(role).sha256, role + ' identity');
  }
}

export function checkReportIdentity(report, historical, subject) {
  assert.equal(report.operation, op, 'proof subject');
  assert.deepEqual(report.profile, {name: profile, sha256: subject.targetSha256}, 'proof profile');
  assert.deepEqual(report.roles.map(row => row.role),
    ['functional', 'privacy', 'native-soundness', 'native-completeness'], 'proof roles');
  for (const {provenance: p} of report.roles) {
    assert.equal(p.sourceSha256['tests/WitnessSource.lean'], subject.sourceSha256, 'proof source');
    assert.equal(p.relatedEvidenceSha256['sdk-registry.json'], subject.registrySha256, 'proof registry');
    const files = p.artifactSha256;
    assert.equal(files['noctium.json'], subject.metadataSha256, 'proof metadata');
    assert.equal(files['bindings/typescript/' + op + '.ts'], subject.bindingSha256, 'proof binding');
    assert.equal(files[op + '.impact.json'], subject.planSha256, 'proof plan');
    for (const [role, suffix] of Object.entries(shared))
      assert.equal(files[op + suffix], historical.get(role).sha256, 'proof ' + role);
  }
}

export function review({bundle, report, retained = false} = {}) {
  const deploy = pinned(join(fixture, 'states/321-deploy.bin'), deployPin);
  const call = pinned(join(fixture, 'states/321-call.bin'), callPin);
  checkTransition(deploy, call);
  const state = {deploymentBytes: deploy.length, deploymentSha256: deployPin,
    finalBytes: call.length, finalSha256: callPin};
  const result = {schemaVersion: 1, operation: op, scope: 'retained-public-state-replay',
    ledgerVersion: version, state, verifierKeySha256: keyPin, total: [0, 14],
    receiptsAuthenticated: false, currentDeploymentVerified: false, releaseApproved: false};
  if (retained) {
    const prior = JSON.parse(execFileSync('python3', ['-B', join(root, 'scripts/proofs/check-k7-retained-sdk-evidence.py')]));
    assert.equal(prior.status, 'passed');
    assert.deepEqual(prior.state, state, 'retained receipt states');
    assert.equal(prior.scopeLimits.receiptsAuthenticated, false);
    result.retainedReceiptConsistency = true;
  }
  if (bundle !== undefined || report !== undefined) {
    const historical = entries(JSON.parse(pinned(join(fixture, 'bundles/321-scalar.manifest.json'),
      '52113e39b976811573b9c5844fbd456ffec5a0866673613b5da960524a7992fe')));
    const projection = JSON.parse(pinned(join(root, 'docs/development/sdk-scalar-localnet-2026-12-17.json'),
      '4a5d65e4ff215597e214799d7febb32ee684f77e6fa90dfd56cd61ab2842a257'));
    const subject = projection[0].operationProfile;
    assert.equal(subject.operation, op);
    assert.equal(subject.entrypointIndex, 0);
    for (const row of projection) {
      assert.deepEqual(row.operationProfile, subject);
      assert.equal(row.contractStateSha256, callPin);
    }
    if (bundle !== undefined) {
      const manifest = JSON.parse(pinned(join(bundle, 'manifest.json'), subject.manifestSha256));
      checkBundleIdentity(manifest, historical, subject);
      // Resolve only paths from the independently pinned K7 manifest.
      for (const row of manifest.entries)
        assert.equal(pinned(join(bundle, row.path), row.sha256).length, row.size, 'bundle payload size');
      result.bundleManifestSha256 = subject.manifestSha256;
    }
    if (report !== undefined) {
      const pin = 'f45ad0b116abaed1e6fe7f318fdc7467943338edad97dbf4f4581253027deda5';
      execFileSync('python3', ['-B', join(root, 'scripts/proofs/verify-proof-profile.py'),
        '--operation', op, '--report-dir', report, '--check-record']);
      checkReportIdentity(JSON.parse(pinned(join(report, 'proof-profile.json'), pin)), historical, subject);
      result.developmentProofProfileSha256 = pin;
      if (retained) {
        const comparison = JSON.parse(execFileSync('python3', ['-B',
          join(root, 'sdk/typescript/test/check-k7-hosts.py'), report]));
        assert.deepEqual(comparison.state, state, 'audited SDK state bytes');
        assert.equal(comparison.operation, op);
        assert.equal(comparison.profile, profile);
        assert.equal(comparison.circuitSha256, historical.get('circuit').sha256);
        assert.equal(comparison.historicalReceiptsAuthenticated, false);
        assert.equal(comparison.releaseApproved, false);
        result.auditedStateConsistency = true;
      }
    }
  }
  return result;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const {values} = parseArgs({options: {retained: {type: 'boolean'}, bundle: {type: 'string'}, report: {type: 'string'}}});
  console.log(JSON.stringify(review(values)));
}
