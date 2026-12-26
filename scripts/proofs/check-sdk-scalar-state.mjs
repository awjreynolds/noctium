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
const ledger = pathToFileURL(require.resolve('@midnightntwrk/ledger-v10'));
const locked = JSON.parse(readFileSync(join(root, 'scripts/zkir/package-lock.json')));
const version = JSON.parse(readFileSync(new URL('package.json', ledger))).version;
assert.equal(version, locked.packages['node_modules/@midnightntwrk/ledger-v10'].version);
const {ContractState, ChargedState, StateValue, bigIntToValue} = await import(ledger.href);

const op = 'TypedWitness.ScalarWitness.claim';
const profile = 'midnight-ledger-10-zkir-4.0.0-rc.2';
const fixture = join(root, 'tests/fixtures/scalar-witness');
export const states = JSON.parse(readFileSync(join(fixture, 'states.json')));
const history = [
  {file: 'deployment.bin', sha256: states.deploymentSha256, total: 0n},
  {file: 'call.bin', sha256: states.callSha256, total: 14n},
  {file: 'second-call.bin', sha256: states.secondCallSha256, total: 18n},
];
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const byte = n => ({value: bigIntToValue(n), alignment: [{tag: 'atom', value: {tag: 'bytes', length: 1}}]});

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
  assert.equal(sha(state.operation('claim').verifierKey), states.verifierKeySha256, 'installed verifier key');
  const cells = state.data.state.asArray();
  assert.equal(cells.length, 1, 'state layout');
  assert.deepEqual(cells[0].asCell(), byte(total), 'total cell');
  return state;
}

export function checkTransition(earlier, later, from, to) {
  const before = decodeState(earlier, from);
  const after = decodeState(later, to);
  before.data = new ChargedState(StateValue.newArray().arrayPush(StateValue.newCell(byte(to))));
  assert.deepEqual(before.serialize(), after.serialize(), 'change outside total');
}

export function checkBundleIdentity(manifest) {
  assert.equal(manifest.profile, profile, 'ledger profile');
  const rows = new Map(manifest.entries.map(row => [row.role, row]));
  assert.equal(rows.size, manifest.entries.length, 'duplicate bundle role');
  assert.equal(rows.get('circuit').name, op + '.zkir', 'operation artifact');
  assert.equal(rows.get('circuit').sha256, states.circuitSha256, 'circuit identity');
  assert.equal(rows.get('verifierKey').sha256, states.verifierKeySha256, 'bundle verifier key');
}

export function checkReportIdentity(report) {
  assert.equal(report.operation, op, 'proof subject');
  assert.equal(report.profile.name, profile, 'proof profile');
  assert.deepEqual(report.roles.map(row => row.role),
    ['functional', 'privacy', 'native-soundness', 'native-completeness'], 'proof roles');
  for (const {provenance} of report.roles)
    assert.equal(provenance.artifactSha256[op + '.zkir'], states.circuitSha256, 'proof circuit');
}

export function review({bundle, report} = {}) {
  const files = history.map(row => pinned(join(fixture, row.file), row.sha256));
  files.forEach(bytes => assert.equal(bytes.length, states.stateBytes, 'state size'));
  for (const index of [1, 2])
    checkTransition(files[index - 1], files[index], history[index - 1].total, history[index].total);
  const result = {schemaVersion: 2, operation: op, scope: 'public-state-decoding', ledgerVersion: version, states,
    total: history.map(row => Number(row.total)), receiptsAuthenticated: false,
    currentDeploymentVerified: false, releaseApproved: false};
  if (bundle !== undefined) {
    const manifest = JSON.parse(pinned(join(bundle, 'manifest.json'), states.manifestSha256));
    checkBundleIdentity(manifest);
    for (const row of manifest.entries)
      assert.equal(pinned(join(bundle, row.path), row.sha256).length, row.size, 'bundle payload size');
    result.bundleManifestSha256 = states.manifestSha256;
  }
  if (report !== undefined) {
    execFileSync('python3', ['-B', join(root, 'scripts/proofs/verify-proof-profile.py'),
      '--operation', op, '--report-dir', report, '--check-record']);
    const raw = readFileSync(join(report, 'proof-profile.json'));
    checkReportIdentity(JSON.parse(raw));
    result.proofProfileSha256 = sha(raw);
  }
  return result;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const {values} = parseArgs({options: {bundle: {type: 'string'}, report: {type: 'string'}}});
  console.log(JSON.stringify(review(values)));
}
