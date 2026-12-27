// From the repository root, use the locked @midnightntwrk/ledger-v10 in
// scripts/zkir (npm ci --prefix scripts/zkir --ignore-scripts), or set NODE_PATH
// to a node_modules directory containing the same package. Then run offline:
// node tests/private-claim-current-state.mjs --raw build/experiments/bb9-claim-deploy
// Only the public execution/deployment.json is needed from the retained run.
// This checks the recorded state transition. The live audit checks proof and finality.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';

const [flag, directory, ...extra] = process.argv.slice(2);
if (flag !== '--raw' || !directory || extra.length)
  throw Error('Usage: node tests/private-claim-current-state.mjs --raw PUBLIC_RUN_DIRECTORY');
const require = createRequire(new URL('../scripts/zkir/package.json', import.meta.url));
const moduleURL = pathToFileURL(require.resolve('@midnightntwrk/ledger-v10'));
assert.equal(JSON.parse(readFileSync(new URL('package.json', moduleURL))).version, '1.0.0-rc.2');
const {ContractState, Transaction, ChargedState, StateValue, bigIntToValue, valueToBigInt} =
  await import(moduleURL.href);

const sha = bytes => createHash('sha256').update(bytes).digest('hex');
function pinned(bytes, digest) {
  assert.equal(sha(bytes), digest, 'public file digest');
  return JSON.parse(bytes);
}
const summary = pinned(readFileSync(new URL('private-claim-current.json', import.meta.url)),
  JSON.parse(readFileSync(new URL('../scripts/record-pins/private-claim.json', import.meta.url)))['private-claim-current']);
const bytes = readFileSync(join(directory, 'execution', 'deployment.json'));
const record = pinned(bytes, summary.deploymentSha256);
const {audit, material, specification} = summary;
assert.equal(record.address, audit.address);
assert.equal(record.specificationSha256, summary.specificationSha256);
const [deploy, call] = audit.observations;
assert.ok(deploy.height < call.height && call.height <= audit.currentFinalizedHeight);
assert.equal(deploy.contractStateSha256, material.initialContractStateSha256);

function receiptState(receipt, observation) {
  assert.equal(receipt.contractAddress, audit.address, 'receipt address');
  for (const key of ['event', 'blockHash', 'height', 'transactionId', 'extrinsicHash', 'extrinsicIndex'])
    assert.equal(receipt[key], observation[key], 'receipt ' + key);
  const raw = Uint8Array.from(receipt.contractState);
  assert.equal(sha(raw), observation.contractStateSha256, 'receipt state digest');
  const state = ContractState.deserialize(raw);
  assert.deepEqual(state.serialize(), raw, 'canonical contract state');
  assert.deepEqual(state.operations(), ['claim']);
  assert.equal(sha(state.operation('claim').verifierKey), material.verifierKeySha256);
  return state;
}

function action(item, observation) {
  const raw = Uint8Array.from(Buffer.from(item.nativeTransactionHex, 'hex'));
  const tx = Transaction.deserialize('signature', 'proof', 'binding', raw);
  assert.deepEqual(tx.serialize(), raw, 'canonical native transaction');
  assert.equal(tx.transactionHash(), observation.transactionId);
  const intent = tx.intents.get(1);
  assert.equal(intent.intentHash(1), item.receipt.intentId);
  assert.equal(intent.actions.length, 1);
  const [contract] = intent.actions;
  assert.equal(contract.address, audit.address);
  return contract;
}

const before = receiptState(record.deployment.receipt, deploy);
const after = receiptState(record.call.receipt, call);
assert.deepEqual(action(record.deployment, deploy).initialState.serialize(), before.serialize());
const claim = action(record.call, call);
assert.equal(claim.entryPoint, 'claim');
assert.equal(claim.fallibleTranscript, undefined);

const field = n => ({value: bigIntToValue(n), alignment: [{tag: 'atom', value: {tag: 'field'}}]});
const root = field(BigInt(specification.initialization.acceptedRoot));
const campaign = field(BigInt(specification.initialization.campaignId));
const byte = n => ({value: bigIntToValue(n), alignment: [{tag: 'atom', value: {tag: 'bytes', length: 1}}]});
const claimed = byte(1n);
const absent = byte(0n);
const push = (content, storage = false) => ({push: {storage, value: {tag: 'cell', content}}});
const pop = result => ({popeq: {cached: false, result}});
const dup = {dup: {n: 0}};
const index = (n, pushPath = false) =>
  ({idx: {cached: false, pushPath, path: [{tag: 'value', value: byte(n)}]}});

// The third public input must also be the membership probe and the inserted key.
function checkProgram(program) {
  const key = program[4].push.value.content;
  assert.deepEqual(key, field(valueToBigInt(key.value)), 'nullifier field');
  assert.deepEqual(program, [
    push(root), pop(root), push(campaign), pop(campaign), push(key), pop(key),
    dup, index(0n), pop(root), dup, index(1n), pop(campaign),
    dup, index(2n), push(key), 'member', pop(absent),
    index(2n, true), push(key), push(claimed, true), {ins: {cached: false, n: 2}},
  ], 'claim transcript');
  return key;
}
const program = claim.guaranteedTranscript.program;
const key = checkProgram(program);
function checkData(state, used) {
  const cells = state.data.state.asArray();
  assert.equal(cells.length, 3);
  assert.deepEqual(cells[0].asCell(), root, 'accepted root');
  assert.deepEqual(cells[1].asCell(), campaign, 'campaign');
  const spent = cells[2].asMap();
  assert.deepEqual(spent.keys(), used ? [key] : [], 'spent keys');
  if (used) assert.deepEqual(spent.get(key).asCell(), claimed, 'spent value');
}
checkData(before, false);
checkData(after, true);

// Reconstruct the complete serialized state, preserving the deployed operation,
// balances and maintenance authority. Only the spent map gains an entry.
function inserted(value) {
  const copy = ContractState.deserialize(before.serialize());
  const [r, c, m] = copy.data.state.asArray();
  const next = m.asMap().insert(key, StateValue.newCell(value));
  copy.data = new ChargedState(StateValue.newArray().arrayPush(r).arrayPush(c).arrayPush(StateValue.newMap(next)));
  return copy;
}
assert.deepEqual(inserted(claimed).serialize(), after.serialize(), 'replayed contract state');

// Exercise the inner checks independently of the outer file pin.
assert.throws(() => pinned(bytes.subarray(1), summary.deploymentSha256), /public file digest/);
const receipt = record.call.receipt;
assert.throws(() => receiptState({...receipt, contractAddress: ''}, call), /receipt address/);
assert.throws(() => receiptState({...receipt, height: deploy.height}, call), /receipt height/);
assert.throws(() => receiptState({...receipt, contractState: before.serialize()}, call), /receipt state digest/);
const changed = structuredClone(program);
changed[18] = push(field(valueToBigInt(key.value) + 1n));
assert.throws(() => checkProgram(changed), /claim transcript/);
assert.throws(() => checkData(before, true), /spent keys/);
assert.throws(() => checkData(after, false), /spent keys/);
for (const wrong of [byte(0n), byte(2n), field(1n)])
  assert.throws(() => checkData(inserted(wrong), true), /spent value/);
const fieldKey = structuredClone(program);
fieldKey[13].idx.path[0].value = field(2n);
assert.throws(() => checkProgram(fieldKey), /claim transcript/);
console.log('PrivateClaim state replay passed. One public nullifier inserted, 11 altered inputs rejected.');
