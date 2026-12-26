// Native implementation samples complement the universal Lean state proofs.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as ledger from '../scripts/zkir/node_modules/@midnightntwrk/ledger-v10/midnight_ledger_wasm_v10_fs.js';
import {checker, sha256, Zkir, check} from '../scripts/zkir/relation.mjs';

const [planPath, callPath, ...extra] = process.argv.slice(2);
if (!planPath || !callPath || extra.length)
  throw Error('Usage: node tests/private-claim-state-checker.mjs PLAN_JSON CALL_ZKIR');
const atom = {tag: 'atom', value: {tag: 'field'}};
const field = n => ({value: ledger.bigIntToValue(n), alignment: [atom]});
const bytes = (n, length) => ({value: ledger.bigIntToValue(n),
  alignment: [{tag: 'atom', value: {tag: 'bytes', length}}]});
const empty = {value: [], alignment: []};
const hash = values => ledger.valueToBigInt(ledger.transientHash(values.map(() => atom), values.flatMap(ledger.bigIntToValue)));
const secret = 42n, campaign = 9n, sibling0 = 17n, sibling1 = 23n;
const root = hash([2n, sibling1, hash([2n, hash([1n, secret, campaign]), sibling0])]);
const nullifier = hash([3n, secret, campaign]);
const planBytes = await readFile(planPath), callBytes = await readFile(callPath);
const plan = JSON.parse(planBytes), circuit = JSON.parse(callBytes);
assert.equal(plan.operations.length, 21);
assert.equal(circuit.instructions.length, 55);
assert.equal(circuit.do_communications_commitment, true);
const env = {root, campaign, suppliedNullifier: nullifier, nullifier, storedRoot: root, storedCampaign: campaign};
function expression(e) {
  switch (e.tag) {
    case 'reference': assert.ok(e.name in env); return env[e.name];
    case 'constant': return BigInt(e.value);
    case 'bool': return e.value ? 1n : 0n;
    case 'select': return expression(expression(e.condition) ? e.yes : e.no);
    default: throw Error(`unsupported fixture expression ${e.tag}`);
  }
}
function aligned(op) {
  const value = expression(op.expression);
  if (op.alignment === 'field') return field(value);
  const size = op.alignment === 'bit' ? 1 : Number(/^bytes:(\d+)$/.exec(op.alignment)?.[1]);
  assert.ok(size > 0, `unsupported alignment ${op.alignment}`);
  return bytes(value, size);
}
const operations = plan.operations.map(op => {
  switch (op.op) {
    case 'push': return {push: {storage: op.storage, value: {tag: 'cell', content: aligned(op)}}};
    case 'popeq': return {popeq: {cached: false, result: aligned(op)}};
    case 'dup': return {dup: {n: 0}};
    case 'index': return {idx: {cached: false, pushPath: op.pushPath,
      path: [{tag: 'value', value: bytes(BigInt(op.slot), 1)}]}};
    case 'member': return 'member';
    case 'insert': return {ins: {cached: false, n: op.n}};
    default: throw Error(`unsupported fixture opcode ${op.op}`);
  }
});
const relation = Zkir.fromJson(JSON.stringify(circuit));
const provider = {lookupKey: async () => ({ir: relation.serialize(), proverKey: new Uint8Array(), verifierKey: new Uint8Array()})};
const preimage = ops => ledger.proofDataIntoSerializedPreimage(empty, empty, ops,
  [secret, sibling0, sibling1, 0n, 1n].map(field), 'noctium/state-preservation');
const activity = await check(preimage(operations), provider);
assert.equal(activity.length, 21);
assert.ok(activity.every(group => group === undefined || group === null), "every native group must be active");
const cost = ledger.CostModel.initialCostModel();
function context(storedRoot = root, storedCampaign = campaign, entries = []) {
  let map = new ledger.StateMap();
  for (const [key, value] of entries)
    map = map.insert(field(key), ledger.StateValue.newCell(bytes(value, 1)));
  let state = ledger.StateValue.newArray();
  state = state.arrayPush(ledger.StateValue.newCell(field(storedRoot)));
  state = state.arrayPush(ledger.StateValue.newCell(field(storedCampaign)));
  state = state.arrayPush(ledger.StateValue.newMap(map));
  return new ledger.QueryContext(new ledger.ChargedState(state), ledger.dummyContractAddress());
}
const initial = context(root, campaign, [[333n, 1n]]);
const gather = operations.map(op => op.popeq ? {popeq: {...op.popeq, result: null}} : op);
const observed = initial.query(gather, cost);
const reads = observed.events.filter(e => e.tag === 'read').map(e => ledger.valueToBigInt(e.content.value));
assert.deepEqual(reads, [root, campaign, nullifier, root, campaign, 0n]);
const transcript = {gas: observed.gasCost, effects: observed.context.effects, program: operations};
const updated = initial.runTranscript(transcript, cost);
const slots = updated.state.state.asArray();
assert.equal(ledger.valueToBigInt(slots[0].asCell().value), root);
assert.equal(ledger.valueToBigInt(slots[1].asCell().value), campaign);
assert.equal(ledger.valueToBigInt(slots[2].asMap().get(field(nullifier)).asCell().value), 1n);
assert.equal(ledger.valueToBigInt(slots[2].asMap().get(field(333n)).asCell().value), 1n);
assert.equal(initial.state.state.asArray()[2].asMap().get(field(nullifier)), undefined);
const otherRead = (expected, actual) => ({message: `mismatch between expected (${expected}) and actual (${actual}) read`});
const fieldRead = n => `<[${Buffer.from(n.toString(16).padStart(64, '0'), 'hex').reverse().toString('hex').replace(/(00)+$/, '')}]: f>`;
const alreadySpent = otherRead('<[-]: b1>', '<[01]: b1>');
assert.throws(() => updated.runTranscript(transcript, cost), alreadySpent);
assert.throws(() => context(root + 1n).runTranscript(transcript, cost), otherRead(fieldRead(root), fieldRead(root + 1n)));
assert.throws(() => context(root, campaign + 1n).runTranscript(transcript, cost),
  otherRead(fieldRead(campaign), fieldRead(campaign + 1n)));
assert.throws(() => context(root, campaign, [[nullifier, 0n]]).runTranscript(transcript, cost), alreadySpent);
// Exercise the same partition interface consumed by runtime/src/assembly.rs.
const parameters = ledger.LedgerParameters.initialParameters();
const randomness = ledger.communicationCommitmentRandomness();
const commitment = ledger.communicationCommitment(empty, empty, randomness);
const partitions = ledger.partitionTranscripts([new ledger.PreTranscript(initial, operations, commitment)], parameters);
assert.equal(partitions.length, 1);
const [guaranteed, fallible] = partitions[0];
assert.deepEqual([...(guaranteed?.program ?? []), ...(fallible?.program ?? [])], operations);
let partitioned = initial;
for (const segment of [guaranteed, fallible].filter(Boolean)) partitioned = partitioned.runTranscript(segment, cost);
assert.equal(ledger.valueToBigInt(partitioned.state.state.asArray()[2].asMap().get(field(nullifier)).asCell().value), 1n);
assert.equal(ledger.valueToBigInt(partitioned.state.state.asArray()[2].asMap().get(field(333n)).asCell().value), 1n);
const input = n => new RegExp(`^Public transcript input mismatch for input ${n};`);
const mutations = [
  ['slot', ops => {ops[7].idx.path[0].value = bytes(1n, 1);}, input(31)],
  ['path', ops => {ops[17].idx.pushPath = false;}, input(60)],
  ['key', ops => {ops[18].push.value.content = field(nullifier + 1n);}, input(68)],
  ['value', ops => {ops[19].push.value.content = bytes(0n, 1);}, input(73)],
  ['read', ops => {ops[8].popeq.result = field(root + 1n);}, /^Failed direct assertion$/],
  ['opcode-group', ops => {[ops[6], ops[7]] = [ops[7], ops[6]];}, input(27)],
  ['alignment', ops => {ops[16].popeq.result = field(0n);}, input(58)],
  ['storage', ops => {ops[19].push.storage = false;}, input(69)],
];
const results = [];
for (const [id, mutate, reason] of mutations) {
  const changed = structuredClone(operations);
  mutate(changed);
  await assert.rejects(async () => check(preimage(changed), provider), {message: reason}, id);
  results.push({id, nativeRelationRejected: true});
}
console.log(JSON.stringify({scope: 'local native ledger and official checker samples',
  planSha256: sha256(planBytes),
  callSha256: sha256(callBytes),
  ...checker,
  activity, allGroupsActive: true, partitionedOpcodeOrderPreserved: true,
  guaranteedOperations: guaranteed?.program.length ?? 0, fallibleOperations: fallible?.program.length ?? 0, readValues: reads.map(String), opcodeGroups: 21, exactSuccessor: true,
  replayRejected: true, wrongConfiguredRootRejected: true, wrongConfiguredCampaignRejected: true,
  presentFalseValueRejected: true, unrelatedEntryPreserved: true, initialStateUnchanged: true,
  emptyCommunicationCommitmentChecked: true, mutations: results,
  resourceScope: 'initial native CostModel and this finite fixture only',
  ledgerTransactionSubmitted: false, compiledContractVerified: false}, null, 2));
