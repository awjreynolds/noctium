import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { once } from 'node:events';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { isMainThread, parentPort, Worker } from 'node:worker_threads';
import { openNoctium } from '../index.mjs';
import { nativeAttempt } from '../transaction.mjs';

// The Swift and Kotlin bridges read the same table in sdk/bridge.
const {decisions: rows, stepErrors, observedPhases, submittedPhases} =
  JSON.parse(readFileSync(new URL('../../bridge/refusals.json', import.meta.url)));
const decisions = {
  none: () => ({}),
  funding: () => ({intentSha256: '9'.repeat(64), entropy: Buffer.alloc(32, 7)}),
  signing: () => ({approveSigning: true, intentSha256: '9'.repeat(64), entropy: Buffer.alloc(32, 7)}),
};
const refusals = {
  none: 'Fresh 32-byte host entropy is required',
  funding: 'Entropy is not used by this host request',
  signing: 'Approval applies only to a signing request',
};

const saved = 'b'.repeat(64);

if (isMainThread) test('every host request accepts only its own owner decision', t => {
  const scratch = fileURLToPath(new URL('../../../build/experiments', import.meta.url));
  mkdirSync(scratch, {recursive: true});
  const directory = mkdtempSync(join(scratch, 'node-bridge.'));
  t.after(() => rmSync(directory, {recursive: true, force: true}));
  // A scripted addon stands in for the native module, which openNoctium loads by path.
  const addonPath = join(directory, 'addon.cjs');
  writeFileSync(addonPath, `
    exports.calls = []
    exports.loadRuntime = () => {}
    exports.clientRecover = (...values) => { exports.recovered = values.map(String); return 7n }
    exports.localnetOpen = () => 9n
    exports.clientAdvance = () => exports.pending
    exports.clientCommand = (handle, name) => [handle, name.toString()]
    exports.clientRequest = () => 900n
    exports.localnetResolve = (adapter, request, approve, entropy) => {
      exports.calls.push({approve: Number(approve), entropyBytes: entropy.length})
      return 901n
    }
    exports.clientResume = () => Buffer.from('{"status":"step_done"}')
    exports.serviceFree = () => {}
  `);
  const native = createRequire(import.meta.url)(addonPath);
  const { Client, Localnet } = openNoctium({addonPath, runtimePath: addonPath});
  const client = Client.recover(Buffer.from('{}'), Buffer.from('context'), saved);
  assert.deepEqual(native.recovered, ['{}', 'context', saved]);
  assert.deepEqual(client.command('discard'), [7n, 'discard']);
  assert.throws(() => Client.recover(Buffer.from('{}'), Buffer.from('context')),
    {name: 'TypeError', message: 'transactionId must be a string'});
  const localnet = Localnet.open(Buffer.from('{}'));

  assert.equal(rows.length, 24);
  for (const {operation, decision, dispatch} of rows) {
    const name = operation + ' with ' + decision;
    native.calls.length = 0;
    native.pending = Buffer.from(JSON.stringify({abiVersion: 1, status: 'need_host', requestId: '7', operation,
      intentSha256: '9'.repeat(64), capability: 'dev.host', schema: 'native.v1', profile: 'midnight-ledger-10-zkir-4.0.0-rc.2'}));
    const resolve = () => client.resolve(native.pending, localnet, decisions[decision]());
    if (dispatch === null) {
      assert.throws(resolve, {name: 'TypeError', message: refusals[decision]}, name);
      assert.deepEqual(native.calls, [], name);
    } else {
      resolve();
      assert.deepEqual(native.calls, [dispatch], name);
    }
  }
});

// The adapter runs only in a worker. Its client is scripted at the level of Rust's status JSON.
const identity = {profile: 'midnight-ledger-10-zkir-4.0.0-rc.2', attemptId: 'a'.repeat(64),
  contractAddress: 'c'.repeat(64), event: 'Call'};
const base = {abiVersion: 1, profile: identity.profile, busy: false};
const load = {...base, status: 'need_host', operation: 'journal.load.v1', requestId: '1',
  capability: 'store', schema: 'native.trusted-record.v1'};
const encode = value => Buffer.from(JSON.stringify(value));
const done = phase => ({...base, ...identity, transactionId: saved, status: 'step_done', phase,
  durableAcknowledged: true});

/** Ends `command` with `status`, and returns what the application caught and the commands Rust received. */
async function run(command, status) {
  const calls = [];
  const client = {
    command(name) {
      calls.push(name);
      // An attempt that is still pending is observed again. Stop there.
      if (calls.filter(call => call === 'observe').length > 1) throw new Error('observed again');
      return encode(name === command ? status : done(name === 'prepare' ? 'Prepared' : 'Submitted'));
    },
    advance: () => encode(load),
    resolve(pending) { assert.deepEqual(JSON.parse(pending), load); return encode(status); },
    recoveryContext: () => Buffer.alloc(1),
  };
  const attempt = nativeAttempt({...identity, client, localnet: {}, approve: assert.fail, checkpoint() {}});
  const thrown = await (command === 'restore' ? attempt.recover(saved) : attempt.submit())
    .then(() => assert.fail('the attempt succeeded'), error => error);
  return {calls, thrown};
}

function checkThrown(thrown, {command, refusal, guaranteedPartApplied}, name) {
  assert.deepEqual({code: thrown.code, attemptId: thrown.attemptId}, {
    code: refusal ?? (command === 'prepare' ? 'invalid_reply' : 'uncertain'),
    attemptId: command === 'prepare' ? undefined : identity.attemptId,
  }, name);
  // Only a partial failure says what took effect. Every other error has no such field.
  assert.equal(Object.hasOwn(thrown, 'guaranteedPartApplied'), guaranteedPartApplied !== undefined, name);
  assert.equal(thrown.guaranteedPartApplied, guaranteedPartApplied, name);
}

async function checkStepErrors() {
  let checked = 0;
  for (const row of stepErrors) {
    const {command, error, guaranteedPartApplied} = row;
    const {calls, thrown} = await run(command, {...(command === 'observe' ? done('Submitted') : base),
      status: 'step_error', error, guaranteedPartApplied});
    checkThrown(thrown, row, error);
    assert.equal(calls.filter(name => name === 'submit').length, command === 'observe' ? 1 : 0);
    checked++;
  }
  return checked;
}

async function checkFinishedPhases() {
  let checked = 0;
  for (const row of submittedPhases) {
    const {calls, thrown} = await run('submit', {...done(row.phase), durableAcknowledged: row.durableAcknowledged});
    checkThrown(thrown, {command: 'submit', ...row}, row.phase);
    assert.deepEqual(calls, ['prepare', 'submit']);
    checked++;
  }
  for (const row of observedPhases) {
    const {phase, durableAcknowledged} = row;
    const {calls, thrown} = await run('observe', {...done(phase), durableAcknowledged});
    checkThrown(thrown, {command: 'observe', ...row}, `${phase} ${durableAcknowledged}`);
    // Only a pending attempt is observed again. None is submitted again.
    const pending = ['Submitted', 'Uncertain'].includes(phase);
    assert.deepEqual(calls, ['prepare', 'submit', 'observe', ...(pending ? ['observe'] : [])], phase);
    checked++;
  }
  return checked;
}

if (isMainThread) {
  test('every shared step error and phase reaches the application', async () => {
    const [checked] = await once(new Worker(new URL(import.meta.url)), 'message');
    // A row that is added or skipped changes these counts.
    assert.deepEqual(checked, {stepErrors: 28, finishedPhases: 16});
  });
} else {
  parentPort.postMessage({stepErrors: await checkStepErrors(), finishedPhases: await checkFinishedPhases()});
}
