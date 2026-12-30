import assert from 'node:assert/strict';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { readFileSync } from 'node:fs';
import { registerHooks } from 'node:module';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { test } from 'node:test';

const worker = new URL('./localnet-replay.mjs', import.meta.url);
const json = value => Buffer.from(JSON.stringify(value));
const read = bytes => JSON.parse(bytes.toString('utf8'));

async function loadProbe() {
  const mocks = new Map([
    ['./scalar-fixture.mjs', 'export const changedParameters = null, planSha256 = null, receiptIdentity = null, scalarFixture = {}'],
    ['./node_modules/@noctium/sdk/node/transaction.mjs', 'export const driveNativeWitness = null, nativeAttempt = null'],
    ['node:worker_threads', `
      export const isMainThread = true, parentPort = {postMessage(value) { this.sent = value; }}, workerData = null;
      export class Worker {
        stdout = {resume() {}};
        stderr = {resume() {}};
        once() {}
      }
    `]
  ]);
  const hooks = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === worker.href && mocks.has(specifier))
        return {url: 'data:text/javascript,' + encodeURIComponent(mocks.get(specifier)), shortCircuit: true};
      return next(specifier, context);
    },
    load(url, context, next) {
      const loaded = next(url, context);
      if (url !== worker.href) return loaded;
      // Expose the intact replay helper only in this test. The Worker stub keeps startup offline.
      const source = Buffer.from(loaded.source).toString('utf8');
      return {...loaded, source: source + '\nexport {retryCrossedTerminal, holdAcceptedWriter, parentPort, journalPhase}\n'};
    }
  });
  try { return await import(worker.href); } finally { hooks.deregister(); }
}

const failed = {
  status: 'step_error', error: 'noctium_client_Persistence', phase: 'Committed',
  attemptId: 'attempt', transactionId: 'transaction', privateCommitted: true, privateRevision: 'r2',
  privateAcknowledged: false, durableAcknowledged: false,
  receipt: {transactionId: 'transaction', height: '8'}
};
const original = {abiVersion: 1, requestId: '10', operation: 'journal.persist.v1',
  capability: 'journal', schema: 'native.durable-ack.v1', profile: 'test'};
const terminalWritten = {version: 1, attempts: {attempt: {
  phase: 'Committed', revision: 5, bytes: [5], digest: 'd', body: 'b'
}}, namespaces: {noctium: {revision: 2}}, receipts: {attempt: {committed: true, revision: 'r2'}}};
const stale = {...terminalWritten, attempts: {
  attempt: {...terminalWritten.attempts.attempt, revision: 4}
}};
const completed = {...failed, status: 'step_done', error: undefined, privateAcknowledged: true,
  durableAcknowledged: true};

function fixture(directory, fault) {
  const shadow = join(directory, 'state.json');
  const probe = {localnet: {active: () => 3n}, directory};
  const localnet = {active: () => 2n};
  const commands = [], delivered = [], tokens = new Set(), buffers = [];
  let pending, rejectedDetach = 0;
  const failure = (status) => Object.assign(Error('native test failure'), {status});
  const client = {
    active() { return 1n; },
    advance() { return pending; },
    command(command) {
      assert.equal(command, 'commit');
      assert.equal(pending, undefined);
      commands.push(command);
      pending = json({...original, status: 'need_host', hasPrivateArguments: true,
        requestId: fault === 'duplicate' ? original.requestId : String(10 + commands.length)});
      return pending;
    },
    resolve(wire, host) {
      assert.equal(host, probe.localnet);
      assert.ok(wire.equals(pending));
      assert.deepEqual(read(readFileSync(shadow)), stale);
      pending = undefined;
      if (fault === 'accepted stale') return json(completed);
      return json({...failed, error: 'noctium_client_Identity'});
    },
    close() {
      ++rejectedDetach;
      assert.equal(pending, undefined);
      if (fault !== 'detached') throw failure(3);
    }
  };
  const addon = {
    clientRequest(owner) {
      assert.equal(owner, 1n);
      tokens.add(11n);
      return 11n;
    },
    localnetResolve(host, request, approved, coins) {
      assert.equal(host, localnet.active());
      assert.equal(request, 11n);
      assert.equal(approved, false);
      assert.equal(coins.length, 0);
      tokens.add(12n);
      return 12n;
    },
    clientResume(owner, wire, reply) {
      assert.equal(owner, 1n);
      assert.equal(reply, 12n);
      assert.ok(tokens.has(reply));
      buffers.push(wire);
      const metadata = read(wire);
      delivered.push(metadata);
      if (metadata.requestId === '11' && fault !== 'accepted crossed') throw failure(4);
      assert.deepEqual(metadata, {...original, requestId: fault === 'accepted crossed' ? '11' : '12'});
      pending = undefined;
      tokens.clear();
      return json(completed);
    },
    serviceFree(handle) {
      if (!tokens.delete(handle)) throw failure(2);
    }
  };
  return {options: {addon, client, localnet, probe, failed, original, terminalWritten, predecessor: 4,
    journal: () => structuredClone(terminalWritten)},
    commands, delivered, tokens, buffers, detachCalls: () => rejectedDetach, shadow};
}

async function scratch(t) {
  const base = fileURLToPath(new URL('../../../build/experiments/', import.meta.url));
  await mkdir(base, {recursive: true});
  const directory = await mkdtemp(join(base, 'node-terminal-ack.'));
  t.after(() => rm(directory, {recursive: true, force: true}));
  return directory;
}

test('Node terminal persistence rejects a stale revision and crosses only the opaque request ID', async t => {
  const {retryCrossedTerminal: retry} = await loadProbe();
  const run = fixture(await scratch(t));
  assert.deepEqual(await retry(run.options), read(json(completed)));
  assert.deepEqual(run.commands, ['commit', 'commit']);
  assert.deepEqual(run.delivered, [{...original, requestId: '11'}, {...original, requestId: '12'}]);
  assert.equal(run.detachCalls(), 1);
  assert.equal(run.tokens.size, 0);
  assert.deepEqual(read(await readFile(run.shadow)), stale);
  for (const wire of run.buffers) assert.ok(wire.every(byte => byte === 0));

  for (const [fault, commands, delivered] of [
    ['duplicate', 1, 0],
    ['accepted stale', 1, 0],
    ['detached', 1, 0],
    ['accepted crossed', 2, 1]
  ]) {
    await t.test(fault, async () => {
      const rejected = fixture(await scratch(t), fault);
      await assert.rejects(retry(rejected.options), {code: 'ERR_ASSERTION'});
      assert.equal(rejected.commands.length, commands);
      assert.equal(rejected.delivered.length, delivered);
      assert.equal(rejected.tokens.size, 0);
      for (const wire of rejected.buffers) assert.ok(wire.every(byte => byte === 0));
    });
  }
});

test('accepted writer stays blocked after reporting the checkpoint until process termination', async t => {
  const {holdAcceptedWriter, parentPort} = await loadProbe();
  const result = {followupReceipt: {height: '12'}};
  const stopped = new Error('blocked');
  const wait = t.mock.method(Atomics, 'wait', (...args) => {
    assert.deepEqual(parentPort.sent, {ok: true, kill: true, result});
    const [latch, ...rest] = args;
    assert.ok(latch instanceof Int32Array && latch.buffer instanceof SharedArrayBuffer);
    assert.deepEqual(rest, [0, 0]);
    assert.equal(latch[0], 0);
    throw stopped;
  });
  assert.throws(() => holdAcceptedWriter(result), error => error === stopped);
  assert.equal(wait.mock.callCount(), 1);
});

test('Node reports the phase of its journal at the restart, not that of the copy saved before the send', async t => {
  const {journalPhase} = await loadProbe();
  const directory = await scratch(t);
  const [journal, copy] = [join(directory, 'journal'), join(directory, 'delayed-journal')];
  const save = (folder, phase, revision, receipts) => writeFile(join(folder, 'state.json'), json({
    ...terminalWritten, receipts, attempts: {attempt: {...terminalWritten.attempts.attempt, phase, revision}},
  }));
  await Promise.all([mkdir(journal), mkdir(copy)]);
  await save(copy, 'Submitted', 2, {});
  await save(journal, 'Committed', 5, terminalWritten.receipts);
  assert.equal(journalPhase(join(journal, 'state.json'), 'attempt'), 'Committed');
  await save(journal, 'Uncertain', 3, {});
  assert.equal(journalPhase(join(journal, 'state.json'), 'attempt'), 'Uncertain');
  assert.equal(journalPhase(join(journal, 'state.json'), 'another attempt'), undefined);
});
