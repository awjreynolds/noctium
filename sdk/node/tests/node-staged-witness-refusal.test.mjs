import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';
import { readFileSync, writeFileSync } from 'node:fs';
import { getEventListeners } from 'node:events';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { setImmediate } from 'node:timers/promises';
import { test } from 'node:test';
import { loadTransactionAdapter, transactionAdapter } from './contract-request.mjs';

const worker = new URL('./localnet-replay.mjs', import.meta.url);
const json = value => Buffer.from(JSON.stringify(value));
const installedAdapter = './node_modules/@noctium/sdk/node/transaction.mjs';
await loadTransactionAdapter({worker: true});

async function loadDriver() {
  const mocks = new Map([
    ['./k7.mjs', 'export const planSha256 = null, receiptIdentity = null'],
    ['node:worker_threads', `
      export const isMainThread = true, parentPort = null, workerData = null;
      export class Worker {
        stdout = {resume() {}};
        stderr = {resume() {}};
        once() {}
      }
    `],
  ]);
  const hooks = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === worker.href && specifier === installedAdapter)
        return {url: transactionAdapter.href, shortCircuit: true};
      if (context.parentURL === worker.href && mocks.has(specifier))
        return {url: 'data:text/javascript,' + encodeURIComponent(mocks.get(specifier)), shortCircuit: true};
      return next(specifier, context);
    },
    load(url, context, next) {
      const loaded = next(url, context);
      if (url !== worker.href) return loaded;
      // The worker stub keeps this test offline and allows direct use of the intact driver.
      return {...loaded, source: Buffer.from(loaded.source).toString('utf8') +
        '\nexport {checkSigningRefusal, driveClaimWitness, hostContext, prepareClaimClient, qualifiedSubmission, recoverFinalizedFollowup, runRecoveredContinuation, stagedCancellationProbe, workerMetadata}\n'};
    },
  });
  try {
    return await import(worker.href);
  } finally {
    hooks.deregister();
  }
}

const {checkSigningRefusal, driveClaimWitness, hostContext, prepareClaimClient, qualifiedSubmission, recoverFinalizedFollowup, runRecoveredContinuation, stagedCancellationProbe, workerMetadata} = await loadDriver();
const key = 'cache/last';
const schema = 'UIntRange<256>';

test('Node binds the host to the native target metadata', () => {
  const versions = {sdkVersion: 1, abiVersion: 1, witnessProtocolVersion: 2};
  const native = {status: 'contract_target_ready', abiVersion: 2,
    profile: 'fixture-profile', contractName: 'Fixture.Contract', operations: ['claim'],
    contractAddress: 'a'.repeat(64), privateDetails: 'sentinel'};
  assert.deepEqual(workerMetadata(versions, native), {
    ...versions, abiVersion: native.abiVersion,
    binding: {profile: native.profile, contract: native.contractName, entrypoint: 'claim'},
    contractAddress: native.contractAddress,
  });
  assert.throws(() => workerMetadata(versions, {...native, operations: ['inspect']}), {code: 'ERR_ASSERTION'});
  assert.throws(() => workerMetadata(versions, {...native, status: 'failed'}), {code: 'ERR_ASSERTION'});
});

test('Node passes a post-submit failure to the host and still detaches the native client', async () => {
  const attemptId = 'b'.repeat(64);
  const receipt = {attemptId, transactionId: 'c'.repeat(64)};
  const options = {signal: new AbortController().signal};
  const events = [];
  const diagnostic = Error('post-submit check failed');
  const attempt = qualifiedSubmission({
    advance() { events.push('advance'); return json({phase: 'Committed'}); },
    close() { events.push('detach'); },
  }, attemptId, {
    async submit(incoming) { assert.equal(incoming, options); events.push('submit'); return receipt; },
  }, async (status, submitted) => {
    assert.equal(status.phase, 'Committed');
    assert.equal(submitted, receipt);
    await Promise.resolve();
    events.push('check');
    throw diagnostic;
  });
  assert.equal(attempt.attemptId, attemptId);
  assert.equal(await attempt.transaction.submit(options), receipt);
  assert.deepEqual(events, ['submit']);
  await assert.rejects(attempt.close(), error => error === diagnostic);
  assert.deepEqual(events, ['submit', 'advance', 'check', 'detach']);
});

// Emulate the generated caller's independent bundled copy of the class.
class SdkError extends Error {
  code;
  attemptId;
  constructor(code) {
    super(code);
    this.name = 'SdkError';
    this.code = code;
  }
}

function fixture(fault, refusing = true, callbackError, {
  context = hostContext('test', (refusing ? 'a' : 'b').repeat(64), true, 'r1'), seed = '7', value = '14',
} = {}) {
  const providerNames = ['cache', 'cache', 'lookup', 'cache', 'lookup'];
  const failure = new SdkError('provider_failed');
  failure.stack += '\nprivate-stack-sentinel';
  const seen = [], replies = [], calls = [], privateBytes = [], replyBytes = [];
  let cursor = 0, advances = 0, failed = false, cancelled = false;
  const request = () => {
    const provider = context.providers.find(({input}) => input === providerNames[cursor]);
    return {
      attemptId: context.attemptId,
      requestId: String(fault === 'repeated ID' && cursor === 2 ? 42 : 41 + cursor),
      operation: provider.operation,
      capability: provider.capability,
      schema,
    };
  };
  const witness = {
    advance() {
      advances++;
      if (failed && fault === 'public failure details')
        return json({abiVersion: 1, status: 'failed', attemptId: context.attemptId});
      if (failed) return json({abiVersion: 1, status: 'failed'});
      if (cursor === providerNames.length) return json({abiVersion: 1, status: 'completed'});
      return json({abiVersion: 1, status: 'need_host', request: request()});
    },
    privateRequest() {
      const name = providerNames[cursor];
      const {schema: _schema, ...identity} = request();
      if (fault === 'crossed private ID' && cursor === 2) identity.requestId = '42';
      const bytes = json({
        protocolVersion: 2,
        ...identity,
        name,
        namespace: context.namespace,
        arguments: name === 'cache' ? {key} : {seed},
        invocationWrites: fault === 'missing stage' && cursor === 2 ? {} :
          {[key]: {type: schema, value: '1'}},
      });
      privateBytes.push(bytes);
      return bytes;
    },
    resume(bytes) {
      replyBytes.push(bytes);
      const reply = JSON.parse(bytes.toString('utf8'));
      const outcome = refusing && cursor === 2 ? {outcome: 'error', error: {code: 'provider_failed'}} :
        {outcome: 'value', value: providerNames[cursor] === 'cache' ? '1' : value};
      assert.deepEqual(reply, {protocolVersion: 2, ...request(), ...outcome}, 'witness reply changed correlation');
      replies.push(reply.outcome);
      failed = reply.outcome === 'error';
      cursor++;
      return json(fault === 'crossed acknowledgement' && failed ?
        {abiVersion: 2, status: 'accepted'} : {abiVersion: 1, status: 'accepted'});
    },
    cancel() {
      assert.ok(failed && !cancelled, 'cancellation requires a correlated native failure');
      cancelled = true;
    },
    startClient() { assert.fail('refused invocation reached client startup'); },
  };
  const input = {
    async respond(name, args, identity) {
      seen.push(name);
      assert.equal(name, providerNames[cursor]);
      assert.deepEqual(args, name === 'cache' ? {key} : {seed});
      const {schema: _schema, ...expectedIdentity} = request();
      assert.deepEqual(identity, expectedIdentity);
      identity.requestId = '99';
      if (refusing && name === 'lookup' && fault !== 'callback succeeded') {
        if (fault === 'callback leaked details') failure.privateDetails = 'sentinel';
        throw callbackError ?? failure;
      }
      return name === 'cache' ? '1' : value;
    },
  };
  return {
    context, input, witness, seen, replies, calls, failure, privateBytes, replyBytes, privateReads: () => privateBytes.length,
    cancelled: () => cancelled, advances: () => advances,
    async run() {
      try {
        await driveClaimWitness(witness, context, input, calls, refusing ? () => witness.cancel() : undefined);
      } finally {
        for (const bytes of [...privateBytes, ...replyBytes]) assert.ok(bytes.every(byte => byte === 0));
      }
    },
  };
}

test('Node reports the sanitized failure against the staged lookup request and stops before client startup', async () => {
  const refusal = fixture();
  await assert.rejects(refusal.run(), error =>
    error instanceof SdkError && error === refusal.failure && error.stack === 'SdkError: provider_failed');
  assert.deepEqual(refusal.seen, ['cache', 'cache', 'lookup']);
  assert.deepEqual(refusal.replies, ['value', 'value', 'error']);
  assert.equal(refusal.cancelled(), true);

  const retry = fixture(undefined, false);
  await retry.run();
  assert.deepEqual(retry.calls, ['cache', 'cache', 'lookup', 'cache', 'lookup']);
  assert.deepEqual(retry.replies, Array(5).fill('value'));
  assert.equal(retry.cancelled(), false);
});

test('Node replaces a callback failure with unexpected fields and discards its details', async () => {
  const refusal = fixture('callback leaked details');
  await assert.rejects(refusal.run(), error =>
    error !== refusal.failure && error.code === 'provider_failed' && error.message === 'provider_failed' &&
      !error.privateDetails && !error.stack.includes('sentinel'));
  assert.deepEqual(refusal.replies, ['value', 'value', 'error']);
  assert.equal(refusal.cancelled(), true);
});

for (const code of ['invalid_reply', 'invalid_value']) {
  test(`Node propagates generated dispatch ${code} without reporting a provider refusal`, async () => {
    for (const source of [new SdkError(code), Object.assign(new SdkError(code), {cause: Error('private sentinel')}),
      Object.freeze(new SdkError(code))]) {
      const run = fixture(undefined, true, source);
      await assert.rejects(run.run(), error =>
        error.code === code && error.message === code && error.attemptId === undefined &&
          error.cause === undefined && !error.stack.includes('sentinel'));
      assert.deepEqual(run.seen, ['cache', 'cache', 'lookup']);
      assert.deepEqual(run.replies, ['value', 'value']);
      assert.equal(run.advances(), 3);
      assert.equal(run.cancelled(), false);
    }
  });
}

test('Node sanitizes generic or malformed rejections with validation-like codes', async () => {
  let privateReads = 0;
  const accessor = new SdkError('invalid_reply');
  Object.defineProperty(accessor, 'attemptId', {get() { privateReads++; }});
  const proxy = new Proxy(new SdkError('invalid_reply'), {
    getOwnPropertyDescriptor() { privateReads++; throw Error('private sentinel'); },
  });
  for (const original of [Object.assign(Error('private sentinel'), {code: 'invalid_value'}), accessor, proxy]) {
    const refusal = fixture(undefined, true, original);
    await assert.rejects(refusal.run(), error =>
      error.code === 'provider_failed' && error.message === 'provider_failed' &&
        !error.stack.includes('sentinel') && error.cause === undefined);
    assert.deepEqual(refusal.replies, ['value', 'value', 'error']);
    assert.equal(refusal.cancelled(), true);
  }
  assert.equal(privateReads, 0);
});

for (const [fault, callbacks, reads, resumes] of [
  ['missing stage', 2, 3, 2],
  ['repeated ID', 2, 2, 2],
  ['crossed private ID', 2, 3, 2],
  ['callback succeeded', 3, 3, 2],
  ['crossed acknowledgement', 3, 3, 3],
  ['public failure details', 3, 3, 3],
]) {
  test(`Node staged refusal detects ${fault}`, async () => {
    const run = fixture(fault);
    await assert.rejects(run.run(), {code: 'invalid_reply', message: 'invalid_reply'});
    assert.equal(run.seen.length, callbacks);
    assert.equal(run.privateReads(), reads);
    assert.equal(run.replies.length, resumes);
    assert.equal(run.cancelled(), false);
  });
}


function cancelFixture() {
  const run = fixture(undefined, false);
  const originalState = {};
  const acts = [];
  let restored;
  const prepare = (signal, start = () => assert.fail('cancelled witness reached proof preparation'), onCancelled) =>
    prepareClaimClient(run.witness, run.context, run.input, {
      signal, SdkError, start, onCancelled,
      restoreState(state) { acts.push('restore'); restored = state; },
    });
  run.witness.cancel = () => { acts.push('cancel'); return originalState; };
  run.witness.close = () => acts.push('close');
  return {...run, acts, prepare, originalState, restored: () => restored};
}

for (const fault of ['valid cancellation', 'early abort', 'resumed lookup', 'client journal', 'target journal',
  'transaction identity', 'recovery checkpoint', 'private write', 'missing state']) {
  test(`Node staged cancellation qualification checks ${fault}`, {timeout: 1000}, async () => {
    const run = cancelFixture();
    const controller = new AbortController();
    const {signal} = controller;
    const scratch = await mkdtemp(join(tmpdir(), 'noctium-node-staged-cancellation.'));
    const statePath = join(scratch, 'client-state.json');
    const targetStatePath = join(scratch, 'target-state.json');
    const touched = {
      'client journal': statePath,
      'target journal': targetStatePath,
      'transaction identity': join(scratch, 'Call-identity.json'),
      'recovery checkpoint': join(scratch, 'Call-recovery.bin'),
    }[fault];
    let committed = null;
    const localnet = {privateValue(namespace, key) {
      assert.equal(namespace, run.context.namespace);
      assert.equal(key, 'cache/last');
      return json(committed);
    }};
    try {
      await writeFile(statePath, '{}');
      const qualify = stagedCancellationProbe({signal, localnet, namespace: run.context.namespace,
        statePath, targetStatePath, scratch});
      const respond = run.input.respond;
      run.input.respond = async (name, ...args) => {
        const value = await respond(name, ...args);
        if (name === 'cache' || fault === 'resumed lookup') return value;
        if (touched) await writeFile(touched, 'changed');
        if (fault === 'private write') committed = {value: '14'};
        controller.abort();
        return new Promise(() => {});
      };
      if (fault === 'early abort' || fault === 'resumed lookup') {
        const repliesAtAbort = fault === 'early abort' ? 2 : 3;
        const resume = run.witness.resume;
        run.witness.resume = bytes => {
          const result = resume(bytes);
          if (run.replies.length === repliesAtAbort) controller.abort();
          return result;
        };
      }
      if (fault === 'missing state') run.witness.cancel = () => undefined;

      let qualified = false;
      const pending = run.prepare(signal, undefined, (...args) => {
        qualify(...args);
        qualified = true;
      });
      if (fault === 'valid cancellation') {
        await assert.rejects(pending, {code: 'cancelled'});
        assert.ok(qualified);
        assert.equal(run.restored(), run.originalState);
        assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
        assert.deepEqual(run.replies, ['value', 'value']);
      } else {
        await assert.rejects(pending, {code: 'ERR_ASSERTION'});
        assert.equal(qualified, false);
      }
    } finally {
      await rm(scratch, {recursive: true, force: true});
    }
  });
}

for (const fault of [null, 'cancelled probe changed the journal', 'original attempt changed',
  'namespace advanced twice', 'finalized total differed']) {
  test(`Node recovered continuation ${fault ? 'rejects when the ' + fault : 'isolates the follow-up checkpoint'}`, {timeout: 1000}, async () => {
    const scratch = await mkdtemp(join(tmpdir(), 'noctium-node-continuation.'));
    try {
      const namespace = 'test';
      const keyValue = value => ({type: schema, value});
      const deploymentAttemptId = 'a'.repeat(64);
      const originalId = 'b'.repeat(64);
      const contractAddress = 'c'.repeat(64);
      const transactionId = 'd'.repeat(64);
      const original = {transactionId: 'e'.repeat(64), height: '10'};
      const receipt = {event: 'Call', contractAddress, transactionId, height: '20', blockHash: '1'.repeat(64),
        finalizedHeight: '21', finalizedHash: '2'.repeat(64), extrinsicHash: '3'.repeat(64),
        extrinsicIndex: 0, contractStateSha256: '4'.repeat(64)};
      const journalPath = join(scratch, 'state.json');
      const initial = {
        attempts: {[deploymentAttemptId]: {phase: 'Committed'}, [originalId]: {phase: 'Committed'}},
        receipts: {[originalId]: {committed: true, revision: 'r2'}},
        namespaces: {[namespace]: {revision: 2, values: {[key]: keyValue('14')}}},
      };
      const checkpointNames = ['Call-recovery.bin', 'Call-identity.json'];
      for (const name of checkpointNames) await writeFile(join(scratch, name), 'original');
      const readJournal = () => JSON.parse(readFileSync(journalPath, 'utf8'));
      const writeJournal = journal => writeFileSync(journalPath, json(journal));
      writeJournal(initial);

      let taken = false, probeId, active = true, cancelled = false, detached = false, run, status;
      const recovered = {active() { if (!active) throw Error('closed or consumed'); }};
      const handedBack = {close() {}};
      const client = {
        takeState() {
          if (taken) throw Object.assign(Error('already taken'), {status: 3});
          taken = true;
          return recovered;
        },
      };
      const Witness = {
        begin(_target, state, _descriptor, inputs, contextBytes) {
          const context = JSON.parse(contextBytes);
          assert.equal(context.baseRevision, 'r2');
          assert.equal(context.namespace, namespace);
          assert.deepEqual(JSON.parse(inputs), {expected: '18', seed: '9'});
          if (!probeId) {
            assert.equal(state, recovered);
            active = false;
            probeId = context.attemptId;
            return {
              advance() {
                if (cancelled) throw Error('closed or consumed');
                return json({status: 'need_host', request: {attemptId: probeId,
                  operation: 'private_state.read.v1', capability: 'private'}});
              },
              cancel() {
                cancelled = true;
                if (fault === 'cancelled probe changed the journal') writeJournal({...initial, changed: true});
                return handedBack;
              },
              close() {},
            };
          }
          assert.equal(state, handedBack);
          assert.ok(cancelled);
          assert.notEqual(context.attemptId, probeId);
          assert.ok(!initial.attempts[context.attemptId]);
          run = fixture(undefined, false, undefined, {context, seed: '9', value: '18'});
          run.witness.close = () => {};
          run.witness.startClient = () => ({
            command(name) {
              const phase = {prepare: 'Prepared', submit: 'Submitted', observe: 'AwaitingCas', commit: 'Committed'}[name];
              const {attemptId} = context;
              status = {abiVersion: 1, status: 'step_done', phase, attemptId, contractAddress, transactionId,
                event: 'Call', profile: 'midnight-ledger-9-zkir-3.2.1', durableAcknowledged: true};
              if (name === 'observe' || name === 'commit') status.receipt = receipt;
              if (name === 'commit') {
                Object.assign(status, {privateCommitted: true, privateAcknowledged: true, privateRevision: 'r3'});
                const journal = readJournal();
                journal.attempts[attemptId] = {phase};
                journal.receipts[attemptId] = {committed: true, revision: 'r3',
                  identity: {attemptId, transactionId, baseRevision: 'r2'}};
                journal.namespaces[namespace] = {revision: fault === 'namespace advanced twice' ? 4 : 3,
                  values: {[key]: keyValue('18')}};
                if (fault === 'original attempt changed') journal.attempts[originalId].phase = 'Rejected';
                writeJournal(journal);
              }
              return json(status);
            },
            advance: () => json(status),
            receiptCell: () => json({abiVersion: 1, kind: 'cell', value: fault === 'finalized total differed' ? '14' : '18'}),
            recoveryContext: () => Buffer.from('follow-up'),
            close() { detached = true; },
          });
          return run.witness;
        },
      };
      const result = runRecoveredContinuation({
        Witness, SdkError, client, publicInfo: {namespace, contractAddress, deploymentAttemptId},
        localnet: {privateValue: () => json(readJournal().namespaces[namespace].values[key])},
        scratch, journalPath, journalAfterRetry: initial, firstReceipt: original,
        async runContinuation(worker, attemptId) {
          const attempt = await worker.openCall({public: {expected: '18'}, private: {seed: '9'},
            respond: (...args) => run.input.respond(...args)});
          assert.equal(attempt.attemptId, attemptId);
          try { return {receipt: await attempt.transaction.submit()}; }
          finally { try { await attempt.close(); } finally { await worker.close(); } }
        },
      });
      if (fault) {
        await assert.rejects(result, fault === 'cancelled probe changed the journal'
          ? {code: 'ERR_ASSERTION', message: /^cancelled continuation changed the journal/}
          : {code: 'ERR_ASSERTION'});
        assert.equal(detached, fault !== 'cancelled probe changed the journal');
      } else {
        assert.deepEqual(await result, receipt);
        assert.ok(detached);
        assert.equal(await readFile(join(scratch, 'followup', checkpointNames[0]), 'utf8'), 'follow-up');
        assert.deepEqual(JSON.parse(await readFile(join(scratch, 'followup', checkpointNames[1]))),
          {attemptId: run.context.attemptId, transactionId});
      }
      for (const name of checkpointNames) assert.equal(await readFile(join(scratch, name), 'utf8'), 'original');
    } finally {
      await rm(scratch, {recursive: true, force: true});
    }
  });
}

for (const fault of [null, 'crossed inclusion', 'wrong total', 'journal rewrite']) {
  test(`Node restarts the finalized follow-up${fault ? ' and rejects ' + fault : ' twice'}`, {timeout: 1000}, async () => {
    const scratch = await mkdtemp(join(tmpdir(), 'noctium-node-followup-restart.'));
    try {
      const firstIdentity = {attemptId: 'a'.repeat(64), transactionId: 'b'.repeat(64)};
      const attemptId = 'c'.repeat(64);
      const transactionId = 'd'.repeat(64);
      const contractAddress = 'e'.repeat(64);
      const namespace = 'test';
      const followupReceipt = {event: 'Call', contractAddress, transactionId, height: '20', blockHash: '1'.repeat(64),
        finalizedHeight: '21', finalizedHash: '2'.repeat(64), extrinsicHash: '3'.repeat(64),
        extrinsicIndex: 0, contractStateSha256: '4'.repeat(64)};
      const checkpoint = join(scratch, 'followup');
      await mkdir(checkpoint);
      await writeFile(join(scratch, 'Call-identity.json'), json(firstIdentity));
      await writeFile(join(scratch, 'Call-recovery.bin'), 'first');
      await writeFile(join(checkpoint, 'Call-identity.json'), json({attemptId, transactionId}));
      await writeFile(join(checkpoint, 'Call-recovery.bin'), 'second');
      const cell = {type: schema, value: '18'};
      const journalPath = join(scratch, 'state.json');
      const initial = {
        attempts: {[firstIdentity.attemptId]: {phase: 'Committed'}, [attemptId]: {phase: 'Committed'}},
        receipts: {[attemptId]: {identity: {transactionId}}},
        namespaces: {[namespace]: {revision: 3, values: {[key]: cell}}},
      };
      await writeFile(journalPath, json(initial));

      const descriptorBytes = Buffer.from('descriptor');
      const plan = Buffer.from('plan');
      const events = [];
      const localnet = {privateValue: () => json(cell)};
      const restoreTarget = () => ({
        recoverCall(id, tx, descriptor, context) {
          assert.equal(id.toString(), attemptId);
          assert.equal(tx.toString(), transactionId);
          assert.equal(descriptor, descriptorBytes);
          assert.equal(context.toString(), 'second');
          events.push('open');
          const pass = events.filter(event => event === 'open').length;
          const receipt = {...followupReceipt, finalizedHeight: String(21 + pass), finalizedHash: String(4 + pass).repeat(64),
            ...(fault === 'crossed inclusion' ? {extrinsicIndex: 1} : {})};
          const profile = 'midnight-ledger-9-zkir-3.2.1';
          const reply = phase => json({abiVersion: 1, status: 'step_done', profile, phase, attemptId, transactionId,
            contractAddress, event: 'Call', durableAcknowledged: true, receipt,
            privateCommitted: true, privateAcknowledged: true, privateRevision: 'r3'});
          const reload = json({abiVersion: 1, status: 'need_host', profile, operation: 'journal.load.v1'});
          let loaded = false;
          return {
            advance: () => loaded ? reply('Committed') : reload,
            resolve(pending, host) {
              assert.equal(pending, reload);
              assert.equal(host, localnet);
              events.push('reload');
              loaded = true;
              return reply('Committed');
            },
            command(command) {
              events.push(command);
              if (command === 'observe') return reply('AwaitingCas');
              assert.equal(command, 'commit');
              if (fault === 'journal rewrite') {
                const changed = structuredClone(initial);
                changed.attempts[firstIdentity.attemptId].phase = 'Rejected';
                writeFileSync(journalPath, json(changed));
              }
              return reply('Committed');
            },
            receiptCell(bytes, suppliedPlan) {
              assert.equal(suppliedPlan, plan);
              assert.deepEqual(JSON.parse(bytes), {abiVersion: 1, name: 'total', keys: [], planSha256: null,
                stateSha256: followupReceipt.contractStateSha256});
              return json({abiVersion: 1, kind: 'cell', value: fault === 'wrong total' ? '14' : cell.value});
            },
            close() { events.push('close'); },
          };
        },
        close() { events.push('target closed'); },
      });
      const pending = recoverFinalizedFollowup({
        restoreTarget, localnet, publicInfo: {namespace, contractAddress},
        descriptorBytes, plan, scratch, journalPath, firstIdentity, followupReceipt,
      });
      const pass = ['open', 'reload', 'observe', 'commit', 'close'];
      if (fault) {
        await assert.rejects(pending, {code: 'ERR_ASSERTION'});
        assert.deepEqual(events, [...pass, 'target closed']);
      } else {
        await pending;
        assert.deepEqual(events, [...pass, ...pass, 'target closed']);
        assert.deepEqual(JSON.parse(await readFile(journalPath)), initial);
      }
    } finally {
      await rm(scratch, {recursive: true, force: true});
    }
  });
}

test('Node leaves the native witness untouched when already aborted', async () => {
  const run = cancelFixture();
  await assert.rejects(run.prepare(AbortSignal.abort()), {code: 'cancelled'});
  assert.equal(run.advances(), 0);
  assert.equal(run.privateReads(), 0);
  assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
});

for (const settle of ['resolve', 'reject']) {
  test(`Node aborts a pending witness and ignores its late ${settle}`, {timeout: 1000}, async () => {
    const run = cancelFixture();
    const controller = new AbortController();
    const invoked = Promise.withResolvers();
    const lookup = Promise.withResolvers();
    const respond = run.input.respond;
    run.input.respond = (name, ...args) => {
      const reply = respond(name, ...args);
      if (name !== 'lookup') return reply;
      invoked.resolve();
      return lookup.promise;
    };
    const pending = run.prepare(controller.signal);
    await invoked.promise;
    assert.deepEqual(run.seen, ['cache', 'cache', 'lookup']);
    controller.abort(Error('private abort detail'));
    await assert.rejects(pending, {code: 'cancelled', message: 'cancelled', attemptId: undefined});
    assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
    assert.equal(run.restored(), run.originalState);
    assert.equal(getEventListeners(controller.signal, 'abort').length, 0);
    assert.deepEqual(run.replies, ['value', 'value']);
    assert.equal(run.advances(), 3);
    for (const bytes of [...run.privateBytes, ...run.replyBytes]) assert.ok(bytes.every(byte => byte === 0));

    const retry = cancelFixture();
    let state = run.restored();
    const client = {};
    const fresh = retry.prepare(undefined, () => {
      assert.equal(state, run.originalState);
      state = undefined;
      return client;
    });
    if (settle === 'resolve') lookup.resolve('14');
    else lookup.reject(Error('private late lookup error'));
    assert.deepEqual(await fresh, {client, calls: ['cache', 'cache', 'lookup', 'cache', 'lookup']});
    await setImmediate();
    assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
    assert.deepEqual(run.replies, ['value', 'value']);
    assert.equal(run.advances(), 3);
  });
}

test('Node ignores a witness reply if abort arrives at handoff', async () => {
  const run = cancelFixture();
  const controller = new AbortController();
  const {signal} = controller;
  const handoff = {
    get aborted() { return signal.aborted; },
    addEventListener: signal.addEventListener.bind(signal),
    removeEventListener(...args) { signal.removeEventListener(...args); controller.abort(); },
  };
  await assert.rejects(run.prepare(handoff), {code: 'cancelled'});
  assert.deepEqual(run.seen, ['cache']);
  assert.deepEqual(run.replies, []);
  assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
});

for (const mode of ['return', 'throw', 'throw without abort']) {
  test(`Node handles a witness value serializer that will ${mode}`, async () => {
    const run = cancelFixture();
    const controller = new AbortController();
    const aborts = mode !== 'throw without abort';
    run.input.respond = () => ({
      toJSON() {
        if (aborts) controller.abort();
        if (mode !== 'return') throw Error('private serialization diagnostic');
        return '1';
      },
    });
    const code = aborts ? 'cancelled' : 'invalid_reply';
    await assert.rejects(run.prepare(controller.signal), {code, message: code});
    assert.equal(run.advances(), 1);
    assert.deepEqual(run.replies, []);
    assert.deepEqual(run.acts, aborts ? ['cancel', 'restore', 'close'] : ['close']);
    if (aborts) assert.equal(run.restored(), run.originalState);
  });
}

test('Node does not forward a witness failure if abort arrives during its serialization', async () => {
  const run = cancelFixture();
  const controller = new AbortController();
  run.input.respond = async () => { throw new SdkError('provider_failed'); };
  const stringify = JSON.stringify;
  let encoded = false;
  JSON.stringify = function (value, ...args) {
    if (value?.outcome === 'error') {
      encoded = true;
      controller.abort();
    }
    return stringify.call(this, value, ...args);
  };
  try {
    await assert.rejects(run.prepare(controller.signal), {code: 'cancelled'});
    assert.equal(encoded, true);
    assert.equal(run.advances(), 1);
    assert.deepEqual(run.replyBytes, []);
    assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
    assert.equal(run.restored(), run.originalState);
  } finally {
    JSON.stringify = stringify;
  }
});

test('Node returns completed witness state when aborted before starting proof', async () => {
  const run = cancelFixture();
  const controller = new AbortController();
  const advance = run.witness.advance;
  run.witness.advance = () => {
    const status = advance();
    if (JSON.parse(status).status === 'completed') queueMicrotask(() => controller.abort());
    return status;
  };
  await assert.rejects(run.prepare(controller.signal), {code: 'cancelled'});
  assert.equal(run.replies.length, 5);
  assert.deepEqual(run.acts, ['cancel', 'restore', 'close']);
  assert.equal(run.restored(), run.originalState);
});

test('Node cancels native preparation during the signing probe without approving or submitting', async () => {
  const scratch = await mkdtemp(join(tmpdir(), 'noctium-node-signing-cancel.'));
  const controller = new AbortController();
  const statePath = join(scratch, 'state.json');
  const profile = 'midnight-ledger-9-zkir-3.2.1';
  const contractAddress = 'c'.repeat(64);
  const commands = [];
  try {
    await writeFile(statePath, '{}');
    const client = {
      command(name) {
        commands.push(name);
        if (name === 'prepare') {
          controller.abort();
          return json({status: 'need_host'});
        }
        assert.equal(name, 'cancel');
        return json({abiVersion: 1, profile, contractAddress, status: 'cancelled',
          phase: 'Cancelled', busy: false});
      },
      advance: () => assert.fail('cancelled probe continued checking signing refusal'),
      resolve: () => assert.fail('cancelled probe reached a host request'),
      reportServiceFailure: () => assert.fail('cancellation was delivered as a refusal'),
    };
    await assert.rejects(checkSigningRefusal(client, {}, 'b'.repeat(64), contractAddress, scratch, statePath,
      controller.signal), {code: 'cancelled', message: 'cancelled'});
    assert.deepEqual(commands, ['prepare', 'cancel']);
    assert.equal(await readFile(statePath, 'utf8'), '{}');
  } finally {
    await rm(scratch, {recursive: true, force: true});
  }
});
