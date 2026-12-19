import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';
import { getEventListeners } from 'node:events';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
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
        '\nexport {checkSigningRefusal, driveClaimWitness, hostContext, prepareClaimClient, qualifiedSubmission, stagedCancellationProbe, workerMetadata}\n'};
    },
  });
  try {
    return await import(worker.href);
  } finally {
    hooks.deregister();
  }
}

const {checkSigningRefusal, driveClaimWitness, hostContext, prepareClaimClient, qualifiedSubmission, stagedCancellationProbe, workerMetadata} = await loadDriver();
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

function fixture(fault, refusing = true, callbackError) {
  const context = hostContext('test', (refusing ? 'a' : 'b').repeat(64), true, 'r1');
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
        arguments: name === 'cache' ? {key} : {seed: '7'},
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
        {outcome: 'value', value: providerNames[cursor] === 'cache' ? '1' : '14'};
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
      assert.deepEqual(args, name === 'cache' ? {key} : {seed: '7'});
      const {schema: _schema, ...expectedIdentity} = request();
      assert.deepEqual(identity, expectedIdentity);
      identity.requestId = '99';
      if (refusing && name === 'lookup' && fault !== 'callback succeeded') {
        if (fault === 'callback leaked details') failure.privateDetails = 'sentinel';
        throw callbackError ?? failure;
      }
      return name === 'cache' ? '1' : '14';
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
