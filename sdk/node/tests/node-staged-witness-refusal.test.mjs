import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';
import { test } from 'node:test';
import { loadTransactionAdapter, transactionAdapter } from './contract-request.mjs';

const worker = new URL('./localnet-replay.mjs', import.meta.url);
const json = value => Buffer.from(JSON.stringify(value));
const installedAdapter = './node_modules/@noctium/sdk/node/transaction.mjs';
await loadTransactionAdapter();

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
        '\nexport {driveClaimWitness, hostContext}\n'};
    },
  });
  try {
    return await import(worker.href);
  } finally {
    hooks.deregister();
  }
}

const {driveClaimWitness, hostContext} = await loadDriver();
const key = 'cache/last';
const schema = 'UIntRange<256>';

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
    seen, replies, calls, failure, privateReads: () => privateBytes.length,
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
