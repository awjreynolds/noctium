import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';
import { test } from 'node:test';

const worker = new URL('./localnet-replay.mjs', import.meta.url);
const json = value => Buffer.from(JSON.stringify(value));

async function loadDriver() {
  const mocks = new Map([
    ['./k7.mjs', 'export const planSha256 = null, receiptIdentity = null'],
    ['./node_modules/@noctium/sdk/node/transaction.mjs', 'export const nativeAttempt = null'],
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

function fixture(fault, refusing = true) {
  const context = hostContext('test', (refusing ? 'a' : 'b').repeat(64), true, 'r1');
  const providerNames = ['cache', 'cache', 'lookup', 'cache', 'lookup'];
  const failure = Object.assign(Error('provider_failed'), {name: 'SdkError', code: 'provider_failed'});
  const seen = [], replies = [], calls = [];
  let cursor = 0, failed = false, cancelled = false;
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
      return json({
        protocolVersion: 2,
        ...identity,
        name,
        namespace: context.namespace,
        arguments: name === 'cache' ? {key} : {seed: '7'},
        invocationWrites: fault === 'missing stage' && cursor === 2 ? {} :
          {[key]: {type: schema, value: '1'}},
      });
    },
    resume(bytes) {
      const reply = JSON.parse(bytes.toString('utf8'));
      const outcome = refusing && cursor === 2 ? {outcome: 'error', error: {code: 'provider_failed'}} :
        {outcome: 'value', value: providerNames[cursor] === 'cache' ? '1' : '14'};
      assert.deepEqual(reply, {protocolVersion: 2, ...request(), ...outcome}, 'witness reply changed correlation');
      replies.push(reply.outcome);
      failed = reply.outcome === 'error';
      cursor++;
      return json({abiVersion: 1, status: 'accepted'});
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
      if (refusing && name === 'lookup' && fault !== 'callback succeeded') {
        if (fault === 'callback leaked details') failure.privateDetails = 'sentinel';
        throw failure;
      }
      return name === 'cache' ? '1' : '14';
    },
  };
  return {
    seen, replies, calls, failure,
    cancelled: () => cancelled,
    run: () => driveClaimWitness(witness, context, input, calls,
      refusing ? () => witness.cancel() : undefined),
  };
}

test('Node reports the sanitized failure against the staged lookup request and stops before client startup', async () => {
  const refusal = fixture();
  await assert.rejects(refusal.run(), error => error === refusal.failure);
  assert.deepEqual(refusal.seen, ['cache', 'cache', 'lookup']);
  assert.deepEqual(refusal.replies, ['value', 'value', 'error']);
  assert.equal(refusal.cancelled(), true);

  const retry = fixture(undefined, false);
  await retry.run();
  assert.deepEqual(retry.calls, ['cache', 'cache', 'lookup', 'cache', 'lookup']);
  assert.deepEqual(retry.replies, Array(5).fill('value'));
  assert.equal(retry.cancelled(), false);
});

for (const [fault, message, callbacks, replies] of [
  ['missing stage', 'witness has no expected staged write', 2, 2],
  ['repeated ID', 'reused witness request ID', 2, 2],
  ['crossed private ID', 'invalid private witness request', 2, 2],
  ['callback succeeded', 'staged witness callback unexpectedly succeeded', 3, 2],
  ['callback leaked details', 'unexpected public witness refusal', 3, 2],
  ['public failure details', /deep-equal/, 3, 3],
]) {
  test(`Node staged refusal detects ${fault}`, async () => {
    const run = fixture(fault);
    await assert.rejects(run.run(), {message});
    assert.equal(run.seen.length, callbacks);
    assert.equal(run.replies.length, replies);
    assert.equal(run.cancelled(), false);
  });
}
