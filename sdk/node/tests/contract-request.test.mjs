import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { k7 } from '../../typescript/test/proof/k7.mjs';
import { checkedWitnessRequest } from './contract-request.mjs';

const control = JSON.parse(readFileSync(new URL(
  '../../../runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json',
  import.meta.url)));
const attemptId = 'a'.repeat(64);
const context = { ...k7.hostContext, attemptId };
const secret = 'PRIVATE-REQUEST-SENTINEL';

// contract_witness_status exposes five fields. Only the private channel names the provider.
function fixture(name) {
  const { operation, capability, resultType: schema, privateKey } = control.witnesses.find(row => row.name === name);
  const requestId = name === 'cache' ? '1' : '18446744073709551615';
  const request = { requestId, attemptId, operation, capability, schema };
  const hidden = {
    protocolVersion: 2, requestId, attemptId, operation, capability, name, namespace: context.namespace,
    arguments: privateKey ? { key: privateKey } : { seed: '7' },
    invocationWrites: { 'cache/last': { value: '1' } },
  };
  return { status: { abiVersion: 1, status: 'need_host', request }, hidden };
}

function dispatch(status, bytes) {
  let reads = 0;
  try {
    return checkedWitnessRequest(context, status, { privateRequest() { reads++; return bytes; } });
  } finally {
    assert.equal(reads, 1);
    assert.ok(bytes.every(byte => byte === 0));
  }
}

function rejectPublic(status, setup = context) {
  let reads = 0;
  assert.throws(() => checkedWitnessRequest(setup, status, { privateRequest() { reads++; } }),
    { message: 'invalid contract witness request' });
  assert.equal(reads, 0);
}

function rejectPrivate(status, bytes) {
  assert.throws(() => dispatch(status, bytes), error => {
    assert.equal(error.message, 'invalid private witness request');
    assert.equal(error.cause, undefined);
    assert.ok(!error.stack.includes(secret));
    return true;
  });
}

for (const name of ['cache', 'lookup']) {
  test(`contract ${name} accepts the five-field request and wipes private bytes`, () => {
    const { status, hidden } = fixture(name);
    assert.deepEqual(dispatch(status, Buffer.from(JSON.stringify(hidden))), hidden);
  });

  test(`contract ${name} refuses altered public metadata before private access`, () => {
    const { status } = fixture(name);
    const { request } = status;
    const other = fixture(name === 'cache' ? 'lookup' : 'cache').status.request;
    for (const key of Object.keys(request)) {
      const missing = { ...request };
      delete missing[key];
      rejectPublic({ ...status, request: missing });
    }
    for (const change of [{ name }, { protocolVersion: 2 }, { arguments: [] }, { namespace: context.namespace },
      { attemptId: 'b'.repeat(64) }, { operation: other.operation }, { capability: other.capability },
      { schema: 'Bool' }, ...[1, '0', '01', '18446744073709551616'].map(requestId => ({ requestId }))]) {
      rejectPublic({ ...status, request: { ...request, ...change } });
    }
    for (const list of ['providers', 'operations']) {
      rejectPublic(status, { ...context, [list]: [] });
      rejectPublic(status, { ...context, [list]: context[list].concat(context[list]) });
    }
    rejectPublic({ status: 'need_host', request });
    rejectPublic({ ...status, abiVersion: 2 });
    rejectPublic({ ...status, status: 'completed' });
  });

  test(`contract ${name} rejects crossed private identities and argument shapes, then wipes bytes`, () => {
    const { status, hidden } = fixture(name);
    const other = fixture(name === 'cache' ? 'lookup' : 'cache').hidden;
    for (const key of ['protocolVersion', 'attemptId', 'namespace', 'requestId', 'name', 'operation', 'capability', 'arguments']) {
      const missing = { ...hidden };
      delete missing[key];
      rejectPrivate(status, Buffer.from(JSON.stringify(missing)));
    }
    for (const change of [{ protocolVersion: 1 }, { attemptId: 'b'.repeat(64) }, { namespace: 'other' },
      { requestId: other.requestId }, { name: other.name }, { operation: other.operation },
      { capability: other.capability }, { arguments: null }, { arguments: [] }, { arguments: {} },
      { arguments: other.arguments }, { arguments: { ...hidden.arguments, extra: secret } },
      ...(name === 'cache' ? [{ arguments: { key: 'cache/other' } }] : [])]) {
      rejectPrivate(status, Buffer.from(JSON.stringify({ ...hidden, ...change })));
    }
  });
}

test('contract request redacts malformed private JSON and clears the original buffer', () => {
  const { status } = fixture('lookup');
  for (const malformed of [secret, `{"arguments":"${secret}"`, 'null'])
    rejectPrivate(status, Buffer.from(malformed));
});
