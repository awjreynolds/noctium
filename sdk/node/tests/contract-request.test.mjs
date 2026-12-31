import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { scalarFixture } from '../../typescript/test/proof/scalar-fixture.mjs';
import { loadTransactionAdapter } from './contract-request.mjs';

const {checkedWitnessRequest, driveNativeWitness} = await loadTransactionAdapter();

const control = JSON.parse(readFileSync(new URL(
  '../../../runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json',
  import.meta.url)));
const attemptId = 'a'.repeat(64);
const context = { ...scalarFixture.hostContext, attemptId };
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
    { code: 'invalid_reply', message: 'invalid_reply' });
  assert.equal(reads, 0);
}

function rejectPrivate(status, bytes) {
  assert.throws(() => dispatch(status, bytes), error => {
    assert.equal(error.code, 'invalid_reply');
    assert.equal(error.message, 'invalid_reply');
    assert.equal(error.cause, undefined);
    assert.ok(!error.stack.includes(secret));
    return true;
  });
}

for (const name of ['cache', 'lookup']) {
  test(`contract ${name} accepts the five-field request and wipes private bytes`, () => {
    const { status, hidden } = fixture(name);
    const {arguments: args} = hidden;
    assert.deepEqual(dispatch(status, Buffer.from(JSON.stringify(hidden))), {name, arguments: args});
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
    rejectPublic({ ...status, details: secret });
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

const accepted = {abiVersion: 1, status: 'accepted'};
const completed = {abiVersion: 1, status: 'completed'};

function successfulWitness(acknowledgement, completion) {
  const {status, hidden} = fixture('lookup');
  const {schema, ...identity} = status.request;
  const bytes = Buffer.from(JSON.stringify(hidden));
  let advances = 0;
  let response;
  const witness = {
    advance() { return Buffer.from(JSON.stringify(advances++ === 0 ? status : completion)); },
    privateRequest() { return bytes; },
    resume(wire) {
      response = wire;
      assert.deepEqual(JSON.parse(wire), {...identity, schema, protocolVersion: 2, outcome: 'value', value: '14'});
      return Buffer.from(JSON.stringify(acknowledgement));
    },
  };
  return {
    advances: () => advances,
    async run() {
      try {
        await driveNativeWitness(witness, context, {async respond(name, args, correlation) {
          assert.equal(name, hidden.name);
          assert.deepEqual(args, hidden.arguments);
          assert.deepEqual(correlation, identity);
          return '14';
        }});
      } finally {
        assert.ok(bytes.every(byte => byte === 0));
        assert.ok(response?.every(byte => byte === 0));
      }
    },
  };
}

test('contract witness accepts the exact successful acknowledgement and completion', async () => {
  const witness = successfulWitness(accepted, completed);
  await witness.run();
  assert.equal(witness.advances(), 2);
});

test('contract witness rejects altered success acknowledgements before advancing', async () => {
  for (const acknowledgement of [
    {...accepted, requestId: '1'}, {...accepted, abiVersion: 2}, {status: 'accepted'}, completed,
  ]) {
    const witness = successfulWitness(acknowledgement, completed);
    await assert.rejects(witness.run(), {code: 'invalid_reply', message: 'invalid_reply'});
    assert.equal(witness.advances(), 1);
  }
});

test('contract witness rejects altered completion statuses after the accepted response', async () => {
  for (const completion of [
    {...completed, result: secret}, {...completed, abiVersion: 2}, {status: 'completed'}, accepted,
  ]) {
    const witness = successfulWitness(accepted, completion);
    await assert.rejects(witness.run(), {code: 'invalid_reply', message: 'invalid_reply'});
    assert.equal(witness.advances(), 2);
  }
});

const second = {...context.providers[0], input: 'second', arguments: {key: 'cache/second'}};
const wallet = {...context, providers: [second, ...context.providers]};

test('private reads sharing a type route by hidden name and key regardless of provider order', () => {
  for (const provider of [context.providers[0], second]) {
    const {status, hidden} = fixture('cache');
    const bytes = Buffer.from(JSON.stringify({...hidden, name: provider.input, arguments: provider.arguments}));
    const routed = checkedWitnessRequest(wallet, status, {privateRequest: () => bytes});
    assert.equal(routed.name, provider.input);
    assert.ok(routed.arguments.key === provider.arguments.key);
    assert.ok(bytes.every(byte => byte === 0));
  }
});

test('shared private reads reject unknown names and crossed keys after opening and clearing the request', () => {
  const {status, hidden} = fixture('cache');
  for (const change of [{name: 'unknown'}, {name: second.input}, {arguments: second.arguments}]) {
    const bytes = Buffer.from(JSON.stringify({...hidden, ...change}));
    assert.throws(() => checkedWitnessRequest(wallet, status, {privateRequest: () => bytes}),
      {code: 'invalid_reply', message: 'invalid_reply'});
    assert.ok(bytes.every(byte => byte === 0));
  }
});

test('shared reads still reject ambiguous names, non-read operations and wrong public types before private access', () => {
  const {status} = fixture('cache');
  const lookup = fixture('lookup').status;
  rejectPublic(status, {...wallet, providers: [...wallet.providers, {...second, arguments: {key: 'cache/other'}}]});
  rejectPublic(lookup, {...wallet, providers: [...wallet.providers, {...context.providers[1], input: 'other'}]});
  rejectPublic({...status, request: {...status.request, schema: 'Bool'}}, wallet);
  const operations = context.operations.map(row => ({...row, resultSchema: 'SourceCellType'}));
  rejectPublic(lookup, {...wallet, operations});
  for (const schema of ['', null, 'SourceCellType', 1])
    rejectPublic({...status, request: {...status.request, schema}}, {...wallet, operations});
});
