import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { isAbsolute, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const json = value => Buffer.from(JSON.stringify(value));
const parse = bytes => JSON.parse(bytes.toString('utf8'));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const HASH = /^[0-9a-f]{64}$/;
const EVENT = 'Maintain';
let stage = 'input';

function requiredPath(name) {
  const path = process.env[name];
  assert.ok(path && isAbsolute(path));
  return path;
}

function privateDigest(bytes) {
  try { return digest(bytes); } finally { bytes.fill(0); }
}

function rejectsHandle(open, status) {
  let unexpected;
  try {
    assert.throws(() => { unexpected = open(); }, {status});
  } finally { unexpected?.close(); }
}

async function replay(input) {
  const {
    checkpoint, stateConfiguration, deploymentAttemptId, localnetConfiguration,
    attemptId, transactionId, recoveryContext, resumePhase,
  } = input;
  const {target: targetDescriptor, client: descriptor, contractAddress, stagedVerifier} = checkpoint;
  const {capabilities, policy: {profile}} = descriptor;
  for (const value of [attemptId, transactionId, deploymentAttemptId, contractAddress, checkpoint.transactionId]) {
    assert.equal(typeof value, 'string');
    assert.match(value, HASH);
  }
  assert.equal(recoveryContext.attemptId, attemptId);
  assert.equal(localnetConfiguration.journalDirectory, targetDescriptor.journalDirectory);
  assert.ok(isAbsolute(targetDescriptor.journalDirectory));
  assert.deepEqual(localnetConfiguration.capabilities, capabilities);
  assert.deepEqual(localnetConfiguration.policy, descriptor.policy);
  assert.equal(targetDescriptor.profile, profile);
  const endpoint = new URL(localnetConfiguration.endpoint);
  assert.ok(endpoint.protocol === 'http:' && endpoint.hostname === '127.0.0.1' &&
    Number(endpoint.port) >= 1024 && Number(endpoint.port) <= 65535 &&
    endpoint.pathname === '/' && !endpoint.username && !endpoint.password && !endpoint.search && !endpoint.hash);
  for (const key of ['parameterCache', 'parameterSource', 'dustSrsSha256']) {
    assert.ok(localnetConfiguration[key] == null);
  }

  const journalPath = join(targetDescriptor.journalDirectory, 'state.json');
  const journalDigest = () => privateDigest(readFileSync(journalPath));
  const before = journalDigest();

  stage = 'load_sdk';
  const installed = process.env.NOCTIUM_STAGED_NODE_PACKAGE;
  const base = installed ? pathToFileURL(join(requiredPath('NOCTIUM_STAGED_NODE_PACKAGE'), 'node') + '/')
    : new URL('../', import.meta.url);
  if (installed) assert.equal(requiredPath('NOCTIUM_REPLAY_ADDON'), join(installed, 'node/noctium_node.node'));
  const {openNoctium} = await import(new URL('index.mjs', base));
  const {nativeAttempt} = await import(new URL('transaction.mjs', base));
  const {Target, Localnet} = openNoctium({
    addonPath: requiredPath('NOCTIUM_REPLAY_ADDON'),
    runtimePath: requiredPath('NOCTIUM_REPLAY_RUNTIME'),
  });
  const stateBytes = json(stateConfiguration);
  const descriptorBytes = json(descriptor);
  const id = Buffer.from(attemptId);
  const tx = Buffer.from(transactionId);
  let target, localnet, client;
  function restore(value) {
    const coins = randomBytes(32);
    try {
      return Target.restore(json(value), stateBytes, coins, Buffer.from(deploymentAttemptId));
    } finally { coins.fill(0); }
  }
  try {
    stage = 'bootstrap_refusal';
    rejectsHandle(() => restore({...checkpoint, stagedVerifier: {...stagedVerifier, bootstrapKeyHex: ''}}), 1);

    stage = 'restore_target';
    target = restore(checkpoint);
    const info = parse(target.metadata);
    assert.equal(info.status, 'contract_target_ready');
    assert.equal(info.abiVersion, 1);
    assert.equal(info.profile, profile);
    assert.equal(info.contractAddress, contractAddress);
    assert.equal(info.ttl, targetDescriptor.ttl);

    stage = 'open_localnet';
    localnet = Localnet.open(json(localnetConfiguration));
    const contextBytes = json(recoveryContext);
    try {
      stage = 'transaction_refusal';
      const otherTx = Buffer.from((transactionId[0] === '0' ? '1' : '0') + transactionId.slice(1));
      rejectsHandle(() => target.recoverMaintenance(id, otherTx, descriptorBytes, contextBytes), 4);
      stage = 'event_refusal';
      rejectsHandle(() => target.recoverCall(id, tx, descriptorBytes, contextBytes), 4);
      stage = 'open_client';
      client = target.recoverMaintenance(id, tx, descriptorBytes, contextBytes);
    } finally { contextBytes.fill(0); }

    assert.ok(['Submitted', 'AwaitingCas', 'Committed'].includes(resumePhase));
    const accepted = resumePhase !== 'Committed';
    let casRequests = 0;
    const requests = [
      {operation: 'journal.load.v1', capability: capabilities.journal, schema: 'native.trusted-record.v1',
        hasPrivateArguments: true, command: 'restore'},
      {operation: 'chain.observe.v1', capability: capabilities.chain, schema: 'native.finalized-receipt.v1',
        hasPrivateArguments: false, command: 'observe'},
      {operation: 'journal.persist.v1', capability: capabilities.journal, schema: 'native.durable-ack.v1',
        hasPrivateArguments: true, command: 'commit'},
    ];
    if (accepted) {
      const persist = requests[2];
      requests.splice(2, 0, {...persist, command: 'observe'}, persist,
        {operation: 'private_state.compare_exchange.v1', capability: capabilities.journal,
          schema: 'native.cas-receipt.v1', hasPrivateArguments: true, command: 'commit'});
    }
    let next = 0;
    let command;
    let lastRequestId = 0n;
    const guarded = {
      advance() {
        stage = 'reload';
        command = 'restore';
        return client.advance();
      },
      command(name) {
        assert.ok(name === 'observe' || name === 'commit');
        stage = name;
        command = name;
        return client.command(name);
      },
      resolve(pending, host, options) {
        const expected = requests[next];
        try {
          assert.ok(expected);
          const {requestId, ...request} = parse(pending);
          assert.equal(command, expected.command);
          if (request.operation === 'private_state.compare_exchange.v1') casRequests++;
          const {command: _, ...fields} = expected;
          assert.deepEqual(request, {...fields, abiVersion: 1, status: 'need_host', profile});
          assert.equal(typeof requestId, 'string');
          assert.match(requestId, /^[1-9][0-9]{0,19}$/);
          const number = BigInt(requestId);
          assert.ok(number > lastRequestId && number < 1n << 64n);
          lastRequestId = number;
          assert.equal(host, localnet);
          assert.equal(options.approveSigning, false);
          assert.equal(options.entropy.length, 0);
        } catch (error) {
          client.reportServiceFailure(pending);
          throw error;
        }
        const reply = client.resolve(pending, host, options);
        next += 1;
        if (command === 'restore') {
          const restored = parse(reply);
          assert.equal(restored.phase, resumePhase);
          assert.ok(restored.receipt == null);
          rejectsHandle(() => client.takeState(), 3);
          assert.throws(() => client.command('submit'), {status: 3});
        }
        return reply;
      },
      reportServiceFailure: pending => client.reportServiceFailure(pending),
    };
    stage = 'replay';
    const progress = [];
    const result = await nativeAttempt({
      client: guarded, localnet, profile, attemptId, contractAddress, event: EVENT,
      approve: () => assert.fail('maintenance recovery requested approval'),
      checkpoint: () => assert.fail('maintenance recovery requested a checkpoint'),
    }).recover(transactionId, {onProgress: update => { progress.push(update); }});
    stage = 'verify_receipt';
    assert.equal(next, requests.length);
    assert.deepEqual(progress, ['Accepted', 'Committed'].map(phase => ({kind: 'transaction', phase, attemptId})));
    const status = parse(client.advance());
    assert.ok(status.phase === 'Committed' && status.durableAcknowledged && status.privateAcknowledged &&
      status.privateCommitted && status.receipt);
    assert.equal(status.event, EVENT);
    assert.equal(status.transactionId, transactionId);
    assert.equal(status.attemptId, attemptId);
    assert.equal(status.contractAddress, contractAddress);
    const {
      event, height, blockHash, finalizedHeight, finalizedHash, extrinsicHash, extrinsicIndex,
      contractStateSha256, contractStateBytes,
    } = status.receipt;
    assert.equal(event, EVENT);
    assert.equal(status.receipt.transactionId, transactionId);
    assert.equal(status.receipt.contractAddress, contractAddress);
    assert.match(extrinsicHash, HASH);
    assert.ok(Number.isSafeInteger(extrinsicIndex) && extrinsicIndex >= 0);
    assert.deepEqual(result, {
      attemptId, transactionId, contractAddress, finalizedHeight: BigInt(height),
      finalizedHash: blockHash, contractStateSha256,
    });
    const state = client.finalizedState();
    assert.equal(state.length, contractStateBytes);
    assert.equal(privateDigest(state), contractStateSha256);
    stage = 'state_release';
    const token = client.takeState();
    try { rejectsHandle(() => client.takeState(), 3); }
    finally { token.close(); }
    stage = 'verify_journal';
    assert.equal(casRequests, accepted ? 1 : 0);
    assert.equal(status.privateRevision, 'r1');
    if (accepted) assert.notEqual(journalDigest(), before);
    else assert.equal(journalDigest(), before);
    stage = 'close';
    return {event, attemptId, transactionId, intentId: status.receipt.intentId, resumePhase, casRequests, contractAddress, height, blockHash, finalizedHeight, finalizedHash,
      extrinsicHash, extrinsicIndex, contractStateSha256, contractStateBytes};
  } finally {
    stateBytes.fill(0);
    try { client?.close(); } finally {
      try { localnet?.close(); } finally { target?.close(); }
    }
  }
}

if (isMainThread) {
  try {
    const input = readFileSync(0);
    let worker;
    try { worker = new Worker(new URL(import.meta.url), {stdout: true, stderr: true, workerData: input}); }
    finally { input.fill(0); }
    worker.stdout.resume();
    worker.stderr.resume();
    const timeout = setTimeout(() => {
      process.stderr.write('node_staged_maintenance_timed_out\n');
      process.exit(1);
    }, 60_000);
    let outcome;
    worker.once('message', value => { outcome = value; });
    worker.once('error', () => {});
    worker.once('exit', code => {
      clearTimeout(timeout);
      if (code === 0 && outcome?.report) process.stdout.write(JSON.stringify(outcome.report) + '\n');
      else {
        process.stderr.write((outcome?.error ?? 'node_staged_maintenance_worker_failed') + '\n');
        process.exitCode = 1;
      }
    });
  } catch {
    process.stderr.write('node_staged_maintenance_input_failed\n');
    process.exitCode = 1;
  }
} else {
  const input = Buffer.from(workerData.buffer, workerData.byteOffset, workerData.byteLength);
  try {
    const report = await replay(parse(input));
    parentPort.postMessage({report});
  } catch {
    parentPort.postMessage({error: 'node_staged_maintenance_' + stage + '_failed'});
  } finally { input.fill(0); }
}
