import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { isAbsolute, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const json = value => Buffer.from(JSON.stringify(value));
const parse = bytes => JSON.parse(bytes.toString('utf8'));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const HASH = /^[0-9a-f]{64}$/;
const EVENT = 'Maintain';
const LOST_ACK_EXIT = 42;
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

// Broadcast in Rust and discard its reply, as a process lost at this point would.
// The addon calls live here so the installed package has no way to drop a reply.
function broadcastWithoutReply(client, pending, localnet) {
  assert.ok(client.advance().equals(pending));
  const addon = createRequire(import.meta.url)(requiredPath('NOCTIUM_REPLAY_ADDON'));
  const request = addon.clientRequest(client.active());
  try { addon.serviceFree(addon.localnetResolve(localnet.active(), request, false, Buffer.alloc(0))); }
  finally { addon.serviceFree(request); }
}

async function replay(input, submit) {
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
  if (submit) {
    assert.equal(endpoint.port, '39944');
    assert.equal(resumePhase, undefined);
  } else {
    assert.ok(['Submitted', 'AwaitingCas', 'Committed'].includes(resumePhase));
  }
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
  const {nativeAttempt, submitNativePreparedMaintenance} = await import(new URL('transaction.mjs', base));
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
      if (submit) {
        rejectsHandle(() => target.submitPreparedMaintenance(id, otherTx, descriptorBytes, contextBytes), 4);
      } else {
        rejectsHandle(() => target.recoverMaintenance(id, otherTx, descriptorBytes, contextBytes), 4);
      }
      stage = 'event_refusal';
      rejectsHandle(() => target.recoverCall(id, tx, descriptorBytes, contextBytes), 4);
      stage = 'open_client';
      if (submit) {
        client = target.submitPreparedMaintenance(id, tx, descriptorBytes, contextBytes);
      } else {
        rejectsHandle(() => target.submitPreparedMaintenance(id, tx, descriptorBytes, contextBytes), 4);
        client = target.recoverMaintenance(id, tx, descriptorBytes, contextBytes);
      }
    } finally { contextBytes.fill(0); }

    const accepted = !submit && resumePhase !== 'Committed';
    let casRequests = 0;
    const load = {operation: 'journal.load.v1', capability: capabilities.journal,
      schema: 'native.trusted-record.v1', hasPrivateArguments: true, command: 'restore'};
    const persist = {operation: 'journal.persist.v1', capability: capabilities.journal,
      schema: 'native.durable-ack.v1', hasPrivateArguments: true};
    const requests = submit ? [
      load,
      {operation: 'chain.snapshot.v1', capability: capabilities.chain, schema: 'native.snapshot.v1',
        hasPrivateArguments: false, command: 'submit'},
      {...persist, command: 'submit'},
      {...persist, command: 'submit'},
      {operation: 'chain.submit.v1', capability: capabilities.chain, schema: 'native.submission.v1',
        hasPrivateArguments: false, command: 'submit'},
    ] : [
      load,
      {operation: 'chain.observe.v1', capability: capabilities.chain, schema: 'native.finalized-receipt.v1',
        hasPrivateArguments: false, command: 'observe'},
      {...persist, command: 'commit'},
    ];
    if (accepted) {
      requests.splice(2, 0, {...persist, command: 'observe'}, {...persist, command: 'commit'},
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
        assert.ok(submit ? name === 'submit' : name === 'observe' || name === 'commit');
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
        next += 1;
        if (expected.operation === 'chain.submit.v1') {
          stage = 'drop_submit_acknowledgement';
          assert.equal(next, requests.length);
          broadcastWithoutReply(client, pending, host);
          stateBytes.fill(0);
          parentPort.postMessage({report: {attemptId, transactionId, submissionStatus: 'ReplyDropped'}});
          process.exit(LOST_ACK_EXIT);
        }
        const reply = client.resolve(pending, host, options);
        if (command === 'restore') {
          const restored = parse(reply);
          assert.equal(restored.phase, submit ? 'Prepared' : resumePhase);
          assert.ok(restored.receipt == null);
          rejectsHandle(() => client.takeState(), 3);
          if (!submit) assert.throws(() => client.command('submit'), {status: 3});
        }
        return reply;
      },
      reportServiceFailure: pending => client.reportServiceFailure(pending),
    };
    stage = 'replay';
    const identity = {client: guarded, localnet, profile, attemptId, contractAddress, event: EVENT};
    if (submit) {
      await submitNativePreparedMaintenance(identity, transactionId);
      assert.fail('prepared maintenance submission did not reach the acknowledgement boundary');
    }
    const progress = [];
    const result = await nativeAttempt({
      ...identity,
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
    const args = process.argv.slice(2);
    const submit = args.length === 1 && args[0] === '--submit-prepared';
    assert.ok(args.length === 0 || submit);
    const input = readFileSync(0);
    let worker;
    try { worker = new Worker(new URL(import.meta.url), {stdout: true, stderr: true, workerData: {input, submit}}); }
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
      if (code === (submit ? LOST_ACK_EXIT : 0) && outcome?.report) {
        process.stdout.write(JSON.stringify(outcome.report) + '\n');
        process.exitCode = code;
      } else {
        process.stderr.write((outcome?.error ?? 'node_staged_maintenance_worker_failed') + '\n');
        process.exitCode = 1;
      }
    });
  } catch {
    process.stderr.write('node_staged_maintenance_input_failed\n');
    process.exitCode = 1;
  }
} else {
  const {input: bytes, submit} = workerData;
  const input = Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  try {
    let config;
    try { config = parse(input); } finally { input.fill(0); }
    const report = await replay(config, submit);
    parentPort.postMessage({report});
  } catch {
    parentPort.postMessage({error: 'node_staged_maintenance_' + stage + '_failed'});
  }
}
