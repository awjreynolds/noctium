// Propose one maintenance change, have the parent process sign it, then fund,
// approve, checkpoint and broadcast it. The parent holds the owner's key.
import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { closeSync, fsyncSync, openSync, readFileSync, writeSync } from 'node:fs';
import { createRequire } from 'node:module';
import { isAbsolute, join } from 'node:path';
import { createInterface } from 'node:readline';
import { pathToFileURL } from 'node:url';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const json = value => Buffer.from(JSON.stringify(value));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
const HASH = /^[0-9a-f]{64}$/;
const LOST_ACK_EXIT = 42;
const FUND = 'funding.native.v1';
const SIGN = 'approval.sign.v1';
let stage = 'input';

function requiredPath(name) {
  const path = process.env[name];
  assert.ok(path && isAbsolute(path));
  return path;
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

async function loadSdk() {
  const installed = process.env.NOCTIUM_STAGED_NODE_PACKAGE;
  const base = installed ? pathToFileURL(join(requiredPath('NOCTIUM_STAGED_NODE_PACKAGE'), 'node') + '/')
    : new URL('../', import.meta.url);
  if (installed) assert.equal(requiredPath('NOCTIUM_REPLAY_ADDON'), join(installed, 'node/noctium_node.node'));
  const {openNoctium} = await import(new URL('index.mjs', base));
  const transaction = await import(new URL('transaction.mjs', base));
  const runtime = openNoctium({
    addonPath: requiredPath('NOCTIUM_REPLAY_ADDON'),
    runtimePath: requiredPath('NOCTIUM_REPLAY_RUNTIME'),
  });
  return {...runtime, ...transaction};
}

function writeCheckpoint(path, {context, ...record}) {
  const bytes = json({...record, context: JSON.parse(context.toString('utf8'))});
  const file = openSync(path, 'wx', 0o600);
  try {
    writeSync(file, bytes);
    fsyncSync(file);
  } finally {
    closeSync(file);
    bytes.fill(0);
  }
}

// Reuse the setup's namespace shape for a probe attempt that must never reach the journal.
function probeSetup(setup, attemptId) {
  const id = randomBytes(32).toString('hex');
  return {id, setup: json(JSON.parse(JSON.stringify(setup).replaceAll(attemptId, id)))};
}

async function propose(input, askOwner) {
  const {checkpoint, stateConfiguration, deploymentAttemptId, localnetConfiguration,
    attemptId, action, setup, call, spent, checkpointPath} = input;
  const {target: targetDescriptor, client: descriptor, contractAddress} = checkpoint;
  const {profile, networkId, maxDust} = descriptor.policy;
  const {ttl} = targetDescriptor;
  for (const value of [attemptId, contractAddress, call.attemptId, call.transactionId]) assert.match(value, HASH);
  assert.equal(new URL(localnetConfiguration.endpoint).host, '127.0.0.1:39944');
  assert.ok(isAbsolute(checkpointPath));
  const descriptorBytes = json(descriptor);
  const journalDigest = () => digest(readFileSync(join(targetDescriptor.journalDirectory, 'state.json')));

  stage = 'load_sdk';
  const {Target, Localnet, nativeAttempt, authorizeNativeMaintenance, nativeMaintenanceAttempt} = await loadSdk();
  const refusal = {name: 'SdkError', message: 'signing_refused'};
  const coins = randomBytes(32);
  // The public development genesis seed. It funds fees and has no authority over the contract.
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  const owned = [];
  const own = handle => { owned.push(handle); return handle; };
  try {
    stage = 'restore_target';
    const target = own(Target.restore(json(checkpoint), json(stateConfiguration), coins,
      Buffer.from(deploymentAttemptId)));
    stage = 'check_keys';
    target.checkKeys(json({abiVersion: 1, k: 9,
      proofParametersSha256: 'b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd'}),
      readFileSync(join(localnetConfiguration.parameterCache, 'bls_midnight_2p9')));
    stage = 'open_localnet';
    const localnet = own(Localnet.open(json(localnetConfiguration), seed));

    // Each accepted signature consumes a state, so refused approvals need a fresh one.
    async function calledState(from) {
      const client = target.recoverCall(Buffer.from(from.attemptId), Buffer.from(from.transactionId),
        descriptorBytes, json(from.recoveryContext));
      try {
        await nativeAttempt({client, localnet, profile, attemptId: from.attemptId, contractAddress, event: 'Call',
          approve: () => assert.fail('call recovery requested approval'),
          checkpoint: () => assert.fail('call recovery requested a checkpoint'),
        }).recover(from.transactionId);
        return own(client.takeState());
      } finally { client.close(); }
    }
    const request = {target, action, ttl, profile, contractAddress, clientDescriptor: descriptorBytes};
    const refusals = [];

    stage = 'recover_call';
    let state = await calledState(call);
    const before = journalDigest();

    let proposal, signature;
    const seen = [];
    async function authorize(offered) {
      proposal = offered;
      seen.push(digest(offered.signingBytes));
      signature = await askOwner(Buffer.from(offered.signingBytes).toString('hex'));
      return signature;
    }
    for (const reason of ['foreignSigner', 'alteredBytes']) {
      stage = 'refuse_' + reason;
      await assert.rejects(authorizeNativeMaintenance({...request, state, setup: json(setup), authorize}), refusal);
      state.active();
      refusals.push(reason);
    }
    stage = 'owner_signature';
    const refusedFunding = probeSetup(setup, attemptId);
    let client = own(await authorizeNativeMaintenance({...request, state, setup: refusedFunding.setup, authorize}));
    assert.throws(() => state.active());
    assert.equal(new Set(seen).size, 1);
    assert.equal(seen[0], proposal.signingBytesSha256);
    const reuse = async () => signature;

    // Fund and approve a probe that must stop before its checkpoint and leave the journal alone.
    async function refuseAttempt(probeClient, id, error, approve, nativeError) {
      try {
        const attempt = nativeMaintenanceAttempt({client: probeClient, localnet, profile, attemptId: id,
          contractAddress, networkId, maxDust, intentSha256: JSON.parse(probeClient.advance()).intentSha256, approve, checkpoint: () => assert.fail('refused attempt reached a checkpoint')});
        await assert.rejects(attempt.submit(), error);
        if (nativeError) assert.equal(JSON.parse(probeClient.advance()).error, nativeError);
        assert.equal(journalDigest(), before);
      } finally { probeClient.close(); }
    }
    async function refuseApproval(probeClient, id, refused) {
      const asked = [];
      await refuseAttempt(probeClient, id, refusal,
        ({operation}) => { asked.push(operation); return operation !== refused; });
      assert.equal(asked.at(-1), refused);
    }
    stage = 'refuse_funding';
    await refuseApproval(client, refusedFunding.id, FUND);
    refusals.push('fundingApproval');
    stage = 'refuse_signing';
    const refusedSigning = probeSetup(setup, attemptId);
    state = await calledState(call);
    client = own(await authorizeNativeMaintenance({...request, state, setup: refusedSigning.setup, authorize: reuse}));
    await refuseApproval(client, refusedSigning.id, SIGN);
    refusals.push('signingApproval');

    if (spent) {
      const old = {...request, action: spent.action};
      // The current signature covers this change, not the earlier update at the earlier counter.
      stage = 'refuse_crossed_update';
      const stale = await calledState(spent.call);
      const probe = probeSetup(setup, attemptId);
      await assert.rejects(authorizeNativeMaintenance({...old, state: stale, setup: probe.setup, authorize: reuse}),
        refusal);
      stale.active();
      refusals.push('crossedUpdate');
      // The old signature still matches the old state. Rust applies the funded transaction to
      // the current chain state and must refuse the repeated update before asking for a signature.
      stage = 'refuse_spent_update';
      client = own(await authorizeNativeMaintenance({...old, state: stale, setup: probe.setup,
        authorize: async () => Buffer.from(spent.signatureHex, 'hex')}));
      const asked = [];
      await refuseAttempt(client, probe.id, {name: 'SdkError'},
        ({operation}) => { asked.push(operation); return true; }, 'noctium_client_InvalidTransaction');
      assert.deepEqual(asked, [FUND]);
      refusals.push('spentUpdate');
    }

    stage = 'authorize';
    state = await calledState(call);
    client = own(await authorizeNativeMaintenance({...request, state, setup: json(setup), authorize: reuse}));
    const {signingBytes, contractAddress: _, ...facts} = proposal;
    const signingBytesHex = Buffer.from(signingBytes).toString('hex');
    const approvals = [];
    stage = 'submit';
    let transactionId;
    const losing = {
      command: name => client.command(name),
      resolve(pending, host, options) {
        if (JSON.parse(pending).operation !== 'chain.submit.v1') return client.resolve(pending, host, options);
        assert.ok(transactionId, 'broadcast before checkpoint');
        broadcastWithoutReply(client, pending, host);
        parentPort.postMessage({report: {attemptId, transactionId,
          proposal: {...facts, signingBytesHex, ttl: String(ttl), approvals, refusals}}});
        process.exit(LOST_ACK_EXIT);
      },
      reportServiceFailure: pending => client.reportServiceFailure(pending),
      recoveryContext: () => client.recoveryContext(),
    };
    await nativeMaintenanceAttempt({client: losing, localnet, profile, attemptId, contractAddress,
      networkId, maxDust, intentSha256: JSON.parse(client.advance()).intentSha256,
      approve: ({operation}) => { approvals.push(operation); return true; },
      checkpoint(record) {
        writeCheckpoint(checkpointPath, record);
        transactionId = record.transactionId;
      },
    }).submit();
    assert.fail('maintenance submission did not reach the acknowledgement boundary');
  } finally {
    coins.fill(0);
    seed.fill(0);
    for (const handle of owned.reverse()) try { handle.close(); } catch {
      stage += '_and_close';
    }
  }
}

function fail(reason) {
  process.stderr.write('node_staged_proposal_' + reason + '_failed\n');
  process.exit(1);
}

if (isMainThread) {
  setTimeout(() => fail('deadline'), 300_000).unref();
  let worker, outcome;
  const lines = createInterface({input: process.stdin});
  lines.on('line', line => {
    if (worker) return worker.postMessage(line);
    worker = new Worker(new URL(import.meta.url), {stdout: true, stderr: true, workerData: line});
    worker.stdout.resume();
    worker.stderr.resume();
    worker.on('message', message => {
      if (message.signingBytesHex) process.stdout.write(JSON.stringify(message) + '\n');
      else outcome = message;
    });
    worker.on('error', () => {});
    worker.on('exit', code => {
      if (code !== LOST_ACK_EXIT || !outcome?.report) return fail(outcome?.error ?? 'worker');
      process.stdout.write(JSON.stringify(outcome.report) + '\n', () => process.exit(code));
    });
  });
  lines.on('close', () => { if (!outcome) fail('input'); });
} else {
  const askOwner = signingBytesHex => new Promise(resolve => {
    parentPort.once('message', line => resolve(Buffer.from(line, 'hex')));
    parentPort.postMessage({signingBytesHex});
  });
  try {
    await propose(JSON.parse(workerData), askOwner);
  } catch {
    parentPort.postMessage({error: stage});
  }
}
