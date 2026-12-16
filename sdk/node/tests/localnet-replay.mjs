import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { cp, mkdir, mkdtemp, open, readFile, rm, writeFile } from 'node:fs/promises';
import { dirname, isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { setTimeout as delay } from 'node:timers/promises';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const PROFILE = 'midnight-ledger-9-zkir-3.2.1';
const GENESIS = '823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d';
const BUNDLE_SHA256 = '700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc';
const SRS_SHA256 = 'e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d';
const DUST_SRS_SHA256 = 'd3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803';
const STATE_SHA256 = 'f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600';
const EXPECTED_STATE_BYTES = 1482;
const LOOKUP = 'noctium.lookup.v1';
const READ = 'private_state.read.v1';
const STAGE = 'private_state.stage.v1';
const CAS = 'private_state.compare_exchange.v1';
const KEY = 'cache/last';
const SCRIPT = fileURLToPath(import.meta.url);
const REPOSITORY = resolve(dirname(SCRIPT), '../../..');

function requiredAbsolute(name) {
  const value = process.env[name];
  if (!value || !isAbsolute(value)) throw new Error(`${name} must be an absolute path`);
  return resolve(value);
}

function requiredLoopbackEndpoint() {
  const value = process.env.NOCTIUM_REPLAY_ENDPOINT;
  if (!value) throw new Error('NOCTIUM_REPLAY_ENDPOINT must be set');
  const endpoint = new URL(value);
  assert.equal(endpoint.protocol, 'http:');
  assert.equal(endpoint.hostname, '127.0.0.1');
  assert.ok(Number(endpoint.port) >= 1024 && Number(endpoint.port) <= 65535);
  assert.equal(endpoint.pathname, '/');
  assert.equal(endpoint.username, '');
  assert.equal(endpoint.password, '');
  assert.equal(endpoint.search, '');
  assert.equal(endpoint.hash, '');
  return endpoint.href;
}

function digest(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

function jsonBytes(value) {
  return Buffer.from(JSON.stringify(value));
}

function readJson(bytes) {
  return JSON.parse(bytes.toString('utf8'));
}

function attemptId() {
  return randomBytes(32).toString('hex');
}

function zero(bytes) {
  if (Buffer.isBuffer(bytes)) bytes.fill(0);
}

function requiredCapability(id, namespace, keyPrefix, operations) {
  return { id, namespace, keyPrefix, operations };
}

function hostContext(namespace, id, providers, baseRevision = 'r0') {
  const context = {
    protocolVersion: 1,
    namespace,
    baseRevision,
    attemptId: id,
    providers: [],
    operations: [],
    commitCapability: 'commit',
    capabilities: [
      requiredCapability('private', namespace, 'cache/', [READ, STAGE]),
      requiredCapability('commit', namespace, 'cache/', [CAS]),
    ],
  };
  if (!providers) return context;
  context.capabilities.push(requiredCapability('lookup', namespace, 'lookup/', [LOOKUP]));
  context.operations = [
    { operation: READ, argumentSchema: { key: 'Key' }, resultSchema: 'UIntRange<256>' },
    {
      operation: LOOKUP,
      argumentSchema: { seed: 'UIntRange<256>' },
      resultSchema: 'UIntRange<256>',
    },
  ];
  context.providers = [
    { input: 'cache', operation: READ, capability: 'private', arguments: { key: KEY } },
    { input: 'lookup', operation: LOOKUP, capability: 'lookup', arguments: {} },
  ];
  return context;
}

function parseStatus(bytes) {
  return readJson(bytes);
}

function privateValue(localnet, namespace, key) {
  const bytes = localnet.privateValue(namespace, key);
  try {
    return readJson(bytes);
  } finally {
    zero(bytes);
  }
}

function entropyFor(operation) {
  return operation === 'funding.native.v1' || operation === 'approval.sign.v1'
    ? randomBytes(32)
    : Buffer.alloc(0);
}

function resolveHost(client, pending, localnet) {
  const operation = parseStatus(pending).operation;
  const entropy = entropyFor(operation);
  try {
    return client.resolve(pending, localnet, {
      approveSigning: operation === 'approval.sign.v1',
      entropy,
    });
  } finally {
    zero(entropy);
  }
}

function drive(client, statusBytes, localnet, limit = 2048) {
  let current = statusBytes;
  for (let step = 0; step < limit; step += 1) {
    const status = parseStatus(current);
    if (status.status !== 'need_host') return status;
    current = resolveHost(client, current, localnet);
  }
  throw new Error('client exceeded the host request bound');
}

function command(client, name, localnet) {
  return drive(client, client.command(name), localnet);
}

function commandWithDroppedSubmitAck(client, localnet) {
  let current = client.command('submit');
  for (let step = 0; step < 2048; step += 1) {
    const status = parseStatus(current);
    if (status.status !== 'need_host') return status;
    if (status.operation === 'chain.submit.v1') {
      current = client.resolveWithDroppedSubmitAcknowledgement(current, localnet);
    } else {
      current = resolveHost(client, current, localnet);
    }
  }
  throw new Error('submit exceeded the host request bound');
}

async function observeReceipt(client, localnet) {
  for (let attempt = 0; attempt < 240; attempt += 1) {
    const status = command(client, 'observe', localnet);
    if (status.receipt) return status;
    await delay(500);
  }
  throw new Error('timed out waiting for a finalized receipt');
}

async function finalize(client, localnet, dropSubmitAck = false) {
  assert.equal(command(client, 'prepare', localnet).status, 'step_done');
  const submitted = dropSubmitAck
    ? commandWithDroppedSubmitAck(client, localnet)
    : command(client, 'submit', localnet);
  if (dropSubmitAck) {
    assert.equal(submitted.phase, 'Uncertain');
    return { submitted, observed: null, committed: null };
  }
  assert.equal(submitted.status, 'step_done');
  const observed = await observeReceipt(client, localnet);
  const committed = command(client, 'commit', localnet);
  assert.equal(committed.phase, 'Committed');
  assert.equal(committed.privateCommitted, true);
  return { submitted, observed, committed };
}

async function writePrivate(path, bytes) {
  const file = await open(path, 'wx', 0o600);
  try {
    await file.writeFile(bytes);
    await file.sync();
  } finally {
    await file.close();
  }
}

async function spawnRecovery(scratch) {
  const child = spawn(process.execPath, [SCRIPT, '--recover', scratch], {
    stdio: ['ignore', 'pipe', 'pipe'],
    env: process.env,
  });
  let stdout = '';
  let stderr = '';
  child.stdout.setEncoding('utf8');
  child.stderr.setEncoding('utf8');
  child.stdout.on('data', (value) => { stdout += value; });
  child.stderr.on('data', (value) => { stderr += value; });
  const exitCode = await new Promise((resolveExit, reject) => {
    child.once('error', reject);
    child.once('close', resolveExit);
  });
  if (exitCode !== 0) throw new Error(`recovery process failed (${exitCode}): ${stderr || stdout}`);
  return JSON.parse(stdout.trim());
}

async function openRuntime() {
  const addonPath = requiredAbsolute('NOCTIUM_REPLAY_ADDON');
  const runtimePath = requiredAbsolute('NOCTIUM_REPLAY_RUNTIME');
  const { openNoctium } = await import('../index.mjs');
  return { ...openNoctium({ addonPath, runtimePath }), addonPath, runtimePath };
}

async function runRecovery(scratch) {
  const { Client, Localnet } = await openRuntime();
  const configBytes = await readFile(join(scratch, 'localnet-config.json'));
  const localnetConfig = readJson(configBytes);
  const descriptorBytes = await readFile(join(scratch, 'client-descriptor.json'));
  const publicInfo = readJson(await readFile(join(scratch, 'public-info.json')));
  const contextPath = join(scratch, 'recovery-context.bin');
  const recoveryContext = await readFile(contextPath);
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  let localnet;
  let client;
  let chain;
  try {
    localnet = Localnet.open(configBytes, seed);
    chain = readJson(localnet.context());
    assert.equal(chain.profile, PROFILE);
    assert.equal(chain.genesis, GENESIS);
    client = Client.recover(descriptorBytes, recoveryContext);
  } catch (error) {
    try { localnet?.close(); } catch {}
    throw error;
  } finally {
    zero(seed);
    zero(recoveryContext);
    await rm(contextPath, { force: true });
  }
  try {
    const reloaded = drive(client, client.advance(), localnet);
    assert.ok(['step_done', 'ready'].includes(reloaded.status), JSON.stringify(reloaded));
    const observed = await observeReceipt(client, localnet);
    const committed = command(client, 'commit', localnet);
    assert.equal(committed.phase, 'Committed');
    assert.equal(committed.privateCommitted, true);
    assert.equal(committed.receipt.event, 'Call');
    assert.equal(committed.receipt.contractAddress, publicInfo.contractAddress);
    const journalAfterCommit = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
    const revisionAfterCommit = journalAfterCommit.namespaces[publicInfo.namespace]?.revision;
    assert.equal(revisionAfterCommit, 2, 'recovered commit did not advance the namespace to r2');
    const finalizedState = client.finalizedState();
    assert.equal(finalizedState.length, EXPECTED_STATE_BYTES);
    assert.equal(digest(finalizedState), STATE_SHA256);
    assert.equal(committed.receipt.contractStateSha256, digest(finalizedState));
    assert.equal(committed.receipt.contractStateBytes, finalizedState.length);
    const privateBytes = localnet.privateValue(publicInfo.namespace, KEY);
    const privateValue = readJson(privateBytes);
    zero(privateBytes);
    assert.equal(privateValue.value, '14');
    const retriedCommit = command(client, 'commit', localnet);
    assert.equal(retriedCommit.phase, 'Committed');
    assert.equal(retriedCommit.privateCommitted, true);
    assert.deepEqual(retriedCommit.receipt, committed.receipt);
    const journalAfterRetry = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
    const revisionAfterRetry = journalAfterRetry.namespaces[publicInfo.namespace]?.revision;
    assert.equal(revisionAfterRetry, revisionAfterCommit, 'retry changed the private namespace revision');
    const retriedPrivateBytes = localnet.privateValue(publicInfo.namespace, KEY);
    const retriedPrivateValue = readJson(retriedPrivateBytes);
    zero(retriedPrivateBytes);
    assert.equal(retriedPrivateValue.value, '14');
    return {
      recoveredInFreshProcess: true,
      phase: committed.phase,
      receipt: committed.receipt,
      observedReceipt: observed.receipt,
      finalizedStateBytes: finalizedState.length,
      finalizedStateSha256: digest(finalizedState),
      privateValue: privateValue.value,
      privateCommitted: committed.privateCommitted,
      privateRevisionAfterCommit: `r${revisionAfterCommit}`,
      retryCommit: {
        phase: retriedCommit.phase,
        privateCommitted: retriedCommit.privateCommitted,
        privateRevision: `r${revisionAfterRetry}`,
        privateValue: retriedPrivateValue.value,
      },
      chainHeightAtRecovery: chain.height,
    };
  } finally {
    try { client?.close(); } catch {}
    try { localnet?.close(); } catch {}
  }
}

async function runQualification() {
  const fixture = requiredAbsolute('NOCTIUM_REPLAY_FIXTURE');
  const parameters = requiredAbsolute('NOCTIUM_REPLAY_PARAMETERS');
  const endpoint = requiredLoopbackEndpoint();
  const bundlePath = join(fixture, 'bundle');
  const manifestBytes = await readFile(join(bundlePath, 'manifest.json'));
  assert.equal(digest(manifestBytes), BUNDLE_SHA256, 'fixture manifest pin changed');
  const srs = await readFile(join(fixture, 'web/srs'));
  assert.equal(digest(srs), SRS_SHA256, 'fixture K7 SRS pin changed');
  const dustSrs = await readFile(join(parameters, 'bls_midnight_2p13'));
  assert.equal(digest(dustSrs), DUST_SRS_SHA256, 'local development funding K13 pin changed');
  const clientDescriptor = readJson(await readFile(join(fixture, 'web/client.json')));
  assert.equal(clientDescriptor.policy.profile, PROFILE);
  assert.equal(clientDescriptor.policy.genesis, GENESIS);
  const { Target, Witness, Client, Localnet, addonPath, runtimePath } = await openRuntime();
  const experiments = join(REPOSITORY, 'build/experiments');
  await mkdir(experiments, { recursive: true });
  const scratch = await mkdtemp(join(experiments, 'node-sdk-replay.'));
  const seed = Buffer.alloc(32);
  seed[31] = 1;
  const nonce = attemptId();
  const namespace = `node-sdk-${nonce.slice(0, 24)}`;
  const policy = {
    networkId: 'undeployed',
    genesis: GENESIS,
    specVersion: 2_001_100,
    transactionVersion: 4,
    profile: PROFILE,
    maxDust: '10000000000000000000000',
  };
  const localnetConfig = {
    abiVersion: 1,
    policy,
    capabilities: clientDescriptor.capabilities,
    endpoint,
    timeoutMillis: 30_000,
    maxResponseBytes: 64 * 1024 * 1024,
    maxReplayBlocks: '100000',
    journalDirectory: join(scratch, 'client-journal'),
    parameterCache: parameters,
    parameterSource: 'https://srs.midnight.network/',
    dustSrsSha256: DUST_SRS_SHA256,
    publicDevelopmentGenesis: true,
  };
  const targetJournalDirectory = join(scratch, 'target-journal');
  await mkdir(localnetConfig.journalDirectory, { recursive: true, mode: 0o700 });
  await mkdir(targetJournalDirectory, { recursive: true, mode: 0o700 });
  const clientDescriptorBytes = jsonBytes(clientDescriptor);
  await writeFile(join(scratch, 'client-descriptor.json'), clientDescriptorBytes, { mode: 0o600 });
  await writeFile(join(scratch, 'localnet-config.json'), jsonBytes(localnetConfig), { mode: 0o600 });
  let localnet;
  let target;
  let deployment;
  let callClient;
  try {
    localnet = Localnet.open(jsonBytes(localnetConfig), seed);
    const startContext = readJson(localnet.context());
    assert.equal(startContext.profile, PROFILE);
    assert.equal(startContext.genesis, GENESIS);
    const ttl = Number(BigInt(startContext.blockTime) + 1800n);
    const stateConfiguration = Buffer.from('{"state":{"total":"0"}}');
    const targetDescriptor = {
      abiVersion: 1,
      profile: PROFILE,
      ttl,
      journalDirectory: targetJournalDirectory,
      operations: [{ bundleDirectory: bundlePath, trustedManifestSha256: BUNDLE_SHA256 }],
    };

    const tamperedBundle = join(scratch, 'tampered-bundle');
    await cp(bundlePath, tamperedBundle, { recursive: true, errorOnExist: true });
    const circuitPath = join(tamperedBundle, 'circuit/entrypoint.zkir');
    const alteredCircuit = await readFile(circuitPath);
    alteredCircuit[0] ^= 1;
    await writeFile(circuitPath, alteredCircuit);
    const alteredTargetDescriptor = {
      ...targetDescriptor,
      journalDirectory: join(scratch, 'tampered-target-journal'),
      operations: [{ bundleDirectory: tamperedBundle, trustedManifestSha256: BUNDLE_SHA256 }],
    };
    let artifactRejection;
    const alteredEntropy = randomBytes(32);
    try {
      const forged = Target.begin(jsonBytes(alteredTargetDescriptor), stateConfiguration, alteredEntropy);
      forged.close();
      throw new Error('tampered circuit unexpectedly passed the authenticated bundle check');
    } catch (error) {
      if (error.message === 'tampered circuit unexpectedly passed the authenticated bundle check') throw error;
      artifactRejection = { status: error.status, message: error.message };
      assert.equal(error.status, 1, error.message);
    } finally {
      zero(alteredEntropy);
    }

    const targetEntropy = randomBytes(32);
    try {
      target = Target.begin(jsonBytes(targetDescriptor), stateConfiguration, targetEntropy);
    } finally {
      zero(targetEntropy);
    }
    const targetMetadata = readJson(target.metadata);
    assert.equal(targetMetadata.profile, PROFILE);
    assert.ok(targetMetadata.contractAddress);
    const deployId = attemptId();
    const deploySetup = {
      hostContext: hostContext(namespace, deployId, false),
      stages: [],
    };
    deployment = target.startDeployment(Buffer.from('claim'), clientDescriptorBytes, jsonBytes(deploySetup));
    const deployed = await finalize(deployment, localnet);
    assert.equal(deployed.committed.receipt.event, 'Deploy');
    assert.equal(deployed.committed.receipt.contractAddress, targetMetadata.contractAddress);
    const initialState = deployment.takeState();
    deployment.close();
    deployment = null;
    assert.equal(privateValue(localnet, namespace, KEY), null);
    const journalState = readJson(await readFile(join(localnetConfig.journalDirectory, 'state.json')));
    const deployedNamespace = journalState.namespaces[namespace];
    assert.ok(deployedNamespace, 'deployment did not create its private namespace');
    assert.equal(deployedNamespace.revision, 1, 'unexpected deployment private revision');
    const callBaseRevision = `r${deployedNamespace.revision}`;

    const callAttempt = attemptId();
    const callDescriptor = {
      abiVersion: 1,
      operation: 'claim',
      k: 7,
      ttl,
      proofParametersSha256: SRS_SHA256,
    };
    const inputs = { expected: '14', seed: '7' };
    const context = hostContext(namespace, callAttempt, true, callBaseRevision);
    const witnessEntropy = randomBytes(32);
    let witness;
    try {
      witness = Witness.begin(
        target,
        initialState,
        jsonBytes(callDescriptor),
        jsonBytes(inputs),
        jsonBytes(context),
        srs,
        witnessEntropy,
      );
    } finally {
      zero(witnessEntropy);
    }
    const providerCalls = [];
    let sourceCompleted = false;
    for (let step = 0; step < 64; step += 1) {
      const status = readJson(witness.advance());
      if (status.status === 'completed') {
        sourceCompleted = true;
        break;
      }
      assert.equal(status.status, 'need_host', JSON.stringify(status));
      const request = status.request;
      assert.equal(request.attemptId, callAttempt);
      const privateRequestBytes = witness.privateRequest();
      const privateRequest = readJson(privateRequestBytes);
      zero(privateRequestBytes);
      assert.equal(privateRequest.requestId, request.requestId);
      assert.equal(privateRequest.attemptId, callAttempt);
      providerCalls.push(privateRequest.name);
      let value;
      if (privateRequest.name === 'cache') {
        assert.equal(privateRequest.operation, READ);
        assert.equal(privateRequest.arguments.key, KEY);
        assert.equal(privateRequest.invocationWrites[KEY].value, '1');
        value = '1';
      } else if (privateRequest.name === 'lookup') {
        assert.equal(privateRequest.operation, LOOKUP);
        assert.equal(privateRequest.arguments.seed, '7');
        assert.equal(privateRequest.invocationWrites[KEY].value, '1');
        value = '14';
      } else {
        throw new Error(`unexpected witness provider: ${privateRequest.name}`);
      }
      const reply = {
        protocolVersion: 2,
        requestId: request.requestId,
        attemptId: request.attemptId,
        outcome: 'value',
        operation: request.operation,
        capability: request.capability,
        schema: request.schema,
        value,
      };
      assert.equal(readJson(witness.resume(jsonBytes(reply))).status, 'accepted');
    }
    assert.equal(sourceCompleted, true, 'typed witness did not complete');
    assert.deepEqual(providerCalls, ['cache', 'cache', 'lookup', 'cache', 'lookup']);
    const provingEntropy = randomBytes(32);
    try {
      callClient = witness.startClient(clientDescriptorBytes, provingEntropy);
    } finally {
      zero(provingEntropy);
    }
    const prepared = command(callClient, 'prepare', localnet);
    assert.equal(prepared.status, 'step_done');
    const uncertain = commandWithDroppedSubmitAck(callClient, localnet);
    assert.equal(uncertain.phase, 'Uncertain');
    assert.equal(privateValue(localnet, namespace, KEY), null);
    const recoveryContext = callClient.recoveryContext();
    try {
      await writePrivate(join(scratch, 'recovery-context.bin'), recoveryContext);
    } finally {
      zero(recoveryContext);
    }
    await writeFile(join(scratch, 'public-info.json'), jsonBytes({
      namespace,
      contractAddress: targetMetadata.contractAddress,
      startHeight: startContext.height,
      deploymentReceipt: deployed.committed.receipt,
      artifactRejection,
    }), { mode: 0o600 });
    callClient.close();
    callClient = null;
    localnet.close();
    localnet = null;
    const recovered = await spawnRecovery(scratch);
    target.close();
    target = null;
    assert.equal(recovered.recoveredInFreshProcess, true);
    assert.equal(recovered.phase, 'Committed');
    assert.equal(recovered.privateValue, '14');
    assert.equal(recovered.finalizedStateSha256, STATE_SHA256);
    assert.equal(recovered.privateRevisionAfterCommit, 'r2');
    assert.equal(recovered.retryCommit.phase, 'Committed');
    assert.equal(recovered.retryCommit.privateCommitted, true);
    assert.equal(recovered.retryCommit.privateRevision, 'r2');
    assert.equal(recovered.retryCommit.privateValue, '14');
    return {
      profile: PROFILE,
      genesis: GENESIS,
      fixture: {
        manifestSha256: BUNDLE_SHA256,
        srsSha256: SRS_SHA256,
        dustSrsSha256: DUST_SRS_SHA256,
        addonSha256: digest(await readFile(addonPath)),
        runtimeSha256: digest(await readFile(runtimePath)),
      },
      startHeight: startContext.height,
      namespace,
      contractAddress: targetMetadata.contractAddress,
      providerCalls,
      alteredArtifactRejected: artifactRejection,
      lostSubmissionAcknowledgementRecovered: recovered.recoveredInFreshProcess,
      deploymentReceipt: deployed.committed.receipt,
      callReceipt: recovered.receipt,
      finalizedStateBytes: recovered.finalizedStateBytes,
      finalizedStateSha256: recovered.finalizedStateSha256,
      privateValue: recovered.privateValue,
      privateCommitted: recovered.privateCommitted,
      privateRevisionAfterCommit: recovered.privateRevisionAfterCommit,
      retryCommit: recovered.retryCommit,
      receiptAlterationRejected: false,
      receiptAlterationBoundary: 'Node C ABI has no constructor for arbitrary checked receipt replies.',
    };
  } finally {
    zero(seed);
    try { callClient?.close(); } catch {}
    try { deployment?.close(); } catch {}
    try { target?.close(); } catch {}
    try { localnet?.close(); } catch {}
    await rm(scratch, { recursive: true, force: true });
  }
}

async function runWorker() {
  if (workerData.mode === 'recover') return runRecovery(workerData.scratch);
  return runQualification();
}

if (isMainThread) {
  const mode = process.argv[2] === '--recover' ? 'recover' : 'run';
  const scratch = process.argv[3];
  const worker = new Worker(new URL(import.meta.url), { workerData: { mode, scratch } });
  worker.once('message', (message) => {
    if (message.ok) process.stdout.write(`${JSON.stringify(message.result)}\n`);
    else {
      process.stderr.write(`${message.error}\n`);
      process.exitCode = 1;
    }
  });
  worker.once('error', (error) => {
    process.stderr.write(`${error.stack || error}\n`);
    process.exitCode = 1;
  });
} else {
  try {
    parentPort.postMessage({ ok: true, result: await runWorker() });
  } catch (error) {
    parentPort.postMessage({ ok: false, error: error.stack || String(error) });
  }
}
