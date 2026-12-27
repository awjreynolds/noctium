import { createRequire } from 'node:module';
import { isAbsolute } from 'node:path';

const require = createRequire(import.meta.url);
const EMPTY = Buffer.alloc(0);
const COMMANDS = new Set(['prepare', 'submit', 'observe', 'commit', 'cancel', 'deadline', 'reload', 'discard']);

function buffer(value, name) {
  if (!Buffer.isBuffer(value)) throw new TypeError(name + ' must be a Buffer');
  return value;
}
function correlation(pending) {
  const value = JSON.parse(buffer(pending, 'pending').toString('utf8'));
  for (const key of ['requestId', 'operation', 'capability', 'schema', 'profile']) {
    if (typeof value[key] !== 'string' || value[key].length === 0) {
      throw new TypeError('Missing pending ' + key);
    }
  }
  if (value.abiVersion !== 1) throw new TypeError('Unexpected pending ABI version');
  return Buffer.from(JSON.stringify({
    abiVersion: 1,
    requestId: value.requestId,
    operation: value.operation,
    capability: value.capability,
    schema: value.schema,
    intentSha256: value.intentSha256,
    profile: value.profile,
  }));
}

// The addon and the Rust runtime are selected by absolute paths. All methods
// are synchronous. Drive proving and network work on a Node worker thread.
export function openNoctium({ addonPath, runtimePath }) {
  if (typeof addonPath !== 'string' || !isAbsolute(addonPath) ||
      typeof runtimePath !== 'string' || !isAbsolute(runtimePath)) {
    throw new TypeError('Absolute addonPath and runtimePath are required');
  }
  const native = require(addonPath);
  native.loadRuntime(runtimePath);

  class Owned {
    #handle;
    #release;
    constructor(handle, release) {
      this.#handle = handle;
      this.#release = release;
    }
    active() {
      if (this.#handle === null) throw new Error('Noctium handle is closed or consumed');
      return this.#handle;
    }
    consume() {
      this.active();
      this.#handle = null;
    }
    close() {
      if (this.#handle === null) return;
      this.#release(this.#handle);
      this.#handle = null;
    }
    [Symbol.dispose]() { this.close(); }
  }

  class PreparedCall extends Owned {
    constructor(descriptor, inputs, callerParameters, calleeParameters = EMPTY) {
      super(native.prepareCall(buffer(descriptor, 'descriptor'), buffer(inputs, 'inputs'),
        buffer(callerParameters, 'callerParameters'), buffer(calleeParameters, 'calleeParameters')),
        native.proofFree);
    }
    summary() { return native.proofAdvance(this.active()); }
    outputs() { return native.preparedOutputs(this.active()); }
  }

  class State extends Owned {
    constructor(handle) { super(handle, native.stateFree); }
  }

  class Target extends Owned {
    constructor(handle, metadata) {
      super(handle, native.targetFree);
      this.metadata = metadata;
    }
    static begin(descriptor, stateConfiguration, entropy) {
      const result = native.targetBegin(buffer(descriptor, 'descriptor'),
        buffer(stateConfiguration, 'stateConfiguration'), buffer(entropy, 'entropy'));
      return new Target(result.handle, result.metadata);
    }
    // The checked restore descriptor accepts optional stagedVerifier with a
    // prior bundle descriptor and bootstrapKeyHex, a canonical lowercase hex
    // tagged Schnorr verifying key.
    static restore(descriptor, stateConfiguration, entropy, deploymentAttemptId) {
      const result = native.targetRestore(buffer(descriptor, 'descriptor'),
        buffer(stateConfiguration, 'stateConfiguration'), buffer(entropy, 'entropy'),
        buffer(deploymentAttemptId, 'deploymentAttemptId'));
      return new Target(result.handle, result.metadata);
    }
    // Compare both keys of every operation with keys made from its circuit. A deployment
    // and a verifier replacement are refused before this.
    checkKeys(descriptor, parameters) {
      native.targetCheckKeys(this.active(), buffer(descriptor, 'descriptor'),
        buffer(parameters, 'parameters'));
    }
    startDeployment(operation, clientDescriptor, setup) {
      return new Client(native.deploymentStart(this.active(),
        buffer(operation, 'operation'), buffer(clientDescriptor, 'clientDescriptor'),
        buffer(setup, 'setup')));
    }
    recoverCall(attemptId, transactionId, clientDescriptor, recoveryContext) {
      return new Client(native.callRecover(this.active(), buffer(attemptId, 'attemptId'),
        buffer(transactionId, 'transactionId'), buffer(clientDescriptor, 'clientDescriptor'),
        buffer(recoveryContext, 'recoveryContext')));
    }
    recoverMaintenance(attemptId, transactionId, clientDescriptor, recoveryContext) {
      return new Client(native.maintenanceRecover(this.active(), buffer(attemptId, 'attemptId'),
        buffer(transactionId, 'transactionId'), buffer(clientDescriptor, 'clientDescriptor'),
        buffer(recoveryContext, 'recoveryContext')));
    }
    submitPreparedMaintenance(attemptId, transactionId, clientDescriptor, recoveryContext) {
      return new Client(native.maintenanceSubmitPrepared(this.active(), buffer(attemptId, 'attemptId'),
        buffer(transactionId, 'transactionId'), buffer(clientDescriptor, 'clientDescriptor'),
        buffer(recoveryContext, 'recoveryContext')));
    }
    // Describe the unsigned update for this exact state. The state stays usable.
    proposeMaintenance(state, request) {
      if (!(state instanceof State)) throw new TypeError('Expected State from this runtime');
      return native.maintenancePropose(this.active(), state.active(), buffer(request, 'request'));
    }
    // Consumes the state only when Rust accepts the owner's signature.
    startMaintenance(state, request, signature, clientDescriptor, setup, entropy) {
      if (!(state instanceof State)) throw new TypeError('Expected State from this runtime');
      const handle = native.maintenanceStart(this.active(), state.active(), buffer(request, 'request'),
        buffer(signature, 'signature'), buffer(clientDescriptor, 'clientDescriptor'),
        buffer(setup, 'setup'), buffer(entropy, 'entropy'));
      state.consume();
      return new Client(handle);
    }
  }

  class Witness extends Owned {
    constructor(handle) { super(handle, native.witnessFree); }
    static begin(target, state, callDescriptor, inputs, hostContext, chainParameters, srs, entropy) {
      if (!(target instanceof Target) || !(state instanceof State)) {
        throw new TypeError('Expected Target and State from this runtime');
      }
      const handle = native.witnessBegin(target.active(), state.active(),
        buffer(callDescriptor, 'callDescriptor'), buffer(inputs, 'inputs'),
        buffer(hostContext, 'hostContext'), buffer(chainParameters, 'chainParameters'),
        buffer(srs, 'srs'), buffer(entropy, 'entropy'));
      state.consume();
      return new Witness(handle);
    }
    advance() { return native.witnessAdvance(this.active()); }
    privateRequest() { return native.witnessPrivateRequest(this.active()); }
    resume(reply) { return native.witnessResume(this.active(), buffer(reply, 'reply')); }
    proveResult(entropy) {
      return native.witnessProveResult(this.active(), buffer(entropy, 'entropy'));
    }
    cancel() {
      const state = native.witnessCancel(this.active());
      this.consume();
      return new State(state);
    }
    startClient(clientDescriptor, entropy) {
      const client = native.clientStartWitness(this.active(),
        buffer(clientDescriptor, 'clientDescriptor'), buffer(entropy, 'entropy'));
      this.consume();
      return new Client(client);
    }
  }

  class Localnet extends Owned {
    constructor(handle) { super(handle, native.localnetFree); }
    static open(configuration, developmentSeed = EMPTY) {
      return new Localnet(native.localnetOpen(buffer(configuration, 'configuration'),
        buffer(developmentSeed, 'developmentSeed')));
    }
    context() { return native.localnetContext(this.active()); }
    privateValue(namespace, key) {
      if (typeof namespace !== 'string' || typeof key !== 'string') {
        throw new TypeError('Expected namespace and key strings');
      }
      return native.localnetPrivateValue(this.active(),
        Buffer.from(JSON.stringify({ namespace, key })));
    }
  }

  class Client extends Owned {
    constructor(handle) { super(handle, native.clientDetach); }
    // Rust refuses a journal record that holds any other transaction.
    static recover(descriptor, recoveryContext, transactionId) {
      if (typeof transactionId !== 'string') throw new TypeError('transactionId must be a string');
      return new Client(native.clientRecover(buffer(descriptor, 'descriptor'),
        buffer(recoveryContext, 'recoveryContext'), Buffer.from(transactionId)));
    }
    command(name) {
      if (!COMMANDS.has(name)) throw new TypeError('Unknown client command');
      return native.clientCommand(this.active(), Buffer.from(name));
    }
    advance() { return native.clientAdvance(this.active()); }
    recoveryContext() { return native.clientRecoveryContext(this.active()); }
    sealedTransaction() { return native.clientTransaction(this.active()); }
    finalizedState() { return native.clientReceiptState(this.active()); }
    receiptCell(request, plan) {
      return native.ledgerCell(buffer(request, 'request'), buffer(plan, 'plan'), this.finalizedState());
    }
    receiptMapLookup(request, plan) {
      return native.ledgerMapLookup(buffer(request, 'request'), buffer(plan, 'plan'),
        native.clientReceiptState(this.active()));
    }
    takeState() { return new State(native.stateTake(this.active())); }
    #respond(pending, makeReply) {
      const metadata = correlation(pending);
      if (!this.advance().equals(pending)) throw new Error('Pending request changed');
      const request = native.clientRequest(this.active());
      let reply = null;
      let outcome;
      let failure = null;
      try {
        reply = makeReply(request);
        outcome = native.clientResume(this.active(), metadata, reply);
      } catch (error) {
        failure = error;
      }
      // Resume consumes its reply and revokes this client's request on success.
      // On rejection both tokens remain live. The C ABI reports INVALID_HANDLE
      // when a consumed token is released again.
      for (const token of [reply, request]) {
        if (token === null) continue;
        try {
          native.serviceFree(token);
        } catch (error) {
          if (error.status !== 2 && failure === null) failure = error;
        }
      }
      if (failure !== null) throw failure;
      return outcome;
    }
    resolve(pending, localnet, { approveSigning = false, entropy = EMPTY, intentSha256 } = {}) {
      if (!(localnet instanceof Localnet)) throw new TypeError('Expected Localnet from this runtime');
      const {operation, intentSha256: pendingDigest} = JSON.parse(correlation(pending).toString('utf8'));
      if (approveSigning && operation !== 'approval.sign.v1') {
        throw new TypeError('Approval applies only to a signing request');
      }
      const needsEntropy = operation === 'funding.native.v1' ||
        (operation === 'approval.sign.v1' && approveSigning);
      buffer(entropy, 'entropy');
      if (needsEntropy && entropy.length !== 32) {
        throw new TypeError('Fresh 32-byte host entropy is required');
      }
      if (!needsEntropy && entropy.length !== 0) {
        throw new TypeError('Entropy is not used by this host request');
      }
      if (needsEntropy) {
        if (intentSha256 == null || pendingDigest == null) throw new TypeError('missing_intent_sha256');
        if (typeof intentSha256 !== 'string' || !/^[0-9a-f]{64}$/.test(intentSha256) || pendingDigest !== intentSha256)
          throw new TypeError('intent_sha256_mismatch');
      }
      return this.#respond(pending, (request) =>
        native.localnetResolve(localnet.active(), request, approveSigning, entropy));
    }
    reportServiceFailure(pending) {
      return this.#respond(pending, (request) => native.serviceFailure(request));
    }
  }
  return { Target, Witness, Client, Localnet, PreparedCall };
}
