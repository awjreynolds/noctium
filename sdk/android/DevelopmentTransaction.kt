package org.noctium.sdk

import org.json.JSONObject

/** The authenticated loopback-only development adapter. Omit the seed for recovery. */
class DevelopmentLocalnet(configuration: ByteArray, developmentSeed: ByteArray = byteArrayOf()) : AutoCloseable {
    private var handle = LocalnetBridge.open(configuration, developmentSeed)

    fun context(): ByteArray = withHandle(LocalnetBridge::context)

    /** Reads a host-private value from the development journal. */
    fun privateValue(namespace: String, key: String): ByteArray = withHandle {
        LocalnetBridge.privateValue(it, JSONObject().put("namespace", namespace).put("key", key).bytes())
    }

    @Synchronized
    internal fun <T> withHandle(action: (Long) -> T): T {
        if (handle == 0L) throw NoctiumFailure(2)
        return action(handle)
    }

    @Synchronized
    override fun close() {
        if (handle != 0L) {
            LocalnetBridge.close(handle)
            handle = 0L
        }
    }
}

/** Starts the proof's retained deployment with an explicit empty or staged journal setup. */
fun NativeProof.startDevelopmentDeployment(descriptor: ByteArray, setup: ByteArray): DevelopmentTransaction =
    withHandle { DevelopmentTransaction(LocalnetBridge.start(it, 0, descriptor, setup)) }

/**
 * Starts a call prepared with explicit inputs and the supplied host journal setup.
 * The call is proved on the deployment's initial state. Once the deployed contract has any other state,
 * `PREPARE` ends as [DevelopmentTransaction.Refusal.StaleState] and no call from this handle can succeed.
 */
fun NativeProof.startDevelopmentCall(descriptor: ByteArray, setup: ByteArray): DevelopmentTransaction =
    withHandle { DevelopmentTransaction(LocalnetBridge.start(it, 1, descriptor, setup)) }

/**
 * Transfers the completed witness and its staged private writes into the proved call.
 * The call is proved on the deployment's initial state. Once the deployed contract has any other state,
 * `PREPARE` ends as [DevelopmentTransaction.Refusal.StaleState] and no call from this handle can succeed.
 */
fun NativeProof.startDevelopmentCall(descriptor: ByteArray): DevelopmentTransaction =
    withHandle { DevelopmentTransaction(LocalnetBridge.startFromWitness(it, descriptor)) }

/**
 * The action an application expects its wallet owner to fund and sign. Only a call names an
 * entrypoint. [maxDust] is the policy's fee limit in atomic DUST, not a quote.
 */
data class ApprovalSubject(
    val profile: String,
    val attemptId: String,
    val contractAddress: String,
    val event: String,
    val entrypoint: String?,
    val networkId: String,
    val maxDust: String,
    val intentSha256: String,
)

/**
 * One funding or signing request from Rust, copied from its pending bytes. Show it to the owner,
 * then pass the same value to [DevelopmentTransaction.resolve] to approve it.
 */
class ApprovalRequest internal constructor(
    val operation: String,
    val requestId: String,
    val capability: String,
    val subject: ApprovalSubject,
) {
    override fun equals(other: Any?): Boolean =
        other is ApprovalRequest && operation == other.operation && requestId == other.requestId &&
            capability == other.capability && subject == other.subject

    override fun hashCode(): Int = listOf(operation, requestId, capability, subject).hashCode()

    internal companion object {
        const val FUNDING = "funding.native.v1"
        const val SIGNING = "approval.sign.v1"

        /** Returns null when the pending request needs no owner decision. */
        fun read(step: JSONObject): ApprovalRequest? {
            val operation = step.opt("operation")
            if (operation != FUNDING && operation != SIGNING) return null
            fun text(key: String) = (step.opt(key) as? String)?.takeIf { it.isNotEmpty() } ?: throw NoctiumFailure(4)
            val event = text("event")
            val entrypoint = when (event) {
                "Call" -> text("entrypoint")
                "Deploy", "Maintain" -> if (step.opt("entrypoint") == JSONObject.NULL) null else throw NoctiumFailure(4)
                else -> throw NoctiumFailure(4)
            }
            if (step.isNull("intentSha256")) throw NoctiumFailure(9)
            val digest = step.opt("intentSha256") as? String ?: throw NoctiumFailure(10)
            if (!digest.matches(Regex("[0-9a-f]{64}"))) throw NoctiumFailure(10)
            return ApprovalRequest(text("operation"), text("requestId"), text("capability"),
                ApprovalSubject(text("profile"), text("attemptId"), text("contractAddress"), event, entrypoint,
                    text("networkId"), text("maxDust"), digest))
        }
    }
}

/** Drives the shared native transaction state machine. Run these calls on a worker thread. */
class DevelopmentTransaction internal constructor(
    private var handle: Long,
) : AutoCloseable {
    enum class Command { PREPARE, SUBMIT, OBSERVE, COMMIT, CANCEL, DEADLINE, RELOAD, DISCARD }

    /**
     * An ended step that needs its own response from the application.
     * No private write was committed for any of them.
     */
    sealed class Refusal {
        /**
         * The contract state changed after the call was proved. The wallet was not asked.
         * A witness or proof handle keeps its initial contract state, so no call from this handle can succeed now.
         * A call on a later state needs `noctium_client_contract_call_start` or
         * `noctium_client_contract_witness_start` from the C ABI, which this package does not wrap.
         */
        data object StaleState : Refusal()
        /**
         * The chain's ledger parameters differ from the ones that the call was proved with. A difference in the
         * fee prices alone is accepted. The wallet was not asked.
         * Read the parameters from the chain again and prove a new call.
         */
        data object OutsideTimeToDismiss : Refusal()
        data object ChainParametersChanged : Refusal()
        /**
         * The journal holds no such attempt. Do not wait for this attempt.
         * This says nothing about the chain. If the journal was lost, read the contract state first.
         */
        data object NoRecord : Refusal()
        /**
         * Another finalized transaction carried this attempt, so it can never land again. It may have failed there.
         * Read the contract state before deciding what to do. Never repeat the call blindly.
         */
        data object IncludedElsewhere : Refusal()
        /**
         * The call is finalized and took effect. Another transaction also changed the contract after the call
         * was prepared. Never repeat the call. Keep the journal record, because it holds the staged private
         * values. Read the contract state and reconcile them.
         */
        data object StateSuperseded : Refusal()
        /**
         * The call is finalized, but it failed in part. The fee was taken. [guaranteedPartApplied] is true when
         * the part before the checkpoint, or token movements, also took effect.
         * Read the contract state and the balances. Never repeat the call blindly.
         */
        data class FailedInPart(val guaranteedPartApplied: Boolean) : Refusal()
        /**
         * Not final. A relay reports that the attempt expired, and Rust could not check that. The transaction may
         * still land, so a replacement can take effect twice. Observe again. [DevelopmentLocalnet] never reports it.
         */
        data object ReportedExpired : Refusal()
        /**
         * Final. The attempt can never land. Either the chain adapter reported from the first submission that no
         * node can have taken it, or its time to live passed and Rust's own complete scan of finalized blocks did
         * not find it. Prove a new call if it is still needed.
         */
        data object Rejected : Refusal()
        /**
         * The call was accepted and took effect, but the private store held another revision, so none of the
         * call's private writes was applied. Never repeat the call. Keep the journal record, because it holds the
         * staged private values. Read the contract state and reconcile the private state.
         */
        data object Conflicted : Refusal()

        companion object {
            /** Returns null for a request, every other finished step and every other error. */
            fun read(step: ByteArray): Refusal? {
                val status = JSONObject(step.toString(Charsets.UTF_8))
                return when (status.opt("status")) {
                    "step_error" -> when (status.opt("error")) {
                        "noctium_client_StaleState" -> StaleState
                        "noctium_client_OutsideTimeToDismiss" -> OutsideTimeToDismiss
                        "noctium_client_ChainParametersChanged" -> ChainParametersChanged
                        "noctium_client_NoRecord" -> NoRecord
                        "noctium_client_IncludedElsewhere" -> IncludedElsewhere
                        "noctium_client_StateSuperseded" -> StateSuperseded
                        "noctium_client_FailedInPart" ->
                            FailedInPart(status.opt("guaranteedPartApplied") as? Boolean ?: throw NoctiumFailure(4))
                        "noctium_client_ReportedExpired" -> ReportedExpired
                        else -> null
                    }
                    "step_done" -> when (status.opt("phase").takeIf { status.opt("durableAcknowledged") == true }) {
                        // Rust journals this phase only when the state at the checkpoint is the one it predicted.
                        "PartiallyAccepted" -> FailedInPart(true)
                        "Rejected" -> Rejected
                        "Conflicted" -> Conflicted
                        else -> null
                    }
                    else -> null
                }
            }
        }
    }

    companion object {
        /**
         * Restores one attempt from the journal. Supply the transaction ID saved outside that journal
         * before submission. If the record holds any other transaction, the first step reports
         * `noctium_client_Identity` and Rust refuses to act on it.
         */
        fun recover(
            descriptor: ByteArray, context: ByteArray, expectedTransactionId: String,
        ): DevelopmentTransaction = DevelopmentTransaction(
            LocalnetBridge.recover(descriptor, context, expectedTransactionId.toByteArray(Charsets.UTF_8)))
    }

    @Synchronized
    fun send(command: Command): ByteArray =
        LocalnetBridge.command(activeHandle(), command.name.lowercase().toByteArray(Charsets.UTF_8))

    @Synchronized
    fun advance(): ByteArray = LocalnetBridge.advance(activeHandle())

    /**
     * Reads the funding or signing request to show the owner. Refuses one for any other action.
     * Returns null when the pending request needs no owner decision.
     */
    @Synchronized
    fun approvalRequest(pending: ByteArray, expecting: ApprovalSubject): ApprovalRequest? {
        // The caller could change its array between two reads.
        val copy = pending.copyOf()
        if (!advance().contentEquals(copy)) throw NoctiumFailure(4)
        val request = ApprovalRequest.read(JSONObject(copy.toString(Charsets.UTF_8))) ?: return null
        if (request.subject.intentSha256 != expecting.intentSha256) throw NoctiumFailure(10)
        if (request.subject != expecting) throw NoctiumFailure(4)
        return request
    }

    /**
     * Resolves the exact pending request. Funding needs the owner's approval of that request.
     * Signing without approval records a refusal. Other requests accept no approval.
     */
    @Synchronized
    fun resolve(pending: ByteArray, using: DevelopmentLocalnet, approving: ApprovalRequest? = null): ByteArray {
        val copy = pending.copyOf()
        val request = ApprovalRequest.read(JSONObject(copy.toString(Charsets.UTF_8)))
        if (request != null && approving != null && request.subject.intentSha256 != approving.subject.intentSha256)
            throw NoctiumFailure(10)
        if ((approving != null || request?.operation == ApprovalRequest.FUNDING) && approving != request) {
            throw NoctiumFailure(1)
        }
        return respond(copy) { metadata ->
            using.withHandle { adapter ->
                if (approving == null) {
                    LocalnetBridge.resolve(activeHandle(), adapter, false, metadata, null)
                } else {
                    val sign = approving.operation == ApprovalRequest.SIGNING
                    withEntropy { LocalnetBridge.resolve(activeHandle(), adapter, sign, metadata, it) }
                }
            }
        }
    }

    @Synchronized
    fun reportServiceFailure(pending: ByteArray): ByteArray = fail(pending.copyOf())

    /** Store these private bytes securely before submit for process recovery. */
    @Synchronized
    fun recoveryContext(): ByteArray = LocalnetBridge.recoveryContext(activeHandle())

    @Synchronized
    fun finalizedState(): ByteArray = LocalnetBridge.finalizedState(activeHandle())

    @Synchronized
    fun sealedTransaction(): ByteArray = LocalnetBridge.sealedTransaction(activeHandle())

    /** Retains the handle if the runtime refuses to detach unresolved work. */
    @Synchronized
    override fun close() {
        if (handle != 0L) {
            LocalnetBridge.detach(handle)
            handle = 0L
        }
    }

    /**
     * Releases the handle, reloading the journal record first when Rust needs to confirm it.
     * Pending requests fail. Nothing is funded, signed or broadcast. A refusal keeps the handle.
     */
    @Synchronized
    fun close(using: DevelopmentLocalnet) {
        try {
            return close()
        } catch (refusal: NoctiumFailure) {
            if (refusal.status != 3) throw refusal
        }
        settle(LocalnetBridge.advance(activeHandle()))
        val failure = runCatching {
            var pending = send(Command.RELOAD)
            for (attempt in 0 until 16) {
                if (operation(pending) != "journal.load.v1") break
                pending = respond(pending) { metadata ->
                    using.withHandle { LocalnetBridge.resolve(activeHandle(), it, false, metadata, null) }
                }
            }
            settle(pending)
            if (JSONObject(pending.toString(Charsets.UTF_8)).opt("error") == "noctium_client_NoRecord") {
                send(Command.DISCARD)
            }
        }.exceptionOrNull()
        try {
            close()
        } catch (refusal: NoctiumFailure) {
            failure?.let(refusal::addSuppressed)
            throw refusal
        }
    }

    private fun settle(initial: ByteArray) {
        var pending = initial
        for (attempt in 0 until 16) {
            if (operation(pending) == null) break
            pending = fail(pending)
        }
    }

    private fun operation(pending: ByteArray): String? {
        val step = JSONObject(pending.toString(Charsets.UTF_8))
        return if (step.opt("status") == "need_host") step.getString("operation") else null
    }

    private fun fail(pending: ByteArray): ByteArray = respond(pending) { metadata ->
        LocalnetBridge.resolve(activeHandle(), 0, false, metadata, null)
    }

    private fun activeHandle(): Long {
        if (handle == 0L) throw NoctiumFailure(2)
        return handle
    }

    private inline fun respond(pending: ByteArray, action: (ByteArray) -> ByteArray): ByteArray {
        val current = LocalnetBridge.advance(activeHandle())
        if (!current.contentEquals(pending)) throw NoctiumFailure(4)
        val step = JSONObject(current.toString(Charsets.UTF_8))
        if (step.getString("status") != "need_host") throw NoctiumFailure(3)
        val correlation = JSONObject()
        for (key in listOf("abiVersion", "requestId", "operation", "capability", "schema", "profile")) {
            correlation.put(key, step.get(key))
        }
        if (step.has("intentSha256")) correlation.put("intentSha256", step.get("intentSha256"))
        return action(correlation.bytes())
    }
}

private fun JSONObject.bytes(): ByteArray = toString().toByteArray(Charsets.UTF_8)

internal object LocalnetBridge {
    init { System.loadLibrary("noctium_jni") }

    external fun open(configuration: ByteArray, seed: ByteArray): Long
    external fun context(adapter: Long): ByteArray
    external fun privateValue(adapter: Long, query: ByteArray): ByteArray
    external fun close(adapter: Long)
    external fun start(proof: Long, kind: Int, descriptor: ByteArray, setup: ByteArray): Long
    external fun startFromWitness(proof: Long, descriptor: ByteArray): Long
    external fun recover(descriptor: ByteArray, context: ByteArray, transactionId: ByteArray): Long
    external fun command(transaction: Long, command: ByteArray): ByteArray
    external fun advance(transaction: Long): ByteArray
    external fun resolve(transaction: Long, adapter: Long, approve: Boolean, metadata: ByteArray, entropy: ByteArray?): ByteArray
    external fun recoveryContext(transaction: Long): ByteArray
    external fun finalizedState(transaction: Long): ByteArray
    external fun sealedTransaction(transaction: Long): ByteArray
    external fun detach(transaction: Long)
}
