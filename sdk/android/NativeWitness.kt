package org.noctium.sdk

import java.security.SecureRandom
import org.json.JSONObject

/** Owns an authenticated target and one bound witness session. */
class NativeWitness private constructor(
    private var target: Long,
    val session: WitnessSession,
    private val chainParameters: ByteArray,
    private val parameters: ByteArray,
) : AutoCloseable {
    companion object {
        /**
         * Pass the exact control plan bytes held in the authenticated bundle.
         * [chainParameters] holds the current ledger parameters of the chain that will run the call, in tagged
         * Ledger 10 encoding. Read them again for each attempt. Empty, malformed or oversized bytes give status 8
         * before the session exists, so no provider is asked in a call that cannot be proved.
         */
        fun open(
            targetDescriptor: ByteArray, initialState: ByteArray, chainParameters: ByteArray, parameters: ByteArray,
            plan: ByteArray, begin: ByteArray,
        ): NativeWitness {
            val checked = chainParameters.copyOf()
            Native.checkChainParameters(checked)
            val target = withEntropy { Native.targetOpen(targetDescriptor, initialState, parameters, it) }
            try {
                val session = WitnessSession.openBound(target, plan, begin)
                return NativeWitness(target, session, checked, parameters)
            } catch (error: Throwable) {
                Native.targetClose(target)
                throw error
            }
        }
    }

    /** Consumes the completed session and its target on success. */
    @Synchronized
    fun prepareProof(descriptor: ByteArray): NativeProof {
        check(target != 0L) { "Noctium witness target is closed" }
        val proof = session.consume { witness ->
            withEntropy { Native.proofPrepare(target, witness, descriptor, chainParameters, parameters, it) }
        }
        target = 0L
        return NativeProof(proof)
    }

    @Synchronized
    override fun close() {
        session.close()
        if (target != 0L) {
            Native.targetClose(target)
            target = 0L
        }
    }
}

class PreparedCall(
    descriptor: ByteArray, inputs: ByteArray, callerParameters: ByteArray,
    calleeParameters: ByteArray = byteArrayOf(),
) : AutoCloseable {
    private var handle = Native.prepareCall(descriptor, inputs, callerParameters, calleeParameters)

    @Synchronized
    fun summary(): ByteArray {
        check(handle != 0L) { "Prepared call is closed" }
        return Native.proofAdvance(handle)
    }

    @Synchronized
    override fun close() {
        if (handle != 0L) {
            Native.proofClose(handle)
            handle = 0L
        }
    }
}

/** A native proof session. Run the synchronous prover on a worker thread. */
class NativeProof internal constructor(private var handle: Long) : AutoCloseable {
    companion object {
        /**
         * Prepares a call from explicit inputs and initial state using an authenticated bundle.
         * [chainParameters] holds the current ledger parameters of the chain that will run the call, in tagged
         * Ledger 10 encoding. Read them again for each attempt. Empty, malformed or oversized bytes give
         * status 8.
         */
        fun open(
            descriptor: ByteArray, configuration: ByteArray, chainParameters: ByteArray, parameters: ByteArray,
        ): NativeProof =
            NativeProof(withEntropy { Native.proofOpen(descriptor, configuration, chainParameters, parameters, it) })
    }

    /** Generates and verifies the local proof before returning the public intent projection. */
    @Synchronized
    fun proveLocally(): ByteArray {
        val proof = activeHandle()
        val request = JSONObject(Native.proofAdvance(proof).toString(Charsets.UTF_8))
        check(request.getString("status") == "need_proof") { "Noctium proof is no longer pending" }
        val reply = JSONObject()
        for (key in listOf("abiVersion", "requestId", "operation", "capability", "profile")) {
            reply.put(key, request.get(key))
        }
        val response = withEntropy { Native.proofGenerate(proof, it) }
        return Native.proofAttach(proof, reply.toString().toByteArray(Charsets.UTF_8), response)
    }

    @Synchronized
    fun cancel() = Native.proofCancel(activeHandle())

    @Synchronized
    internal fun <T> withHandle(action: (Long) -> T): T = action(activeHandle())

    @Synchronized
    override fun close() {
        if (handle != 0L) {
            Native.proofClose(handle)
            handle = 0L
        }
    }

    private fun activeHandle(): Long {
        check(handle != 0L) { "Noctium proof session is closed" }
        return handle
    }
}

private val entropySource = SecureRandom()

internal inline fun <T> withEntropy(action: (ByteArray) -> T): T {
    val entropy = ByteArray(32)
    try {
        entropySource.nextBytes(entropy)
        return action(entropy)
    } finally {
        entropy.fill(0)
    }
}
