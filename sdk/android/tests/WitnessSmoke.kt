package org.noctium.sdk.tests

import android.app.Activity
import android.app.Instrumentation
import android.os.Bundle
import java.io.File
import java.security.MessageDigest
import java.util.UUID
import org.json.JSONArray
import org.json.JSONObject
import org.noctium.sdk.NoctiumFailure
import org.noctium.sdk.NativeProof
import org.noctium.sdk.NativeWitness
import org.noctium.sdk.WitnessSession

open class WitnessSmoke : Instrumentation() {
    protected data class CallbackRun(
        val result: String,
        val callbacks: List<String>,
        val replyBytesHex: List<String>,
        val valueBytesHex: List<String>,
        val malformedReplyRejected: Boolean,
        val crossedReplyRejected: Boolean,
        val staleReplyRejected: Boolean,
    )

    private var selectedBegin: ByteArray? = null
    private var selectedAttempt = "d".repeat(64)
    protected var proofCallbackRun: CallbackRun? = null
        private set
    private var wrongTargetRejected = false
    private var wrongArtifactRejected = false
    private var cancelledRequestRejected = false
    private var proveLocallySeconds = 0.0

    override fun onCreate(arguments: Bundle?) {
        super.onCreate(arguments)
        start()
    }

    override fun onStart() {
        val result = Bundle()
        try {
            val proofResult = runWitness()
            result.putString("stream", "Noctium Android witness passed\n$proofResult")
            finish(Activity.RESULT_OK, result)
        } catch (error: Exception) {
            val status = (error as? NoctiumFailure)?.let { " status ${it.status}" }.orEmpty()
            result.putString("stream", "Noctium Android witness failed: ${error.javaClass.simpleName} " +
                "${error.message} ${error.stackTrace.firstOrNull()}$status\n")
            finish(Activity.RESULT_CANCELED, result)
        }
    }

    private fun runWitness(): String {
        val plan = targetContext.assets.open("plan.json").bufferedReader().use { JSONObject(it.readText()) }
        val corpus = if (targetContext.assets.list("")?.contains("replay-corpus.json") == true) {
            targetContext.assets.open("replay-corpus.json").bufferedReader().use { JSONObject(it.readText()) }
        } else null
        selectedAttempt = corpus?.getJSONObject("hostContext")?.getString("attemptId") ?: selectedAttempt
        val begin = if (corpus != null) {
            JSONObject().put("abiVersion", 1)
                .put("inputs", corpus.getJSONObject("inputs"))
                .put("hostContext", corpus.getJSONObject("hostContext"))
        } else beginEnvelope(selectedAttempt)
        selectedBegin = begin.bytes()
        val sourceBegin = JSONObject(begin.toString()).put("plan", plan).bytes()

        WitnessSession.open(sourceBegin).use { completeWitness(it, selectedAttempt) }
        WitnessSession.open(sourceBegin).use { session ->
            val step = session.advance().json()
            check(step.getString("status") == "need_host")
            val request = step.getJSONObject("request")
            val late = JSONObject().put("protocolVersion", 2).put("attemptId", selectedAttempt)
                .put("outcome", "value").put("value", "1")
            for (key in listOf("requestId", "operation", "capability", "schema")) {
                late.put(key, request.getString(key))
            }
            check(session.cancel().json().getString("status") == "cancelled")
            expectStatus(3, "private request after cancellation") { session.privateRequest() }
            expectStatus(4, "late reply after cancellation") { session.resume(late.bytes()) }
            cancelledRequestRejected = true
        }
        val long = ByteArray(8 * 1024 * 1024 + 1) { 32 }
        sourceBegin.copyInto(long)
        WitnessSession.open(long.copyOf(8 * 1024 * 1024)).close()
        expectStatus(5) { WitnessSession.open(long).close() }

        if (targetContext.assets.list("")?.contains("proof") != true) return ""
        val directory = File(targetContext.cacheDir, "proof-${UUID.randomUUID()}")
        try {
            copyAsset("proof", directory)
            return testProof(directory)
        } finally {
            directory.deleteRecursively()
        }
    }

    protected fun beginEnvelope(attempt: String, namespace: String = "noctium", revision: String = "fixture-r0"): JSONObject {
        val context = JSONObject("""
            {
              "protocolVersion":1,"namespace":"$namespace","baseRevision":"$revision",
              "attemptId":"$attempt",
              "capabilities":[
                {"id":"private","namespace":"$namespace","keyPrefix":"cache/",
                 "operations":["private_state.read.v1","private_state.stage.v1","private_state.compare_exchange.v1"]},
                {"id":"lookup","namespace":"$namespace","keyPrefix":"lookup/","operations":["noctium.lookup.v1"]}
              ],
              "operations":[
                {"operation":"private_state.read.v1","argumentSchema":{"key":"Key"},"resultSchema":"UIntRange<256>"},
                {"operation":"noctium.lookup.v1","argumentSchema":{"seed":"UIntRange<256>"},"resultSchema":"UIntRange<256>"}
              ],
              "providers":[
                {"input":"cache","operation":"private_state.read.v1","capability":"private","arguments":{"key":"cache/last"}},
                {"input":"lookup","operation":"noctium.lookup.v1","capability":"lookup","arguments":{}}
              ],
              "commitCapability":"private","limits":{"requests":64,"writes":64,"privateBytes":65536}
            }
        """.trimIndent())
        return JSONObject().put("abiVersion", 1)
            .put("inputs", JSONObject().put("expected", "14").put("seed", "7"))
            .put("hostContext", context)
    }

    protected fun completeWitness(session: WitnessSession, attempt: String): CallbackRun {
        val callbacks = mutableListOf<String>()
        val replyBytesHex = mutableListOf<String>()
        val valueBytesHex = mutableListOf<String>()
        var malformedReplyRejected = false
        var crossedReplyRejected = false
        var staleReplyRejected = false
        for ((index, name) in listOf("cache", "cache", "lookup", "cache", "lookup").withIndex()) {
            val pending = session.advance()
            val step = pending.json()
            check(step.getString("status") == "need_host")
            val request = step.getJSONObject("request")
            check(request.getString("name") == name && !request.has("invocationWrites"))
            val privatePending = session.privateRequest()
            val overlay = privatePending.json().getJSONObject("invocationWrites")
            check(overlay.getJSONObject("cache/last").getString("value") == "1")
            val reply = JSONObject().put("protocolVersion", 2).put("attemptId", attempt)
                .put("outcome", "value").put("value", if (name == "cache") "1" else "14")
            for (key in listOf("requestId", "operation", "capability", "schema")) {
                reply.put(key, request.getString(key))
            }
            callbacks += name
            if (index == 0) {
                val malformed = JSONObject().put("protocolVersion", 2).put("attemptId", attempt)
                    .put("outcome", "value").put("value", "1").bytes()
                expectStatus(4, "malformed callback reply") { session.resume(malformed) }
                malformedReplyRejected = true
                check(session.advance().contentEquals(pending))
                check(session.privateRequest().contentEquals(privatePending))
                reply.put("attemptId", "c".repeat(64))
                expectStatus(4, "crossed callback attempt") { session.resume(reply.bytes()) }
                crossedReplyRejected = true
                check(session.advance().contentEquals(pending))
                check(session.privateRequest().contentEquals(privatePending))
                reply.put("attemptId", attempt)
            } else if (index == 1) {
                // Both cache reads have the same route and value. Only the request ID changes.
                val stale = replyBytesHex.single().hexBytes()
                val first = stale.json()
                check(first.getString("requestId") != request.getString("requestId"))
                check(first.put("requestId", request.getString("requestId")).bytes().contentEquals(reply.bytes()))
                expectStatus(4, "stale cache reply") { session.resume(stale) }
                check(session.advance().contentEquals(pending))
                check(session.privateRequest().contentEquals(privatePending))
                staleReplyRejected = true
            }
            val responseBytes = reply.bytes()
            replyBytesHex += responseBytes.hex()
            valueBytesHex += (if (name == "cache") "1" else "14").toByteArray(Charsets.UTF_8).hex()
            check(session.resume(responseBytes).json().getString("status") == "ready")
        }
        val finished = session.advance().json()
        check(finished.getString("status") == "completed" && finished.getString("result") == "14")
        return CallbackRun(finished.getString("result"), callbacks, replyBytesHex, valueBytesHex,
            malformedReplyRejected, crossedReplyRejected, staleReplyRejected)
    }

    protected open fun testProof(directory: File): String {
        val attempt = selectedAttempt
        val native = prepareProof(directory, selectedBegin ?: beginEnvelope(attempt).bytes(), attempt,
            File(directory, "chain.params").readBytes())
        val intent = native.use(::prove)
        val callbacks = checkNotNull(proofCallbackRun)
        val target = JSONObject(File(directory, "target.json").readText())
        val schema = JSONObject(File(directory, "bundle/schema/noctium.json").readText())
        val selected = schema.getJSONArray("hostWitnessPlans").let { plans ->
            (0 until plans.length()).map { plans.getJSONObject(it) }.single {
                it.optString("contract") == "TypedWitness.ScalarWitness" && it.optString("entrypoint") == "claim"
            }
        }
        return JSONObject()
            .put("message", "Noctium Android authenticated witness proof passed")
            .put("operation", "${selected.getString("contract")}.${selected.getString("entrypoint")}")
            .put("profile", target.getString("profile"))
            .put("k", target.getInt("k"))
            .put("attemptId", attempt)
            .put("result", callbacks.result)
            .put("resultUtf8Hex", callbacks.result.toByteArray(Charsets.UTF_8).hex())
            .put("callbacks", JSONArray(callbacks.callbacks))
            .put("callbackReplyBytesHex", JSONArray(callbacks.replyBytesHex))
            .put("callbackValueBytesHex", JSONArray(callbacks.valueBytesHex))
            .put("malformedReplyRejected", callbacks.malformedReplyRejected)
            .put("crossedReplyRejected", callbacks.crossedReplyRejected)
            .put("staleReplyRejected", callbacks.staleReplyRejected)
            .put("wrongTargetRejected", wrongTargetRejected)
            .put("wrongArtifactRejected", wrongArtifactRejected)
            .put("cancelledRequestRejected", cancelledRequestRejected)
            .put("proveLocallySeconds", proveLocallySeconds)
            .put("intent", intent)
            .toString()
    }

    protected fun prepareProof(directory: File, begin: ByteArray, attempt: String, chainParameters: ByteArray,
                               ttl: Long? = null): NativeProof {
        val bundle = File(directory, "bundle")
        val srs = File(directory, "srs").readBytes()
        val options = JSONObject(File(directory, "target.json").readText())
        check(options.getInt("k") == 9)
        if (ttl != null) options.put("ttl", ttl)
        val state = """{"state":{}}""".toByteArray(Charsets.UTF_8)
        val targetDescriptor = JSONObject(options.toString()).put("bundleDirectory", bundle.canonicalPath)
        val wrongTarget = JSONObject(targetDescriptor.toString())
            .put("profile", "midnight-ledger-10").bytes()
        expectStatus(1, "wrong proof profile") { NativeWitness.open(wrongTarget, state, chainParameters, srs,
            File(bundle, "witness/entrypoint.control.json").readBytes(), begin).close() }
        wrongTargetRejected = true
        val descriptor = targetDescriptor.bytes()
        val plan = File(bundle, "witness/entrypoint.control.json").readBytes()
        val proofDescriptor = options.put("proofServiceCapability", "host.prover")
            .put("maxResponseBytes", 1_048_576).bytes()
        expectStatus(1, "malformed witness control") {
            NativeWitness.open(descriptor, state, chainParameters, srs, plan + byteArrayOf(10), begin).close()
        }
        val untrusted = JSONObject(targetDescriptor.toString())
            .put("trustedManifestSha256", "0".repeat(64)).bytes()
        expectStatus(1, "untrusted bundle manifest") {
            NativeWitness.open(untrusted, state, chainParameters, srs, plan, begin).close()
        }
        wrongArtifactRejected = true
        for (malformed in malformedParameters(chainParameters)) {
            expectStatus(8, "malformed chain parameters") {
                NativeWitness.open(descriptor, state, malformed, srs, plan, begin).close()
            }
        }
        NativeWitness.open(descriptor, state, chainParameters, srs, plan, begin).use { invocation ->
            expectStatus(3) { invocation.prepareProof(proofDescriptor).close() }
            proofCallbackRun = completeWitness(invocation.session, attempt)
            val proof = invocation.prepareProof(proofDescriptor)
            check(runCatching { invocation.session.advance() }.exceptionOrNull() is IllegalStateException)
            check(runCatching { invocation.prepareProof(proofDescriptor) }.exceptionOrNull() is IllegalStateException)
            return proof
        }
    }

    protected fun malformedParameters(valid: ByteArray) =
        listOf(ByteArray(0), "{}".toByteArray(), valid.copyOf(valid.size - 1), valid + 0, ByteArray(1_048_577))

    protected fun prove(native: NativeProof): JSONObject {
        val started = System.nanoTime()
        val reply = native.proveLocally()
        proveLocallySeconds = (System.nanoTime() - started) / 1e9
        val proved = reply.json()
        check(proved.getString("status") == "proved")
        check(!proved.getBoolean("funded") && !proved.getBoolean("submitted"))
        val publicHex = proved.getString("publicIntentHex")
        check(publicHex.isNotEmpty())
        check(proved.getString("publicIntentSha256") == sha256(publicHex.hexBytes()))
        return proved
    }

    private fun copyAsset(path: String, destination: File) {
        val assets = targetContext.assets
        val entries = assets.list(path).orEmpty()
        if (entries.isEmpty()) {
            assets.open(path).use { input -> destination.outputStream().use { input.copyTo(it) } }
        } else {
            check(destination.mkdir())
            for (entry in entries) copyAsset("$path/$entry", File(destination, entry))
        }
    }

    protected fun expectStatus(status: Int, context: String = "native operation", action: () -> Unit) {
        try {
            action()
        } catch (error: NoctiumFailure) {
            check(error.status == status) { "Expected native status $status for $context, got ${error.status}" }
            return
        }
        error("Expected native status $status for $context, received success")
    }

    protected fun ByteArray.json() = JSONObject(toString(Charsets.UTF_8))
    protected fun JSONObject.bytes() = toString().toByteArray(Charsets.UTF_8)

    private fun ByteArray.hex(): String = joinToString("") { "%02x".format(it) }

    protected fun String.hexBytes(): ByteArray {
        check(length % 2 == 0)
        return chunked(2).map { it.toInt(16).toByte() }.toByteArray()
    }

    private fun sha256(bytes: ByteArray): String = MessageDigest.getInstance("SHA-256").digest(bytes).hex()
}
