package org.noctium.sdk.tests

import android.os.Bundle
import java.io.File
import java.security.MessageDigest
import java.util.UUID
import org.json.JSONArray
import org.json.JSONObject
import org.noctium.sdk.DevelopmentLocalnet
import org.noctium.sdk.DevelopmentTransaction
import org.noctium.sdk.DevelopmentTransaction.Command
import org.noctium.sdk.NativeProof
import org.noctium.sdk.startDevelopmentCall
import org.noctium.sdk.startDevelopmentDeployment

class DevelopmentSmoke : WitnessSmoke() {
    private enum class Submit { FORBID, ACKNOWLEDGE, DROP }
    private var dropSubmit = false
    private var callSubmitDispatches = 0
    private var submitReplyDiscarded = false

    // Only the loss instrumentation package includes this JNI hook.
    private external fun submitLoss(arm: Boolean): Boolean

    override fun onCreate(arguments: Bundle?) {
        dropSubmit = arguments?.getString("noctiumLostSubmit") == "1"
        super.onCreate(arguments)
    }

    override fun testProof(directory: File): String {
        val fixture = File(directory, "localnet")
        val descriptor = File(fixture, "client.json").readBytes()
        val settings = JSONObject(File(fixture, "localnet.json").readText())
            .put("journalDirectory", File(fixture, "journal").canonicalPath)
            .put("parameterCache", File(fixture, "params").canonicalPath)
        val attempt = attemptId()
        val namespace = "android-witness-${attempt.take(16)}"
        val seed = ByteArray(32).also { it[31] = 1 }
        val recoveryFile = File(fixture, "recovery")
        val development = try {
            DevelopmentLocalnet(settings.bytes(), seed)
        } finally {
            seed.fill(0)
        }
        val claim = File(directory, "synthetic-claim.json")
        if (claim.isFile) {
            check(!dropSubmit)
            return development.use { testClaim(directory, claim, descriptor, it) }
        }
        val expectedPhase = if (dropSubmit) "Uncertain" else "Submitted"
        val (deploymentReceipt, sealed, transactionId) = development.use { localnet ->
            val ttl = localnet.context().json().getString("blockTime").toLong() + 1800
            val begin = beginEnvelope(attempt, namespace, "r0").bytes()
            prepareProof(directory, begin, attempt, ttl).use { proof ->
                prove(proof)
                val deployment = proof.startDevelopmentDeployment(descriptor, emptySetup("$namespace-deployment"))
                val receipt = deployment.use {
                    val request = it.send(Command.PREPARE)
                    expectStatus(3) { it.close() }
                    drive(it, localnet, request)
                    drive(it, localnet, it.send(Command.SUBMIT), Submit.ACKNOWLEDGE)
                    val finalized = observe(it, localnet)
                    check(finalized.getString("event") == "Deploy")
                    check(drive(it, localnet, it.send(Command.COMMIT)).getString("phase") == "Committed")
                    finalized
                }
                val call = proof.startDevelopmentCall(descriptor)
                expectStatus(3) { proof.startDevelopmentCall(descriptor).close() }
                call.use {
                    val prepared = drive(it, localnet, it.send(Command.PREPARE))
                    check(prepared.get("attemptId") == attempt && prepared.get("phase") == "Prepared")
                    check(prepared.get("event") == "Call" && prepared.get("contractAddress") == receipt.get("contractAddress"))
                    val recovery = it.recoveryContext()
                    try {
                        recoveryFile.outputStream().use { output ->
                            output.write(recovery)
                            output.fd.sync()
                        }
                    } finally {
                        recovery.fill(0)
                    }
                    val transaction = it.sealedTransaction()
                    check(localnet.privateValue(namespace, "cache/last").contentEquals("null".toByteArray()))
                    val mode = if (dropSubmit) Submit.DROP else Submit.ACKNOWLEDGE
                    val submitted = drive(it, localnet, it.send(Command.SUBMIT), mode)
                    check(submitted.get("phase") == expectedPhase && submitted.get("durableAcknowledged") == true)
                    check(submitted.get("attemptId") == attempt && submitted.get("transactionId") == prepared.get("transactionId"))
                    check(localnet.privateValue(namespace, "cache/last").contentEquals("null".toByteArray()))
                    Triple(receipt, transaction, submitted.get("transactionId") as String)
                }
            }
        }

        val trace = checkNotNull(proofCallbackRun)
        check(trace.callbacks == listOf("cache", "cache", "lookup", "cache", "lookup"))
        check(trace.malformedReplyRejected && trace.crossedReplyRejected && trace.staleReplyRejected)
        val report = JSONObject().put("deployment", deploymentReceipt)
            .put("callbacks", JSONArray(trace.callbacks))
            .put("staleReplyRejected", trace.staleReplyRejected)
        for (key in listOf("parameterCache", "parameterSource", "dustSrsSha256")) settings.remove(key)
        val callReceipt = DevelopmentLocalnet(settings.bytes()).use { localnet ->
            val recovery = recoveryFile.readBytes()
            val resumed = try {
                DevelopmentTransaction.recover(descriptor, recovery)
            } finally {
                recovery.fill(0)
            }
            resumed.use {
                val restored = drive(it, localnet, it.advance())
                check(restored.get("phase") == expectedPhase && restored.get("durableAcknowledged") == true)
                check(restored.get("attemptId") == attempt && restored.get("transactionId") == transactionId)
                val sameBytes = it.sealedTransaction().contentEquals(sealed)
                check(sameBytes)
                val receipt = observe(it, localnet)
                check(receipt.getString("event") == "Call")
                check(receipt.get("transactionId") == transactionId)
                check(receipt.getString("contractAddress") == deploymentReceipt.getString("contractAddress"))
                val digest = MessageDigest.getInstance("SHA-256").digest(it.finalizedState())
                    .joinToString("") { byte -> "%02x".format(byte) }
                check(digest == "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600")
                check(receipt.getString("contractStateSha256") == digest)
                check(localnet.privateValue(namespace, "cache/last").contentEquals("null".toByteArray()))
                val committed = drive(it, localnet, it.send(Command.COMMIT))
                check(committed.get("phase") == "Committed" && committed.get("transactionId") == transactionId)
                check(committed.get("durableAcknowledged") == true && committed.get("privateAcknowledged") == true)
                check(committed.get("privateCommitted") == true && committed.get("privateRevision") == "r1")
                val matched = localnet.privateValue(namespace, "cache/last").json().get("value") == trace.result
                check(matched)
                report.put("recoveredTransactionId", restored.get("transactionId"))
                    .put("sameTransactionBytes", sameBytes)
                    .put("privateAcknowledged", committed.get("privateAcknowledged"))
                    .put("sourcePrivateValueMatched", matched)
                receipt
            }
        }
        report.put("call", callReceipt)
        if (dropSubmit) {
            check(submitReplyDiscarded && callSubmitDispatches == 1)
            report.put("submitReplyDiscarded", submitReplyDiscarded)
                .put("callSubmitDispatches", callSubmitDispatches)
            return "Noctium Android lost submit reply recovery passed\n$report\n"
        }
        return "Noctium Android localnet transaction and private recovery passed\n$report\n"
    }

    private fun testClaim(
        directory: File, fixture: File, client: ByteArray, localnet: DevelopmentLocalnet,
    ): String {
        val options = JSONObject(File(directory, "target.json").readText())
        check(options.getInt("k") == 9)
        val ttl = localnet.context().json().getString("blockTime").toLong() + 1800
        val descriptor = options.put("ttl", ttl)
            .put("bundleDirectory", File(directory, "bundle").canonicalPath)
            .put("proofServiceCapability", "host.prover").put("maxResponseBytes", 1_048_576).bytes()
        val srs = File(directory, "srs").readBytes()
        val config = fixture.readBytes()
        val altered = config.json()
        check(altered.getJSONObject("inputs").getString("secret") != "0")
        altered.getJSONObject("inputs").put("secret", "0")
        expectStatus(1) { NativeProof.open(descriptor, altered.bytes(), srs).close() }
        val namespace = "android-claim-${attemptId().take(16)}"
        NativeProof.open(descriptor, config, srs).use { proof ->
            prove(proof)
            val deployment = proof.startDevelopmentDeployment(client, emptySetup("$namespace-deploy")).use {
                finalize(it, localnet).also { receipt -> check(receipt.getString("event") == "Deploy") }
            }
            proof.startDevelopmentCall(client, emptySetup("$namespace-call")).use {
                val call = finalize(it, localnet)
                check(call.getString("event") == "Call")
                check(call.getString("contractAddress") == deployment.getString("contractAddress"))
                val finalized = it.finalizedState()
                val digest = MessageDigest.getInstance("SHA-256").digest(finalized)
                    .joinToString("") { byte -> "%02x".format(byte) }
                check(digest == "d03deaed2a47e077412acd4db0fb3069e47cd41d05472eebb3c8182f0c938dc3")
                check(call.getString("contractStateSha256") == digest)
                val receipts = JSONObject().put("deployment", deployment).put("call", call)
                // Only finalized public ledger state is exported for the host replay check.
                val stateHex = finalized.joinToString("") { byte -> "%02x".format(byte) }
                return "Noctium Android K9 private claim passed\n$receipts\nNOCTIUM_PUBLIC_STATE $stateHex\n"
            }
        }
    }

    private fun finalize(transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet): JSONObject {
        drive(transaction, adapter, transaction.send(Command.PREPARE))
        drive(transaction, adapter, transaction.send(Command.SUBMIT), Submit.ACKNOWLEDGE)
        val receipt = observe(transaction, adapter)
        check(drive(transaction, adapter, transaction.send(Command.COMMIT)).getString("phase") == "Committed")
        return receipt
    }

    private fun drive(transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet, initial: ByteArray,
                      submit: Submit = Submit.FORBID): JSONObject {
        var pending = initial
        var permitted = submit
        repeat(128) {
            val step = pending.json()
            if (step.getString("status") != "need_host") {
                check(step.getString("status") == "step_done" && permitted == Submit.FORBID)
                return step
            }
            val operation = step.getString("operation")
            val sign = operation == "approval.sign.v1"
            if (sign) {
                val crossed = JSONObject(step.toString()).put("requestId", "1")
                expectStatus(4) { transaction.resolve(crossed.bytes(), adapter, approveSigning = true) }
            }
            val drop = operation == "chain.submit.v1" && permitted == Submit.DROP
            if (operation == "chain.submit.v1") {
                check(permitted != Submit.FORBID)
                permitted = Submit.FORBID
            }
            if (drop) {
                check(callSubmitDispatches == 0 && submitLoss(true))
                callSubmitDispatches++
            }
            // resolve compares the pending bytes with advance() before dispatch.
            pending = transaction.resolve(pending, adapter, approveSigning = sign)
            if (drop) {
                submitReplyDiscarded = submitLoss(false)
                check(submitReplyDiscarded)
            }
        }
        error("Development transaction exceeded its host request limit")
    }

    private fun observe(transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet): JSONObject {
        repeat(180) {
            val observed = drive(transaction, adapter, transaction.send(Command.OBSERVE))
            observed.optJSONObject("receipt")?.let { return it }
            Thread.sleep(500)
        }
        error("Development transaction did not finalize")
    }

    private fun emptySetup(namespace: String): ByteArray {
        return JSONObject("""
            {"hostContext":{"protocolVersion":1,"namespace":"$namespace","baseRevision":"r0",
              "attemptId":"${attemptId()}","operations":[],"providers":[],"commitCapability":"store",
              "capabilities":[{"id":"store","namespace":"$namespace","keyPrefix":"fixture/",
                "operations":["private_state.stage.v1","private_state.compare_exchange.v1"]}]},"stages":[]}
        """.trimIndent()).bytes()
    }

    private fun attemptId() = (UUID.randomUUID().toString() + UUID.randomUUID()).replace("-", "")
}
