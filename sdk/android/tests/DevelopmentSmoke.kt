package org.noctium.sdk.tests

import android.os.Bundle
import java.io.File
import java.security.MessageDigest
import java.util.UUID
import org.json.JSONArray
import org.json.JSONObject
import org.noctium.sdk.ApprovalRequest
import org.noctium.sdk.ApprovalSubject
import org.noctium.sdk.DevelopmentLocalnet
import org.noctium.sdk.DevelopmentTransaction
import org.noctium.sdk.DevelopmentTransaction.Command
import org.noctium.sdk.DevelopmentTransaction.Refusal
import org.noctium.sdk.NativeProof
import org.noctium.sdk.startDevelopmentCall
import org.noctium.sdk.startDevelopmentDeployment

private const val FEE_PRICE = 651
private const val BRIDGE_MINIMUM = 774

class DevelopmentSmoke : WitnessSmoke() {
    private enum class Submit { FORBID, ACKNOWLEDGE, DROP }
    private var dropSubmit = false
    private lateinit var provedIntents: JSONObject
    private lateinit var policy: JSONObject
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
        policy = descriptor.json().getJSONObject("policy")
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
            return testClaim(directory, claim, descriptor, development, settings, recoveryFile)
        }
        val expectedPhase = if (dropSubmit) "Uncertain" else "Submitted"
        val (deploymentReceipt, sealed, transactionId) = development.use { localnet ->
            val ttl = localnet.context().json().getString("blockTime").toLong() + 1800
            val current = currentChainParameters(localnet)
            for ((field, expected) in listOf(BRIDGE_MINIMUM to Refusal.ChainParametersChanged,
                FEE_PRICE to Refusal.StaleState)) {
                check(refusalOfUndeployedCall(directory, descriptor, localnet, changed(current, field), ttl) == expected)
            }
            val begin = beginEnvelope(attempt, namespace, "r0").bytes()
            prepareProof(directory, begin, attempt, current, ttl).use { proof ->
                provedIntents = prove(proof)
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
                DevelopmentTransaction.recover(descriptor, recovery, transactionId)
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
                check(digest == "30b870e204dfb45f07d75d9d95f61944ee7339ccbbbeacc44224f905c8dd89ac")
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

    private fun currentChainParameters(localnet: DevelopmentLocalnet) =
        localnet.context().json().getString("chainParameters").hexBytes()

    private fun changed(parameters: ByteArray, field: Int): ByteArray {
        check(parameters.size == 791)
        return parameters.copyOf().apply { this[field]++ }
    }

    private fun refusalOfUndeployedCall(
        directory: File, client: ByteArray, localnet: DevelopmentLocalnet, chainParameters: ByteArray, ttl: Long,
    ): Refusal? {
        val attempt = attemptId()
        val begin = beginEnvelope(attempt, "android-refused-${attempt.take(16)}", "r0").bytes()
        return prepareProof(directory, begin, attempt, chainParameters, ttl).use { proof ->
            provedIntents = prove(proof)
            proof.startDevelopmentCall(client).use { call ->
                val snapshot = call.send(Command.PREPARE)
                check(snapshot.json().getString("operation") == "chain.snapshot.v1")
                Refusal.read(call.resolve(snapshot, localnet))
            }
        }
    }

    private data class LostClaim(val attempt: String, val transactionId: String, val sealed: ByteArray)

    private fun testClaim(
        directory: File, fixture: File, client: ByteArray, development: DevelopmentLocalnet,
        settings: JSONObject, recoveryFile: File,
    ): String {
        val (deployment, lost) = development.use { localnet ->
            val options = JSONObject(File(directory, "target.json").readText())
            check(options.getInt("k") == 9)
            val ttl = localnet.context().json().getString("blockTime").toLong() + 1800
            val descriptor = options.put("ttl", ttl)
                .put("bundleDirectory", File(directory, "bundle").canonicalPath)
                .put("proofServiceCapability", "host.prover").put("maxResponseBytes", 1_048_576).bytes()
            val srs = File(directory, "srs").readBytes()
            val chain = currentChainParameters(localnet)
            val config = fixture.readBytes()
            val altered = config.json()
            check(altered.getJSONObject("inputs").getString("secret") != "0")
            altered.getJSONObject("inputs").put("secret", "0")
            expectStatus(1) { NativeProof.open(descriptor, altered.bytes(), chain, srs).close() }
            val namespace = "android-claim-${attemptId().take(16)}"
            NativeProof.open(descriptor, config, chain, srs).use { proof ->
                provedIntents = prove(proof)
                val deployed = proof.startDevelopmentDeployment(client, emptySetup("$namespace-deploy")).use {
                    finalize(it, localnet).also { receipt -> check(receipt.getString("event") == "Deploy") }
                }
                proof.startDevelopmentCall(client, emptySetup("$namespace-call")).use { call ->
                    if (!dropSubmit) return claimReport(deployed, finalize(call, localnet), call.finalizedState())
                    deployed to submitLostClaim(call, localnet, deployed.getString("contractAddress"), recoveryFile)
                }
            }
        }

        try {
            for (key in listOf("parameterCache", "parameterSource", "dustSrsSha256")) settings.remove(key)
            return DevelopmentLocalnet(settings.bytes()).use { localnet ->
                val context = recoveryFile.readBytes()
                val resumed = try {
                    DevelopmentTransaction.recover(client, context, lost.transactionId)
                } finally {
                    context.fill(0)
                }
                resumed.use { call ->
                    val pending = call.advance()
                    check(pending.json().getString("operation") == "journal.load.v1")
                    val restored = drive(call, localnet, pending, seedless = true)
                    checkUncertainClaim(restored, lost.attempt, lost.transactionId,
                        deployment.getString("contractAddress"))
                    val bytes = call.sealedTransaction()
                    try {
                        check(bytes.contentEquals(lost.sealed))
                    } finally {
                        bytes.fill(0)
                    }
                    val receipt = observe(call, localnet, seedless = true)
                    check(receipt.getString("transactionId") == lost.transactionId)
                    check(submitReplyDiscarded && callSubmitDispatches == 1)
                    val recovery = JSONObject().put("boundary", "lostSubmitAcknowledgement")
                        .put("callSubmitDispatches", callSubmitDispatches)
                        .put("recoveredSameTransaction", true).put("seedless", true)
                    val report = claimReport(deployment, receipt, call.finalizedState(), recovery)
                    val committed = drive(call, localnet, call.send(Command.COMMIT), seedless = true)
                    check(committed.get("phase") == "Committed" && committed.get("durableAcknowledged") == true
                            && committed.get("transactionId") == lost.transactionId)
                    report
                }
            }
        } finally {
            lost.sealed.fill(0)
        }
    }

    private fun submitLostClaim(
        call: DevelopmentTransaction, localnet: DevelopmentLocalnet, address: String, recoveryFile: File,
    ): LostClaim {
        val ready = call.advance().json()
        check(ready.get("status") == "ready" && ready.get("entrypoint") == "claim"
                && ready.get("contractAddress") == address)
        val prepared = drive(call, localnet, call.send(Command.PREPARE))
        check(prepared.get("phase") == "Prepared" && prepared.get("event") == "Call"
                && prepared.get("contractAddress") == address)
        val attempt = prepared.getString("attemptId")
        val id = prepared.getString("transactionId")
        val context = call.recoveryContext()
        try {
            check(recoveryFile.createNewFile())
            recoveryFile.outputStream().use { output ->
                output.write(context)
                output.fd.sync()
            }
        } finally {
            context.fill(0)
        }
        val sealed = call.sealedTransaction()
        try {
            val status = drive(call, localnet, call.send(Command.SUBMIT), Submit.DROP)
            checkUncertainClaim(status, attempt, id, address)
            return LostClaim(attempt, id, sealed)
        } catch (failure: Throwable) {
            sealed.fill(0)
            throw failure
        }
    }

    private fun checkUncertainClaim(status: JSONObject, attempt: String, id: String, address: String) {
        check(status.get("phase") == "Uncertain" && status.get("durableAcknowledged") == true
                && status.get("attemptId") == attempt && status.get("transactionId") == id
                && status.get("event") == "Call" && status.get("contractAddress") == address
                && !status.has("receipt"))
    }

    private fun claimReport(
        deployment: JSONObject, call: JSONObject, finalized: ByteArray, recovery: JSONObject? = null,
    ): String {
        check(call.getString("event") == "Call")
        check(call.getString("contractAddress") == deployment.getString("contractAddress"))
        val digest = MessageDigest.getInstance("SHA-256").digest(finalized)
            .joinToString("") { byte -> "%02x".format(byte) }
        check(digest == "843a8cbaa90dfd3a5846586091e068e8b2c293622b6eb693a360c9691a2950a3")
        check(call.getString("contractStateSha256") == digest)
        val receipts = JSONObject().put("deployment", deployment).put("call", call)
        val marker = if (recovery == null) {
            "Noctium Android K9 private claim passed"
        } else {
            receipts.put("recovery", recovery)
            "Noctium Android K9 private claim recovery passed"
        }
        // Only finalized public ledger state is exported for the host replay check.
        val stateHex = finalized.joinToString("") { byte -> "%02x".format(byte) }
        return "$marker\n$receipts\nNOCTIUM_PUBLIC_STATE $stateHex\n"
    }

    private fun finalize(transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet): JSONObject {
        drive(transaction, adapter, transaction.send(Command.PREPARE))
        drive(transaction, adapter, transaction.send(Command.SUBMIT), Submit.ACKNOWLEDGE)
        val receipt = observe(transaction, adapter)
        check(drive(transaction, adapter, transaction.send(Command.COMMIT)).getString("phase") == "Committed")
        return receipt
    }

    private fun drive(transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet, initial: ByteArray,
                      submit: Submit = Submit.FORBID, seedless: Boolean = false): JSONObject {
        var pending = initial
        var permitted = submit
        repeat(128) {
            val step = pending.json()
            if (step.getString("status") != "need_host") {
                check(step.getString("status") == "step_done" && permitted == Submit.FORBID)
                return step
            }
            val operation = step.getString("operation")
            val approval = approve(transaction, pending, step)
            if (approval != null) {
                check(!seedless)
                val crossed = JSONObject(step.toString()).put("requestId", approval.requestId + "0")
                expectStatus(1) { transaction.resolve(crossed.bytes(), adapter, approval) }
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
            pending = transaction.resolve(pending, adapter, approval)
            if (drop) {
                submitReplyDiscarded = submitLoss(false)
                check(submitReplyDiscarded)
            }
        }
        error("Development transaction exceeded its host request limit")
    }

    /** Approves the action this test started, within the policy of its client descriptor. */
    private fun approve(transaction: DevelopmentTransaction, pending: ByteArray, step: JSONObject): ApprovalRequest? {
        if (step.getString("operation") !in listOf("funding.native.v1", "approval.sign.v1")) return null
        val event = step.getString("event")
        val subject = ApprovalSubject(policy.getString("profile"), step.getString("attemptId"),
            step.getString("contractAddress"), event, if (event == "Call") "claim" else null,
            policy.getString("networkId"), policy.getString("maxDust"),
            provedIntents.getString(if (event == "Call") "intentSha256" else "deploymentIntentSha256"))
        return checkNotNull(transaction.approvalRequest(pending, subject))
    }

    private fun observe(
        transaction: DevelopmentTransaction, adapter: DevelopmentLocalnet, seedless: Boolean = false,
    ): JSONObject {
        repeat(180) {
            val observed = drive(transaction, adapter, transaction.send(Command.OBSERVE), seedless = seedless)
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
