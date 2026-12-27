// Checks the Kotlin transaction bridge and its JNI layer against a scripted C client. Run check-kotlin.sh.
package org.noctium.sdk

import java.io.File
import org.json.JSONArray
import org.json.JSONObject
import org.noctium.sdk.DevelopmentTransaction.Command
import org.noctium.sdk.DevelopmentTransaction.Refusal

internal object FakeClient {
    init { System.loadLibrary("noctium_jni") }

    external fun reset(refusals: Int)
    external fun limitResume()
    external fun step(json: String)
    external fun calls(): String
    external fun rewriteOnAdvance(target: ByteArray, source: ByteArray)
}

private const val INVALID_ARGUMENT = 1
private const val INVALID_STATE = 3
private const val INVALID_RESPONSE = 4
private const val LIMIT = 5
private const val INVALID_CHAIN_PARAMETERS = 8
private val expectedId = "b".repeat(64)
private val otherId = "d".repeat(64)
private val subject = ApprovalSubject("midnight-ledger-10-zkir-4.0.0-rc.2", "a".repeat(64), "c".repeat(64), "Call",
    "claim", "undeployed", "10000000000000000000000", expectedId)
private val empty = "{}".toByteArray()
private val localnet = DevelopmentLocalnet(empty)

private fun refuses(status: Int, message: String, body: () -> Unit) {
    val failure = runCatching(body).exceptionOrNull()
    check(failure is NoctiumFailure && failure.status == status) { "not refused with status $status: $message ($failure)" }
}

private fun script(vararg steps: JSONObject, refusals: Int = 0) {
    FakeClient.reset(refusals)
    for (step in steps) FakeClient.step(step.toString())
}

private fun calls() = FakeClient.calls().lines().filter { it.isNotEmpty() }

private fun request(operation: String, id: String = "7", changes: Map<String, Any> = emptyMap()): JSONObject {
    val step = JSONObject().put("abiVersion", 1).put("status", "need_host").put("requestId", id)
        .put("operation", operation).put("capability", "dev.host").put("schema", "native.v1")
        .put("profile", subject.profile).put("hasPrivateArguments", true)
    if (operation == "funding.native.v1" || operation == "approval.sign.v1") {
        step.put("attemptId", subject.attemptId).put("contractAddress", subject.contractAddress).put("event", "Call")
            .put("entrypoint", "claim").put("networkId", subject.networkId).put("maxDust", subject.maxDust).put("intentSha256", subject.intentSha256)
    }
    for ((key, value) in changes) step.put(key, value)
    return step
}

private fun done(id: String? = expectedId, status: String = "step_done") = JSONObject().put("status", status)
    .put("phase", "Prepared").put("durableAcknowledged", true).also { if (id != null) it.put("transactionId", id) }

private val refusedChainParameters = listOf("", "other", "c".repeat(1_048_577))

private fun opened(chainParameters: String = "chain", descriptor: String = "descriptor") = NativeProof.open(descriptor.toByteArray(),
    "configuration".toByteArray(), chainParameters.toByteArray(), "srs".toByteArray())

private fun started() = opened().use { it.startDevelopmentDeployment(empty, empty) }

private fun recovered(expected: String = expectedId) =
    DevelopmentTransaction.recover(empty, "context".toByteArray(), expected)

private fun approval(operation: String): ApprovalRequest {
    script(request(operation))
    val transaction = started()
    return checkNotNull(transaction.approvalRequest(transaction.advance(), subject))
}

private fun checkDecisions(rows: JSONArray) {
    check(rows.length() == 24) { "expected every operation and decision" }
    val decisions = mapOf("funding" to approval("funding.native.v1"), "signing" to approval("approval.sign.v1"))
    for (index in 0 until rows.length()) {
        val row = rows.getJSONObject(index)
        val name = "${row.getString("operation")} with ${row.getString("decision")}"
        script(request(row.getString("operation")), done())
        val transaction = started()
        val pending = transaction.advance()
        val resolve = { transaction.resolve(pending, localnet, decisions[row.getString("decision")]) }
        val dispatch = row.optJSONObject("dispatch")
        if (dispatch == null) {
            refuses(INVALID_ARGUMENT, name) { resolve() }
            check(calls() == listOf("start")) { "$name reached the native service" }
        } else {
            resolve()
            check(calls().last() == "resolve approve=${dispatch.getInt("approve")} entropy=${dispatch.getInt("entropyBytes")}") { name }
        }
    }
}

private fun checkRefusals(rows: JSONArray, phases: JSONArray, submitted: JSONArray) {
    fun name(refusal: Refusal?) = when (refusal) {
        null -> null
        Refusal.StaleState -> "stale_state"
        Refusal.OutsideTimeToDismiss -> "outside_time_to_dismiss"
        Refusal.ChainParametersChanged -> "chain_parameters_changed"
        Refusal.NoRecord -> "no_record"
        Refusal.IncludedElsewhere -> "included_elsewhere"
        Refusal.StateSuperseded -> "state_superseded"
        is Refusal.FailedInPart -> "failed_in_part"
        Refusal.ReportedExpired -> "reported_expired"
        Refusal.Rejected -> "rejected"
        Refusal.Conflicted -> "conflicted"
    }
    val expected = setOf("stale_state", "outside_time_to_dismiss", "chain_parameters_changed", "no_record", "included_elsewhere",
        "state_superseded", "failed_in_part", "reported_expired", "rejected", "conflicted")
    val listed = (0 until rows.length()).map { rows.getJSONObject(it) }
    val observed = (0 until phases.length()).map { phases.getJSONObject(it) } +
        (0 until submitted.length()).map { submitted.getJSONObject(it) }
    check((listed + observed).mapNotNull { it.opt("refusal") as? String }.toSet() == expected) { "expected a row for every refusal" }
    check(listed.size == 28 && observed.size == 16) { "expected every step error and phase" }
    for (row in listed) {
        val step = JSONObject().put("status", "step_error").put("error", row.getString("error"))
        if (row.has("guaranteedPartApplied")) step.put("guaranteedPartApplied", row.getBoolean("guaranteedPartApplied"))
        script(request("journal.load.v1"), step)
        val transaction = recovered()
        val pending = transaction.advance()
        check(Refusal.read(pending) == null) { "a request was read as a refusal" }
        val refusal = Refusal.read(transaction.resolve(pending, localnet))
        check(name(refusal) == row.opt("refusal") as? String &&
            (refusal as? Refusal.FailedInPart)?.guaranteedPartApplied == row.opt("guaranteedPartApplied") as? Boolean) {
            row.getString("error")
        }
    }
    refuses(INVALID_RESPONSE, "read a partial failure that does not say what took effect") {
        Refusal.read("""{"status":"step_error","error":"noctium_client_FailedInPart"}""".toByteArray())
    }
    for (row in observed) {
        val step = JSONObject().put("status", "step_done").put("phase", row.getString("phase"))
            .put("durableAcknowledged", row.getBoolean("durableAcknowledged"))
        val refusal = Refusal.read(step.toString().toByteArray())
        check(name(refusal) == row.opt("refusal") as? String &&
            (refusal as? Refusal.FailedInPart)?.guaranteedPartApplied == row.opt("guaranteedPartApplied") as? Boolean) { "$row" }
    }
    val finished = done().put("error", listed[0].getString("error"))
    check(Refusal.read(finished.toString().toByteArray()) == null) { "a finished step was read as a refusal" }
}

private fun checkApprovalIdentity() {
    for (operation in listOf("funding.native.v1", "approval.sign.v1")) {
        val shown = approval(operation)
        check(shown.subject == subject && shown.requestId == "7" && shown.capability == "dev.host" &&
            shown.operation == operation) { "wrong approval contents" }
        for ((digest, status) in listOf(null to 9, otherId to 10, "bad" to 10)) {
            script(request(operation).put("intentSha256", digest), done())
            val transaction = started()
            val pending = transaction.advance()
            refuses(status, "intent mismatch") { transaction.approvalRequest(pending, subject) }
            refuses(status, "reused approval") { transaction.resolve(pending, localnet, shown) }
            check(calls() == listOf("start"))
        }
        for (change in listOf<Map<String, Any>>(mapOf("profile" to "other"), mapOf("attemptId" to otherId),
            mapOf("contractAddress" to otherId), mapOf("entrypoint" to "drain"),
            mapOf("event" to "Deploy", "entrypoint" to JSONObject.NULL), mapOf("networkId" to "preview"),
            mapOf("maxDust" to "1"), mapOf("entrypoint" to JSONObject.NULL), mapOf("event" to "Deploy"),
            mapOf("event" to "Upgrade"), mapOf("maxDust" to 1), mapOf("networkId" to JSONObject.NULL),
            mapOf("contractAddress" to ""))) {
            script(request(operation, changes = change), done())
            val transaction = started()
            val pending = transaction.advance()
            refuses(INVALID_RESPONSE, "showed a crossed request $change") { transaction.approvalRequest(pending, subject) }
            check(runCatching { transaction.resolve(pending, localnet, shown) }.isFailure && calls() == listOf("start")) {
                "approval covered another request $change"
            }
        }
        script(request(operation, id = "8"), done())
        val transaction = started()
        refuses(INVALID_ARGUMENT, "approval was reused for another request") {
            transaction.resolve(transaction.advance(), localnet, shown)
        }
    }
    script(request("journal.load.v1"))
    val transaction = started()
    check(transaction.approvalRequest(transaction.advance(), subject) == null) { "a journal read asked the owner" }
}

private fun checkActionsWithoutEntrypoint() {
    for (event in listOf("Deploy", "Maintain")) {
        val expected = ApprovalSubject(subject.profile, subject.attemptId, subject.contractAddress, event, null,
            subject.networkId, subject.maxDust, subject.intentSha256)
        script(request("approval.sign.v1", changes = mapOf("event" to event, "entrypoint" to JSONObject.NULL)))
        val shown = started().let { it.approvalRequest(it.advance(), expected) }
        check(shown?.subject == expected) { "$event was not shown" }
        val named = request("approval.sign.v1", changes = mapOf("event" to event))
        val absent = JSONObject(named.toString()).apply { remove("entrypoint") }
        for ((step, message) in listOf(named to "names an entrypoint", absent to "omits the entrypoint field")) {
            script(step)
            val transaction = started()
            refuses(INVALID_RESPONSE, "$event $message") { transaction.approvalRequest(transaction.advance(), expected) }
        }
    }
}

/** The caller's array changes between the approval check and the comparison with Rust's request. */
private fun checkChangedArray() {
    for (operation in listOf("funding.native.v1", "approval.sign.v1")) {
        val shown = approval(operation)
        val approved = request(operation).toString().toByteArray()
        val other = request(operation, changes = mapOf("entrypoint" to "drain")).toString().toByteArray()
        check(approved.size == other.size) { "the rewrite needs equal lengths" }

        script(JSONObject(other.toString(Charsets.UTF_8)), done())
        var transaction = started()
        FakeClient.rewriteOnAdvance(approved, transaction.advance())
        refuses(INVALID_RESPONSE, "$operation approved a request that changed") { transaction.resolve(approved, localnet, shown) }
        check(approved.contentEquals(other) && calls() == listOf("start")) { "$operation signed a changed request" }

        script(request(operation))
        transaction = started()
        val pending = transaction.advance()
        FakeClient.rewriteOnAdvance(pending, other)
        check(transaction.approvalRequest(pending, subject)?.subject == subject) { "$operation showed a changed request" }
        check(pending.contentEquals(other)) { "the array did not change" }

        script(request(operation), JSONObject().put("status", "step_error"))
        transaction = started()
        val failed = transaction.advance()
        FakeClient.rewriteOnAdvance(failed, other)
        transaction.reportServiceFailure(failed)
        check(calls() == listOf("start", "failure")) { "$operation failed a changed request" }
    }
}

/** Rust compares the record with this ID. The bridge has to pass it on unchanged. */
private fun checkRecoveredTransaction() {
    script(request("journal.load.v1"), done(), done())
    refuses(INVALID_ARGUMENT, "no transaction ID") { recovered("") }
    refuses(LIMIT, "a long transaction ID") { recovered(expectedId + "b") }
    check(calls().isEmpty()) { "a refused transaction ID opened a client" }
    recovered().use {
        check(calls() == listOf("recover {} context $expectedId")) { "recovery lost an argument" }
        it.resolve(it.advance(), localnet)
        it.send(Command.OBSERVE)
        it.finalizedState()
        check(calls().takeLast(2) == listOf("command observe", "read state")) { "a recovered client was not driven" }
    }
}

private fun checkClose() {
    val reload = listOf("command reload", "resolve approve=0 entropy=0", "detach")
    script(done(), request("journal.load.v1"), done(), refusals = 1)
    started().close(localnet)
    check(calls() == listOf("start", "detach refused") + reload) { "close did not reload" }

    val missing = JSONObject().put("status", "step_error").put("error", "noctium_client_NoRecord")
    script(done(), request("journal.load.v1"), missing, done(), refusals = 1)
    started().close(localnet)
    check(calls() == listOf("start", "detach refused") + reload.dropLast(1) + listOf("command discard", "detach"))

    for (operation in listOf("chain.submit.v1", "approval.sign.v1", "funding.native.v1", "journal.persist.v1")) {
        script(request(operation), JSONObject().put("status", "step_error"), request("journal.load.v1"), done(), refusals = 1)
        started().close(localnet)
        check(calls() == listOf("start", "detach refused", "failure") + reload) { "close performed $operation" }
    }

    script(done(), request("chain.submit.v1"), JSONObject().put("status", "step_error"), refusals = 2)
    val transaction = started()
    refuses(INVALID_STATE, "lost a refused handle") { transaction.close(localnet) }
    check(calls().none { it.startsWith("resolve") }) { "close dispatched another request" }
    transaction.close()
    check(calls().last() == "detach") { "the refused handle was not retained" }
}

private fun checkProofInputs() {
    script()
    opened().close()
    val old = runCatching { opened(descriptor = "old").close() }.exceptionOrNull()
    check(old is NoctiumFailure && old.status == INVALID_ARGUMENT && old.bundleReason == "invalid_abi")
    val bad = runCatching { opened(descriptor = "bad").close() }.exceptionOrNull()
    check(bad is NoctiumFailure && bad.bundleReason == null)
    println("Kotlin bundle refusal invalid_abi")
    for (refused in refusedChainParameters) {
        refuses(INVALID_CHAIN_PARAMETERS, "chain parameters of a proof") { opened(refused).close() }
    }
}

private fun checkWitnessInputs() {
    fun witness(chainParameters: ByteArray, descriptor: String = "target") = NativeWitness.open(descriptor.toByteArray(), "state".toByteArray(),
        chainParameters, "srs".toByteArray(), "plan".toByteArray(), "begin".toByteArray())
    for (refused in refusedChainParameters) {
        script(done())
        refuses(INVALID_CHAIN_PARAMETERS, "chain parameters of a witness") { witness(refused.toByteArray()).close() }
        check("open target" !in calls()) { "a witness opened before its chain parameters were accepted" }
    }
    script(done())
    val chain = "chain".toByteArray()
    witness(chain).use { accepted ->
        val opening = listOf("check chain parameters", "open target", "open witness")
        check(calls() == opening) { "a witness was not opened in order" }
        chain.fill(0)
        accepted.prepareProof("descriptor".toByteArray()).close()
        check(calls() == opening + "prepare proof") { "the proof was not prepared from the witness" }
    }
    val old = runCatching { witness("chain".toByteArray(), "old").close() }.exceptionOrNull()
    check(old is NoctiumFailure && old.status == INVALID_ARGUMENT && old.bundleReason == "invalid_abi")
}

/**
 * The scripted client only records the call. What a cancel does to a proof is not shown here. That
 * needs a run on a device with a key.
 */
private fun checkProofCancel() {
    script(refusals = 1)
    val proof = opened()
    refuses(INVALID_STATE, "lost a refused cancel") { proof.cancel() }
    check(calls() == listOf("cancel refused")) { "a refused cancel was not one native call" }
    proof.cancel()
    check(calls() == listOf("cancel refused", "cancel")) { "a refusal closed the proof" }
    proof.cancel()
    val sent = listOf("cancel refused", "cancel", "cancel")
    check(calls() == sent) { "a cancel closed the proof" }
    proof.close()
    val closed = runCatching { proof.cancel() }.exceptionOrNull()
    check(closed is IllegalStateException && closed !is NoctiumFailure) { "cancelled a closed proof ($closed)" }
    check(calls() == sent) { "a closed proof reached the native service" }
}

fun main(arguments: Array<String>) {
    val table = JSONObject(File(arguments.single()).readText())
    for (operation in listOf("chain.submit.v1", "journal.persist.v1", "private_state.compare_exchange.v1")) {
        script(request(operation), done())
        val transaction = started()
        val pending = transaction.advance()
        FakeClient.limitResume()
        refuses(LIMIT, operation) { transaction.resolve(pending, localnet) }
        val resumed = transaction.resolve(pending, localnet)
        check(!resumed.contentEquals(pending) && calls().count { it.startsWith("resolve") } == 1) { operation }
        println("Kotlin resumed $operation after LIMIT with one dispatch")
    }
    checkDecisions(table.getJSONArray("decisions"))
    checkRefusals(table.getJSONArray("stepErrors"), table.getJSONArray("observedPhases"), table.getJSONArray("submittedPhases"))
    checkApprovalIdentity()
    checkActionsWithoutEntrypoint()
    checkChangedArray()
    checkRecoveredTransaction()
    checkProofInputs()
    checkWitnessInputs()
    checkClose()
    checkProofCancel()
    println("Kotlin transaction bridge checks passed")
}
