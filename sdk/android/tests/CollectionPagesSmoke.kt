package org.noctium.sdk.tests

import android.app.Activity
import android.app.Instrumentation
import android.os.Bundle
import java.security.MessageDigest
import org.json.JSONArray
import org.json.JSONObject
import org.noctium.sdk.LedgerSnapshot
import org.noctium.sdk.NoctiumFailure

class CollectionPagesSmoke : Instrumentation() {
    override fun onCreate(arguments: Bundle?) {
        super.onCreate(arguments)
        start()
    }

    override fun onStart() {
        try {
            runCollectionPages()
            finish(Activity.RESULT_OK, Bundle().apply {
                putString("stream", "$PASS_MARKER\n")
            })
        } catch (error: Throwable) {
            val status = (error as? NoctiumFailure)?.let { " status ${it.status}" }.orEmpty()
            finish(Activity.RESULT_CANCELED, Bundle().apply {
                putString(
                    "stream",
                    "$FAIL_MARKER: ${error.javaClass.simpleName} ${error.message.orEmpty()}" +
                        "$status ${error.stackTrace.firstOrNull()}\n",
                )
            })
        }
    }

    private fun runCollectionPages() {
        val fixture = JSONObject(readAsset("manifest.json").toString(Charsets.UTF_8))
        check(fixture.getInt("schemaVersion") == 1)
        val planMetadata = fixture.getJSONObject("plan")
        check(planMetadata.getString("file") == PLAN_FILE)
        val plan = readAsset(PLAN_FILE)
        val planDigest = planMetadata.getString("sha256")
        check(sha256(plan) == planDigest) { "source-generated plan digest mismatch" }

        val snapshots = fixture.getJSONObject("snapshots")
        val emptyMetadata = snapshots.getJSONObject("empty")
        val populatedMetadata = snapshots.getJSONObject("populated")
        val empty = readSnapshot(emptyMetadata)
        val populated = readSnapshot(populatedMetadata)

        val emptyPage = LedgerSnapshot.listPage(
            request(planDigest, emptyMetadata.getString("sha256"), 0), plan, empty,
        )
        assertPage(emptyPage, emptyList(), null)

        val firstPage = LedgerSnapshot.listPage(
            request(planDigest, populatedMetadata.getString("sha256"), 0), plan, populated,
        )
        assertPage(firstPage, listOf("11", "22"), 2)
        val continuationOffset = checkNotNull(firstPage.nextOffset)
        val lastPage = LedgerSnapshot.listPage(
            request(planDigest, populatedMetadata.getString("sha256"), continuationOffset),
            plan,
            populated,
        )
        assertPage(lastPage, listOf("33"), null)

        val tamperedStateDigest = tamper(populatedMetadata.getString("sha256"))
        expectInvalidArgument("tampered snapshot digest") {
            LedgerSnapshot.collectionPage(request(planDigest, tamperedStateDigest, 0), plan, populated)
        }

        expectInvalidArgument("wrong plan artifact") {
            LedgerSnapshot.collectionPage(
                request(planDigest, populatedMetadata.getString("sha256"), 0),
                plan + byteArrayOf('\n'.code.toByte()),
                populated,
            )
        }

        val wrongProfilePlan = JSONObject(plan.toString(Charsets.UTF_8)).apply {
            put("target", WRONG_PROFILE)
            getJSONObject("targetProfile").put("name", WRONG_PROFILE)
        }.toString().toByteArray(Charsets.UTF_8)
        expectInvalidArgument("wrong target profile") {
            LedgerSnapshot.collectionPage(
                request(
                    sha256(wrongProfilePlan),
                    populatedMetadata.getString("sha256"),
                    0,
                ),
                wrongProfilePlan,
                populated,
            )
        }
    }

    private fun readSnapshot(metadata: JSONObject): ByteArray {
        val name = metadata.getString("file")
        val bytes = readAsset(name)
        check(sha256(bytes) == metadata.getString("sha256")) { "$name digest mismatch" }
        return bytes
    }

    private fun request(planDigest: String, stateDigest: String, offset: Int): ByteArray =
        JSONObject()
            .put("abiVersion", 1)
            .put("planSha256", planDigest)
            .put("stateSha256", stateDigest)
            .put("name", "values")
            .put("keys", JSONArray())
            .put("offset", offset)
            .put("limit", 2)
            .toString()
            .toByteArray(Charsets.UTF_8)

    private fun assertPage(page: LedgerSnapshot.Page, expected: List<String>, nextOffset: Int?) {
        check(page.kind == "list") { "expected List page, got ${page.kind}" }
        check(page.entries == expected) { "unexpected List entries ${page.entries}" }
        check(page.nextOffset == nextOffset) {
            "expected next offset $nextOffset, got ${page.nextOffset}"
        }
    }

    private fun expectInvalidArgument(label: String, action: () -> Unit) {
        try {
            action()
        } catch (error: NoctiumFailure) {
            check(error.status == INVALID_ARGUMENT) {
                "$label: expected status $INVALID_ARGUMENT, got ${error.status}"
            }
            return
        }
        error("Expected $label to fail")
    }

    private fun readAsset(name: String): ByteArray =
        targetContext.assets.open("native-collection-pages/$name").use { it.readBytes() }

    private fun sha256(bytes: ByteArray): String = MessageDigest.getInstance("SHA-256")
        .digest(bytes)
        .joinToString("") { "%02x".format(it.toInt() and 0xff) }

    private fun tamper(digest: String): String =
        if (digest[0] == '0') "1${digest.substring(1)}" else "0${digest.substring(1)}"

    private companion object {
        const val PLAN_FILE = "AndroidCollectionPages.inspect.impact.json"
        const val PASS_MARKER = "NOCTIUM_ANDROID_COLLECTION_PAGES_PASS"
        const val FAIL_MARKER = "NOCTIUM_ANDROID_COLLECTION_PAGES_FAIL"
        const val INVALID_ARGUMENT = 1
        const val WRONG_PROFILE = "noctium-invalid-profile"
    }
}
