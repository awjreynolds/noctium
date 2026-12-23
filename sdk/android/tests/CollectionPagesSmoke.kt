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
    /** Copying a call keeps its pinned digests, so each refusal case changes only what it names. */
    private data class PageCall(
        val name: String,
        val plan: ByteArray,
        val snapshot: ByteArray,
        val planDigest: String,
        val snapshotDigest: String,
        val offset: Int = 0,
    )

    private val refusals = mutableListOf<String>()

    override fun onCreate(arguments: Bundle?) {
        super.onCreate(arguments)
        start()
    }

    override fun onStart() {
        try {
            runCollectionPages()
            finish(Activity.RESULT_OK, Bundle().apply {
                putString("stream", "$PASS_MARKER\n${refusals.joinToString("\n")}\n")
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
            request(planDigest, emptyMetadata.getString("sha256"), "values", 0), plan, empty,
        )
        assertPage(emptyPage, emptyList(), null)

        val firstPage = LedgerSnapshot.listPage(
            request(planDigest, populatedMetadata.getString("sha256"), "values", 0), plan, populated,
        )
        assertPage(firstPage, listOf("11", "22"), 2)
        val continuationOffset = checkNotNull(firstPage.nextOffset)
        val lastPage = LedgerSnapshot.listPage(
            request(planDigest, populatedMetadata.getString("sha256"), "values", continuationOffset),
            plan,
            populated,
        )
        assertPage(lastPage, listOf("33"), null)

        val emptyMapPage = LedgerSnapshot.fieldBoolMapPage(
            request(planDigest, emptyMetadata.getString("sha256"), "flags", 0), plan, empty,
        )
        assertMapPage(emptyMapPage, emptyList(), null)

        val mapSnapshots = fixture.getJSONObject("mapSnapshots")
        val beforeMetadata = mapSnapshots.getJSONObject("beforeOverwrite")
        val afterMetadata = mapSnapshots.getJSONObject("afterOverwrite")
        val before = readSnapshot(beforeMetadata)
        val after = readSnapshot(afterMetadata)
        val beforePage = LedgerSnapshot.fieldBoolMapPage(
            request(planDigest, beforeMetadata.getString("sha256"), "flags", 0), plan, before,
        )
        assertMapPage(beforePage, listOf(entry("1", true), entry("2", true)), null)
        val afterPage = LedgerSnapshot.fieldBoolMapPage(
            request(planDigest, afterMetadata.getString("sha256"), "flags", 0), plan, after,
        )
        assertMapPage(afterPage, listOf(entry("1", true), entry("2", false)), null)

        val populatedFirstMapPage = LedgerSnapshot.fieldBoolMapPage(
            request(planDigest, populatedMetadata.getString("sha256"), "flags", 0), plan, populated,
        )
        assertMapPage(populatedFirstMapPage, listOf(entry("1", true), entry("2", false)), 2)
        val mapContinuationOffset = checkNotNull(populatedFirstMapPage.nextOffset)
        val populatedLastMapPage = LedgerSnapshot.fieldBoolMapPage(
            request(
                planDigest,
                populatedMetadata.getString("sha256"),
                "flags",
                mapContinuationOffset,
            ),
            plan,
            populated,
        )
        assertMapPage(populatedLastMapPage, listOf(entry("10", true)), null)

        val emptySetPage = LedgerSnapshot.bytes32SetPage(
            request(planDigest, emptyMetadata.getString("sha256"), "members", 0), plan, empty,
        )
        assertSetPage(emptySetPage, emptyList(), null)

        val setSnapshots = fixture.getJSONObject("setSnapshots")
        val insertedMetadata = setSnapshots.getJSONObject("inserted")
        val duplicateMetadata = setSnapshots.getJSONObject("duplicate")
        val removedMetadata = setSnapshots.getJSONObject("removed")
        val insertedSnapshot = readSnapshot(insertedMetadata)
        val duplicateSnapshot = readSnapshot(duplicateMetadata)
        check(insertedSnapshot.contentEquals(duplicateSnapshot)) {
            "duplicate Set insertion changed the tagged snapshot bytes"
        }
        val insertedSetPage = LedgerSnapshot.bytes32SetPage(
            request(planDigest, insertedMetadata.getString("sha256"), "members", 0),
            plan,
            insertedSnapshot,
        )
        assertSetPage(insertedSetPage, listOf(bytes32(1), bytes32(4)), 2)
        val insertedSetLastPage = LedgerSnapshot.bytes32SetPage(
            request(planDigest, insertedMetadata.getString("sha256"), "members", 2),
            plan,
            insertedSnapshot,
        )
        assertSetPage(insertedSetLastPage, listOf(bytes32(9)), null)

        val duplicateSetPage = LedgerSnapshot.bytes32SetPage(
            request(planDigest, duplicateMetadata.getString("sha256"), "members", 0),
            plan,
            duplicateSnapshot,
        )
        assertSetPage(duplicateSetPage, insertedSetPage.members, insertedSetPage.nextOffset)

        val removedSnapshot = readSnapshot(removedMetadata)
        val removedSetPage = LedgerSnapshot.bytes32SetPage(
            request(planDigest, removedMetadata.getString("sha256"), "members", 0),
            plan,
            removedSnapshot,
        )
        assertSetPage(removedSetPage, listOf(bytes32(1), bytes32(9)), null)

        val populatedDigest = populatedMetadata.getString("sha256")
        val listCall = PageCall("values", plan, populated, planDigest, populatedDigest)
        val setCall = PageCall(
            "members", plan, insertedSnapshot, planDigest, insertedMetadata.getString("sha256"),
        )
        val mapCall = PageCall("flags", plan, populated, planDigest, populatedDigest)
        for (call in listOf(listCall, setCall, mapCall)) checkArtifactRefusals(call)
        checkMapRefusals(mapCall)
        val truncated = insertedSnapshot.copyOf(insertedSnapshot.size - 1)
        expectRefusal(
            "truncated snapshot", setCall,
            setCall.copy(snapshot = truncated, snapshotDigest = sha256(truncated)),
        )
    }

    private fun checkArtifactRefusals(valid: PageCall) {
        expectRefusal(
            "tampered snapshot digest", valid,
            valid.copy(snapshotDigest = tamper(valid.snapshotDigest)),
        )
        expectRefusal(
            "wrong plan artifact", valid,
            valid.copy(plan = valid.plan + byteArrayOf('\n'.code.toByte())),
        )
        // The unedited plan goes through the same JSON encoder before each edited copy.
        val encoded = withPlan(valid) {}
        expectRefusal("wrong target name", encoded, withPlan(valid) {
            put("target", WRONG_PROFILE)
        })
        expectRefusal("wrong target profile name", encoded, withPlan(valid) {
            getJSONObject("targetProfile").put("name", WRONG_PROFILE)
        })
        expectRefusal("wrong target profile", encoded, withPlan(valid) {
            put("target", WRONG_PROFILE)
            getJSONObject("targetProfile").put("name", WRONG_PROFILE)
        })
    }

    private fun checkMapRefusals(valid: PageCall) {
        expectRefusal(
            "invalid page offset", valid, valid.copy(offset = INVALID_OFFSET), LIMIT_EXCEEDED,
        )
        expectRefusal("wrong layout", withPlan(valid) {}, withPlan(valid) {
            val flags = getJSONArray("state").getJSONObject(0)
            check(flags.getString("name") == "flags")
            val list = JSONObject().put("list", JSONObject().put("scalar", "Native"))
            flags.put("kind", JSONObject().put("tree", list))
        })
    }

    private fun withPlan(call: PageCall, edit: JSONObject.() -> Unit): PageCall {
        val plan = JSONObject(call.plan.toString(Charsets.UTF_8)).apply(edit)
            .toString().toByteArray(Charsets.UTF_8)
        return call.copy(plan = plan, planDigest = sha256(plan))
    }

    private fun expectRefusal(
        case: String,
        valid: PageCall,
        invalid: PageCall,
        status: Int = INVALID_ARGUMENT,
    ) {
        val label = "${valid.name}: $case"
        try {
            readPage(valid)
        } catch (error: NoctiumFailure) {
            throw IllegalStateException("$label: valid call got status ${error.status}", error)
        }
        expectStatus(label, status) { readPage(invalid) }
        refusals += "refused $label status $status"
    }

    private fun readPage(call: PageCall) {
        val request = request(call.planDigest, call.snapshotDigest, call.name, call.offset)
        when (call.name) {
            "values" -> LedgerSnapshot.listPage(request, call.plan, call.snapshot)
            "members" -> LedgerSnapshot.bytes32SetPage(request, call.plan, call.snapshot)
            "flags" -> LedgerSnapshot.fieldBoolMapPage(request, call.plan, call.snapshot)
            else -> error("Unknown declaration ${call.name}")
        }
    }

    private fun readSnapshot(metadata: JSONObject): ByteArray {
        val name = metadata.getString("file")
        val bytes = readAsset(name)
        check(sha256(bytes) == metadata.getString("sha256")) { "$name digest mismatch" }
        return bytes
    }

    private fun request(
        planDigest: String,
        stateDigest: String,
        name: String,
        offset: Int,
        limit: Int = 2,
    ): ByteArray =
        JSONObject()
            .put("abiVersion", 1)
            .put("planSha256", planDigest)
            .put("stateSha256", stateDigest)
            .put("name", name)
            .put("keys", JSONArray())
            .put("offset", offset)
            .put("limit", limit)
            .toString()
            .toByteArray(Charsets.UTF_8)

    private fun assertPage(page: LedgerSnapshot.Page, expected: List<String>, nextOffset: Int?) {
        check(page.kind == "list") { "expected List page, got ${page.kind}" }
        check(page.entries == expected) { "unexpected List entries ${page.entries}" }
        check(page.nextOffset == nextOffset) {
            "expected next offset $nextOffset, got ${page.nextOffset}"
        }
    }

    private fun entry(key: String, value: Boolean): LedgerSnapshot.FieldBoolMapPage.Entry =
        LedgerSnapshot.FieldBoolMapPage.Entry(key, value)

    private fun assertMapPage(
        page: LedgerSnapshot.FieldBoolMapPage,
        expected: List<LedgerSnapshot.FieldBoolMapPage.Entry>,
        nextOffset: Int?,
    ) {
        check(page.entries == expected) { "unexpected Map entries ${page.entries}" }
        check(page.nextOffset == nextOffset) {
            "expected next offset $nextOffset, got ${page.nextOffset}"
        }
    }

    private fun bytes32(byte: Int): String {
        check(byte in 0..255)
        return byte.toString(16).padStart(2, '0').repeat(32)
    }

    private fun assertSetPage(
        page: LedgerSnapshot.Bytes32SetPage,
        expected: List<String>,
        nextOffset: Int?,
    ) {
        check(page.members == expected) { "unexpected Set members ${page.members}" }
        check(page.nextOffset == nextOffset) {
            "expected next offset $nextOffset, got ${page.nextOffset}"
        }
    }

    private fun expectStatus(label: String, status: Int, action: () -> Unit) {
        try {
            action()
        } catch (error: NoctiumFailure) {
            check(error.status == status) {
                "$label: expected status $status, got ${error.status}"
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
        const val LIMIT_EXCEEDED = 5
        const val INVALID_OFFSET = 1_048_577
        const val WRONG_PROFILE = "noctium-invalid-profile"
    }
}
