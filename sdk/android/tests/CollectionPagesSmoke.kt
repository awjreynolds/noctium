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

        val tamperedStateDigest = tamper(populatedMetadata.getString("sha256"))
        expectInvalidArgument("tampered snapshot digest") {
            LedgerSnapshot.collectionPage(
                request(planDigest, tamperedStateDigest, "flags", 0),
                plan,
                populated,
            )
        }

        expectInvalidArgument("tampered Set snapshot digest") {
            LedgerSnapshot.bytes32SetPage(
                request(
                    planDigest,
                    tamper(insertedMetadata.getString("sha256")),
                    "members",
                    0,
                ),
                plan,
                insertedSnapshot,
            )
        }

        expectInvalidArgument("wrong plan artifact") {
            LedgerSnapshot.bytes32SetPage(
                request(planDigest, insertedMetadata.getString("sha256"), "members", 0),
                plan + byteArrayOf('\n'.code.toByte()),
                insertedSnapshot,
            )
        }

        expectStatus("invalid page offset", LIMIT_EXCEEDED) {
            LedgerSnapshot.collectionPage(
                request(
                    planDigest,
                    populatedMetadata.getString("sha256"),
                    "flags",
                    INVALID_OFFSET,
                ),
                plan,
                populated,
            )
        }

        val malformedFlagsLayoutPlan = JSONObject(plan.toString(Charsets.UTF_8)).apply {
            val declarations = getJSONArray("state")
            val flags = declarations.getJSONObject(0)
            check(flags.getString("name") == "flags")
            flags.put(
                "kind",
                JSONObject().put("tree", JSONObject().put("list", JSONObject().put("scalar", "Native"))),
            )
        }.toString().toByteArray(Charsets.UTF_8)
        expectInvalidArgument("authenticated wrong Map layout") {
            LedgerSnapshot.collectionPage(
                request(
                    sha256(malformedFlagsLayoutPlan),
                    populatedMetadata.getString("sha256"),
                    "flags",
                    0,
                ),
                malformedFlagsLayoutPlan,
                populated,
            )
        }

        val truncatedSnapshot = insertedSnapshot.copyOf(insertedSnapshot.size - 1)
        expectInvalidArgument("truncated state with matching digest") {
            LedgerSnapshot.bytes32SetPage(
                request(
                    planDigest,
                    sha256(truncatedSnapshot),
                    "members",
                    0,
                ),
                plan,
                truncatedSnapshot,
            )
        }

        val wrongProfilePlan = JSONObject(plan.toString(Charsets.UTF_8)).apply {
            put("target", WRONG_PROFILE)
            getJSONObject("targetProfile").put("name", WRONG_PROFILE)
        }.toString().toByteArray(Charsets.UTF_8)
        expectInvalidArgument("wrong target profile") {
            LedgerSnapshot.bytes32SetPage(
                request(
                    sha256(wrongProfilePlan),
                    insertedMetadata.getString("sha256"),
                    "members",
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

    private fun expectInvalidArgument(label: String, action: () -> Unit) {
        expectStatus(label, INVALID_ARGUMENT, action)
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
