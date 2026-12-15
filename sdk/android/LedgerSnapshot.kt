package org.noctium.sdk

import org.json.JSONArray
import org.json.JSONObject

/** Reads authenticated public collection pages from an immutable ledger snapshot. */
object LedgerSnapshot {
    /** One typed page. Native scalar values retain their canonical JSON representation. */
    data class Page(val kind: String, val entries: List<Any?>, val nextOffset: Int?)

    /**
     * Reads the native collection page ABI. The request must pin the exact plan and state
     * bytes with independently trusted SHA-256 digests.
     */
    @JvmStatic
    fun collectionPage(request: ByteArray, plan: ByteArray, snapshot: ByteArray): ByteArray =
        Native.collectionPage(request, plan, snapshot)

    /** Reads and validates a List page returned by [collectionPage]. */
    @JvmStatic
    fun listPage(request: ByteArray, plan: ByteArray, snapshot: ByteArray): Page {
        val result = JSONObject(collectionPage(request, plan, snapshot).toString(Charsets.UTF_8))
        check(result.getInt("abiVersion") == 1) { "Unsupported Noctium page ABI" }
        val kind = result.getString("kind")
        check(kind == "list") { "Expected a Noctium List page, got $kind" }
        val sourceEntries = result.getJSONArray("entries")
        val entries = List(sourceEntries.length()) { sourceEntries.get(it) }
        val next = result.get("nextOffset")
        val nextOffset = if (next === JSONObject.NULL) {
            null
        } else {
            val number = next as? Number ?: error("Invalid Noctium page offset")
            val offset = number.toLong()
            check(offset >= 0 && offset <= 1_048_576 && number.toDouble() == offset.toDouble()) {
                "Invalid Noctium page offset"
            }
            offset.toInt()
        }
        return Page(kind, entries, nextOffset)
    }
}
