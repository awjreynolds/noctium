package org.noctium.sdk

import java.math.BigInteger
import org.json.JSONArray
import org.json.JSONObject

/** Reads authenticated public collection pages from an immutable ledger snapshot. */
object LedgerSnapshot {
    private const val FIELD_MODULUS_DECIMAL =
        "52435875175126190479447740508185965837690552500527637822603658699938581184513"
    private val FIELD_MODULUS = BigInteger(
        FIELD_MODULUS_DECIMAL
    )

    /** One typed page. Native scalar values retain their canonical JSON representation. */
    data class Page(val kind: String, val entries: List<Any?>, val nextOffset: Int?)

    /** A typed page from a Map<Field, Bool> ledger declaration. */
    data class FieldBoolMapPage(val entries: List<Entry>, val nextOffset: Int?) {
        data class Entry(val key: String, val value: Boolean)
    }

    /** A typed page from a Set<Bytes32> ledger declaration. Members use lowercase hex. */
    data class Bytes32SetPage(val members: List<String>, val nextOffset: Int?)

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
        return Page(kind, entries, nextOffset(result))
    }

    /** Reads and decodes one authenticated Map<Field, Bool> page. */
    @JvmStatic
    fun fieldBoolMapPage(request: ByteArray, plan: ByteArray, snapshot: ByteArray): FieldBoolMapPage {
        val result = JSONObject(collectionPage(request, plan, snapshot).toString(Charsets.UTF_8))
        check(result.getInt("abiVersion") == 1) { "Unsupported Noctium page ABI" }
        val kind = result.getString("kind")
        check(kind == "map") { "Expected a Noctium Map page, got $kind" }
        val sourceEntries = result.getJSONArray("entries")
        val entries = List(sourceEntries.length()) { index ->
            val entry = sourceEntries.getJSONObject(index)
            check(entry.length() == 2) { "Invalid Noctium Map entry" }
            val key = entry.getString("key")
            check(isCanonicalField(key)) { "Invalid canonical Field key" }
            val value = entry.get("value") as? Boolean ?: error("Invalid Bool Map value")
            FieldBoolMapPage.Entry(key, value)
        }
        return FieldBoolMapPage(entries, nextOffset(result))
    }

    /** Reads and decodes one authenticated Set<Bytes32> page. */
    @JvmStatic
    fun bytes32SetPage(request: ByteArray, plan: ByteArray, snapshot: ByteArray): Bytes32SetPage {
        val result = JSONObject(collectionPage(request, plan, snapshot).toString(Charsets.UTF_8))
        check(result.getInt("abiVersion") == 1) { "Unsupported Noctium page ABI" }
        val kind = result.getString("kind")
        check(kind == "set") { "Expected a Noctium Set page, got $kind" }
        val sourceEntries = result.getJSONArray("entries")
        val members = List(sourceEntries.length()) { index ->
            val entry = sourceEntries.getJSONObject(index)
            check(entry.length() == 2) { "Invalid Noctium Set entry" }
            check(entry.getString("kind") == "bytes") { "Expected a Bytes32 Set member" }
            val bytes = entry.getJSONArray("values")
            check(bytes.length() == 32) { "Invalid Bytes32 Set member length" }
            buildString(64) {
                for (byteIndex in 0 until bytes.length()) {
                    val number = bytes.get(byteIndex) as? Number
                        ?: error("Invalid Noctium Bytes32 byte")
                    val byte = number.toInt()
                    check(byte in 0..255 && number.toDouble() == byte.toDouble()) {
                        "Invalid Noctium Bytes32 byte"
                    }
                    append(HEX_DIGITS[byte ushr 4])
                    append(HEX_DIGITS[byte and 0x0f])
                }
            }
        }
        return Bytes32SetPage(members, nextOffset(result))
    }

    private fun nextOffset(result: JSONObject): Int? {
        val next = result.get("nextOffset")
        if (next === JSONObject.NULL) return null
        val number = next as? Number ?: error("Invalid Noctium page offset")
        val offset = number.toLong()
        check(offset >= 0 && offset <= 1_048_576 && number.toDouble() == offset.toDouble()) {
            "Invalid Noctium page offset"
        }
        return offset.toInt()
    }

    private fun isCanonicalField(value: String): Boolean {
        if (value.isEmpty() || value.length > FIELD_MODULUS_DECIMAL.length) return false
        if (value.any { it !in '0'..'9' } ||
            (value.length > 1 && value.startsWith('0'))
        ) return false
        return BigInteger(value) < FIELD_MODULUS
    }

    private const val HEX_DIGITS = "0123456789abcdef"
}
