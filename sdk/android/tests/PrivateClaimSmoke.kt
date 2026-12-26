package org.noctium.sdk.tests

import java.io.File
import java.security.MessageDigest
import org.json.JSONObject
import org.noctium.sdk.NativeProof

/** The claim has explicit private inputs. It consumes no typed witness session. */
class PrivateClaimSmoke : WitnessSmoke() {
    private fun digest(data: ByteArray) =
        MessageDigest.getInstance("SHA-256").digest(data).joinToString("") { "%02x".format(it) }

    override fun testProof(directory: File): String {
        val target = JSONObject(File(directory, "target.json").readText())
        check(target.getInt("k") == 9)
        check(target.getString("profile") == "midnight-ledger-10-zkir-4.0.0-rc.2")
        val bundle = File(directory, "bundle")
        val manifest = digest(File(bundle, "manifest.json").readBytes())
        check(manifest == target.getString("trustedManifestSha256"))
        val plan = JSONObject(File(bundle, "plan/entrypoint.impact.json").readText())
        check(plan.getString("contractName") == "PrivateClaim" && plan.getString("entrypoint") == "claim")
        val descriptor = target.put("bundleDirectory", bundle.canonicalPath)
            .put("proofServiceCapability", "host.prover").put("maxResponseBytes", 1_048_576).bytes()
        val srs = File(directory, "srs").readBytes()
        val parameters = digest(srs)
        check(parameters == target.getString("proofParametersSha256"))
        val chain = File(directory, "chain.params").readBytes()
        val inputs = File(directory, "synthetic-claim.json").readBytes()
        val changed = inputs.json()
        check(changed.getJSONObject("inputs").getString("secret") == "42")
        changed.getJSONObject("inputs").put("secret", "0")
        for (malformed in malformedParameters(chain)) {
            expectStatus(8, "malformed chain parameters") { NativeProof.open(descriptor, inputs, malformed, srs).close() }
        }
        expectStatus(1, "changed claim secret") { NativeProof.open(descriptor, changed.bytes(), chain, srs).close() }
        // Modify only the temporary copy under the instrumented app's cache.
        for (name in listOf("keys/entrypoint.verifier", "plan/entrypoint.impact.json")) {
            val file = File(bundle, name)
            val original = file.readBytes()
            try {
                file.writeBytes(original.copyOf().apply { this[0] = (this[0].toInt() xor 1).toByte() })
                expectStatus(1, "changed claim bundle") { NativeProof.open(descriptor, inputs, chain, srs).close() }
            } finally {
                file.writeBytes(original)
            }
        }
        val proved = NativeProof.open(descriptor, inputs, chain, srs).use(::prove)
        check(proved.getString("profile") == target.getString("profile"))
        val report = JSONObject()
            .put("status", proved.get("status")).put("proofVerified", true)
            .put("operation", "PrivateClaim.claim").put("profile", proved.get("profile"))
            .put("k", target.get("k")).put("manifestSha256", manifest)
            .put("proofParametersSha256", parameters).put("syntheticInputsSha256", digest(inputs))
            .put("verifierSha256", digest(File(bundle, "keys/entrypoint.verifier").readBytes()))
            .put("planSha256", digest(File(bundle, "plan/entrypoint.impact.json").readBytes()))
            .put("wrongSecretRejected", true).put("wrongVerifierRejected", true).put("wrongPlanRejected", true)
            .put("funded", proved.get("funded")).put("submitted", proved.get("submitted"))
            .put("publicIntentHex", proved.get("publicIntentHex"))
            .put("publicIntentSha256", proved.get("publicIntentSha256"))
        return "NOCTIUM_ANDROID_K9_CLAIM_PASS $manifest\n$report\n"
    }
}
