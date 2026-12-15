package org.noctium.sdk.tests

import java.io.File
import org.json.JSONObject
import org.noctium.sdk.NativeProof

/** The claim has explicit private inputs. It consumes no typed witness session. */
class PrivateClaimSmoke : WitnessSmoke() {
    override fun testProof(directory: File): String {
        val target = JSONObject(File(directory, "target.json").readText())
        check(target.getInt("k") == 9)
        check(target.getString("profile") == "midnight-ledger-9-zkir-3.2.1")
        val bundle = File(directory, "bundle")
        val plan = JSONObject(File(bundle, "plan/entrypoint.impact.json").readText())
        check(plan.getString("contractName") == "PrivateClaim" && plan.getString("entrypoint") == "claim")
        val descriptor = target.put("bundleDirectory", bundle.canonicalPath)
            .put("proofServiceCapability", "host.prover").put("maxResponseBytes", 1_048_576).bytes()
        val srs = File(directory, "srs").readBytes()
        val inputs = File(directory, "synthetic-claim.json").readBytes()
        val changed = inputs.json()
        check(changed.getJSONObject("inputs").getString("secret") == "42")
        changed.getJSONObject("inputs").put("secret", "0")
        expectStatus(1, "changed claim secret") { NativeProof.open(descriptor, changed.bytes(), srs).close() }
        NativeProof.open(descriptor, inputs, srs).use(::prove)
        return "NOCTIUM_ANDROID_K9_CLAIM_PASS ${target.getString("trustedManifestSha256")}\n"
    }
}
