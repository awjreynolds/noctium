import Foundation
import Noctium
import XCTest

// Use the K7 bundle and tests/fixtures/k7-rust-swift-corpus.json from the
// Rust and Swift statement comparison. Only the attempt ID changes per run.
final class WitnessHandoffTests: XCTestCase {
    func testAuthenticatedWitnessHandoffAndProofCancellation() throws {
        let (cancelled, descriptor) = try startFixture(attemptID: String(repeating: "a", count: 64))
        XCTAssertEqual(try decode(cancelled.session.advance())["status"] as? String, "need_host")
        XCTAssertEqual(try decode(cancelled.session.cancel())["status"] as? String, "cancelled")
        XCTAssertThrowsError(try cancelled.session.privateRequest())
        XCTAssertThrowsError(try cancelled.prepareProof(descriptor: descriptor)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }

        let attempt = String(repeating: "b", count: 64)
        let (target, valid) = try startFixture(attemptID: attempt)
        try complete(target.session, attemptID: attempt)
        let completed = try target.session.advance()
        var altered = try decode(valid)
        altered["proofParametersSha256"] = String(repeating: "0", count: 64)
        XCTAssertThrowsError(try target.prepareProof(descriptor: encode(altered))) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertEqual(try target.session.advance(), completed)
        let proof = try target.prepareProof(descriptor: valid)
        XCTAssertThrowsError(try target.session.advance()) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(2))
        }
        try proof.cancel()
        XCTAssertThrowsError(try proof.proveLocally()) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
    }

#if NOCTIUM_LOCALNET
    // Use the packaged Rust proof and transaction client without a wallet or
    // a node. No request reaches funding, signing or submission.
    func testProvedWitnessRejectsStaleSnapshotAndCancelsBeforeFunding() throws {
        let attempt = String(repeating: "e", count: 64)
        let (target, options) = try startFixture(attemptID: attempt)
        try complete(target.session, attemptID: attempt)
        let proof = try target.prepareProof(descriptor: options)
        let descriptor = try encode([
            "abiVersion": 1,
            "policy": [
                "networkId": "undeployed", "genesis": String(repeating: "8", count: 64),
                "specVersion": 3000000, "transactionVersion": 4,
                "profile": "midnight-ledger-10-zkir-4.0.0-rc.2", "maxDust": "10000000000000000000000",
            ] as [String: Any],
            "capabilities": ["chain": "chain", "funding": "wallet", "signing": "signer", "journal": "store"],
        ])
        XCTAssertThrowsError(try proof.startDevelopmentCall(descriptor: descriptor)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
        XCTAssertEqual(try decode(proof.proveLocally())["status"] as? String, "proved")
        XCTAssertThrowsError(try proof.cancel()) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
        var malformed = try decode(descriptor)
        malformed.removeValue(forKey: "capabilities")
        XCTAssertThrowsError(try proof.startDevelopmentCall(descriptor: encode(malformed))) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        let call = try proof.startDevelopmentCall(descriptor: descriptor)
        XCTAssertThrowsError(try proof.startDevelopmentCall(descriptor: descriptor)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
        let first = try call.send(.prepare)
        XCTAssertEqual(try decode(first)["operation"] as? String, "chain.snapshot.v1")
        XCTAssertEqual(try decode(call.reportServiceFailure(first))["status"] as? String, "step_error")
        let retry = try call.send(.prepare)
        XCTAssertEqual(try decode(retry)["operation"] as? String, "chain.snapshot.v1")
        let firstID = try XCTUnwrap(decode(first)["requestId"] as? String)
        let retryID = try XCTUnwrap(decode(retry)["requestId"] as? String)
        XCTAssertNotEqual(firstID, retryID)
        XCTAssertThrowsError(try call.reportServiceFailure(first)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(4))
        }
        XCTAssertEqual(try call.advance(), retry)
        XCTAssertThrowsError(try call.close())
        let cancelled = try decode(call.send(.cancel))
        XCTAssertEqual(cancelled["phase"] as? String, "Cancelled")
        XCTAssertNil(cancelled["transactionId"])
        XCTAssertNil(cancelled["receipt"])
        XCTAssertThrowsError(try call.reportServiceFailure(retry)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(4))
        }
        XCTAssertThrowsError(try call.finalizedState())
        XCTAssertThrowsError(try call.sealedTransaction())
        XCTAssertThrowsError(try call.send(.submit))
        XCTAssertThrowsError(try call.send(.commit))
        try call.close()
        XCTAssertThrowsError(try call.advance()) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(2))
        }
    }
#endif

    private func startFixture(attemptID: String) throws -> (NativeWitness, Data) {
        let environment = ProcessInfo.processInfo.environment
        guard let directory = environment["NOCTIUM_SWIFT_PROOF_FIXTURE"],
              let corpus = environment["NOCTIUM_SWIFT_CROSS_HOST_CORPUS"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_PROOF_FIXTURE and NOCTIUM_SWIFT_CROSS_HOST_CORPUS")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let descriptor = try Data(contentsOf: root.appendingPathComponent("target.json"))
        var options = try decode(descriptor)
        let bundle = try XCTUnwrap(options.removeValue(forKey: "bundleDirectory") as? String)
        let control = URL(fileURLWithPath: bundle).appendingPathComponent("witness/entrypoint.control.json")
        options["proofServiceCapability"] = "host.prover"
        options["maxResponseBytes"] = 1_048_576

        var begin = try decode(Data(contentsOf: URL(fileURLWithPath: corpus)))
        var context = try XCTUnwrap(begin["hostContext"] as? [String: Any])
        context["attemptId"] = attemptID
        begin["hostContext"] = context
        let target = try NativeWitness(
            targetDescriptor: descriptor, initialState: Data(#"{"state":{"total":"0"}}"#.utf8),
            chainParameters: ChainParameters.fromFile(), parameters: Data(contentsOf: root.appendingPathComponent("srs")),
            plan: Data(contentsOf: control), begin: encode(begin)
        )
        return (target, try encode(options))
    }

    private func complete(_ session: WitnessSession, attemptID: String) throws {
        for name in ["cache", "cache", "lookup", "cache", "lookup"] {
            let step = try decode(session.advance())
            let request = try XCTUnwrap(step["request"] as? [String: Any])
            XCTAssertEqual(request["name"] as? String, name)
            var reply = request.filter { ["requestId", "operation", "capability", "schema"].contains($0.key) }
            reply["protocolVersion"] = 2
            reply["attemptId"] = attemptID
            reply["outcome"] = "value"
            reply["value"] = name == "cache" ? "1" : "14"
            _ = try session.resume(encode(reply), typed: true)
        }
        let finished = try decode(session.advance())
        XCTAssertEqual(finished["status"] as? String, "completed")
        XCTAssertEqual(finished["result"] as? String, "14")
    }

    private func decode(_ bytes: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: bytes) as? [String: Any])
    }

    private func encode(_ value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: value)
    }
}
