import Foundation
import Noctium
import XCTest
import CryptoKit

final class WitnessSessionTests: XCTestCase {
    func testTypedWitnessAndCancellation() throws {
        let fixture = try XCTUnwrap(
            ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_PLAN"],
            "Set NOCTIUM_SWIFT_PLAN to the compiled TypedWitness.scalarHost.control.json"
        )
        let plan = try decode(Data(contentsOf: URL(fileURLWithPath: fixture)))
        let attemptID = String(repeating: "b", count: 64)
        var fields = try beginFields(attemptID: attemptID)
        fields["plan"] = plan
        let begin = try encode(fields)
        let session = try WitnessSession(begin: begin)
        try complete(session, attemptID: attemptID)

        let cancelled = try WitnessSession(begin: begin)
        _ = try cancelled.advance()
        XCTAssertEqual(try decode(cancelled.cancel())["status"] as? String, "cancelled")
        XCTAssertThrowsError(try cancelled.privateRequest())
    }

    func testAuthenticatedWitnessProvesLocally() throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_PROOF_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_PROOF_FIXTURE to the native proof fixture directory")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let corpus = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_CROSS_HOST_CORPUS"]
        var captured: WitnessTrace?
        let proof = try prepareFixture(
            root: root, attemptID: String(repeating: "d", count: 64), corpusPath: corpus,
            traceSink: { captured = $0 }
        )
        let trace = try XCTUnwrap(captured)
        XCTAssertTrue(trace.staleReplyRejected)
        let intent = try decode(proof.proveLocally())
        XCTAssertEqual(intent["status"] as? String, "proved")
        XCTAssertEqual(intent["funded"] as? Bool, false)
        XCTAssertEqual(intent["submitted"] as? Bool, false)
        XCTAssertFalse(try XCTUnwrap(intent["publicIntentHex"] as? String).isEmpty)
        if corpus != nil {
            let report = try encode([
                "callbacks": trace.callbacks, "result": trace.result, "intent": intent,
                "staleReplyRejected": trace.staleReplyRejected,
            ])
            print("NOCTIUM_SWIFT_STATEMENT \(String(decoding: report, as: UTF8.self))")
        }
    }

    func testK9PrivateClaimProofOnly() throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_FIXTURE to a generated K9 fixture")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let bundle = root.appendingPathComponent("bundle", isDirectory: true)
        let targetBytes = try Data(contentsOf: root.appendingPathComponent("target.json"))
        let target = try decode(targetBytes)
        let manifestBytes = try Data(contentsOf: bundle.appendingPathComponent("manifest.json"))
        let manifestDigest = SHA256.hash(data: manifestBytes).map { String(format: "%02x", $0) }.joined()

        XCTAssertEqual(target["abiVersion"] as? Int, 1)
        XCTAssertEqual(target["profile"] as? String, "midnight-ledger-9-zkir-3.2.1")
        XCTAssertEqual(target["k"] as? Int, 9)
        XCTAssertEqual(
            target["proofParametersSha256"] as? String,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"
        )
        XCTAssertEqual(target["trustedManifestSha256"] as? String, manifestDigest)

        let manifest = try decode(manifestBytes)
        let entries = try XCTUnwrap(manifest["entries"] as? [[String: Any]])
        let expectedEntries = [
            ("source", "examples/PrivateClaim.lean", "060fc202fc93997c65bf68f144d9aa4047a1fa1e80692444e6cd0bb5ac550201"),
            ("plan", "PrivateClaim.claim.impact.json", "24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c"),
            ("circuit", "PrivateClaim.claim.zkir", "8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e"),
            ("profile", "target.json", "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093"),
        ]
        for (role, name, expectedDigest) in expectedEntries {
            let entry = try XCTUnwrap(entries.first {
                $0["role"] as? String == role && $0["name"] as? String == name
            }, "Missing authenticated bundle entry \(role):\(name)")
            XCTAssertEqual(entry["sha256"] as? String, expectedDigest)
        }

        let schemaBytes = try Data(contentsOf: bundle.appendingPathComponent("schema/noctium.json"))
        let schema = try decode(schemaBytes)
        let targetProfile = try XCTUnwrap(schema["targetProfile"] as? [String: Any])
        XCTAssertEqual(targetProfile["name"] as? String, "midnight-ledger-9-zkir-3.2.1")
        let contracts = try XCTUnwrap(schema["contracts"] as? [[String: Any]])
        let contract = try XCTUnwrap(contracts.first { $0["name"] as? String == "PrivateClaim" })
        let entrypoints = try XCTUnwrap(contract["entrypoints"] as? [[String: Any]])
        XCTAssertTrue(entrypoints.contains { $0["name"] as? String == "claim" })

        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let parameterDigest = SHA256.hash(data: parameters).map { String(format: "%02x", $0) }.joined()
        XCTAssertEqual(parameterDigest, target["proofParametersSha256"] as? String)
        let configuration = try Data(contentsOf: root.appendingPathComponent("synthetic-claim.json"))
        var descriptor = target
        descriptor["bundleDirectory"] = bundle.standardizedFileURL.resolvingSymlinksInPath().path
        descriptor["proofServiceCapability"] = "host.prover"
        descriptor["maxResponseBytes"] = 1_048_576
        let proofDescriptor = try encode(descriptor)

        try assertPrivateClaimRejectsZeroSecret(
            descriptor: proofDescriptor, configuration: configuration, parameters: parameters
        )

        let proof = try NativeProof(
            descriptor: proofDescriptor, configuration: configuration, parameters: parameters
        )
        let outcome = try decode(proof.proveLocally())
        XCTAssertEqual(outcome["status"] as? String, "proved")
        XCTAssertEqual(outcome["profile"] as? String, "midnight-ledger-9-zkir-3.2.1")
        XCTAssertEqual(outcome["funded"] as? Bool, false)
        XCTAssertEqual(outcome["submitted"] as? Bool, false)
        let publicIntentHex = try XCTUnwrap(outcome["publicIntentHex"] as? String)
        XCTAssertFalse(publicIntentHex.isEmpty)
        let publicIntent = try data(fromHex: publicIntentHex)
        let publicIntentDigest = SHA256.hash(data: publicIntent).map { String(format: "%02x", $0) }.joined()
        XCTAssertEqual(outcome["publicIntentSha256"] as? String, publicIntentDigest)

        let report = try encode([
            "status": "proved", "proofVerified": true, "operation": "PrivateClaim.claim",
            "profile": "midnight-ledger-9-zkir-3.2.1", "k": 9,
            "manifestSha256": manifestDigest, "proofParametersSha256": parameterDigest,
            "publicIntentSha256": publicIntentDigest, "wrongSecretRejected": true,
            "funded": false, "submitted": false, "transactionSubmitted": false,
        ])
        print("NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_ONLY \(String(decoding: report, as: UTF8.self))")
    }

#if NOCTIUM_LOCALNET
    func testOriginalPrivateClaimLocalnet() throws {
        try runOriginalPrivateClaimLocalnet(submission: .acknowledge)
    }

    #if NOCTIUM_TEST_SUBMIT_LOSS && os(macOS)
    func testOriginalPrivateClaimRecoversLostSubmitReply() throws {
        try runOriginalPrivateClaimLocalnet(submission: .discardReply)
    }
    #endif

    private func runOriginalPrivateClaimLocalnet(submission: Submission) throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE for the original private claim")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let id = freshAttempt()
        let namespace = "swift-claim-\(id.prefix(16))"
        var localnetConfig = try decode(Data(contentsOf: root.appendingPathComponent("localnet.json")))
        localnetConfig["journalDirectory"] = root.appendingPathComponent("journal-\(id)").path
        if submission == .discardReply {
            guard localnetConfig["endpoint"] as? String == "http://127.0.0.1:39944",
                  localnetConfig["parameterSource"] as? String == "http://127.0.0.1:39944" else {
                throw WitnessSession.Failure.invalidResult
            }
        }
        var localnet: DevelopmentLocalnet? = try DevelopmentLocalnet(
            configuration: encode(localnetConfig), developmentSeed: Data(repeating: 0, count: 31) + Data([1])
        )
        let context = try decode(XCTUnwrap(localnet).context())
        let blockTime = try XCTUnwrap(context["blockTime"] as? String)
        var options = try decode(Data(contentsOf: root.appendingPathComponent("proof.json")))
        options["ttl"] = try XCTUnwrap(UInt64(blockTime)) + 1800
        let proofDescriptor = try encode(options)
        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let configuration = try Data(contentsOf: root.appendingPathComponent("runtime-config.json"))
        try assertPrivateClaimRejectsZeroSecret(
            descriptor: proofDescriptor, configuration: configuration, parameters: parameters
        )
        let proof = try NativeProof(
            descriptor: proofDescriptor, configuration: configuration, parameters: parameters
        )
        XCTAssertEqual(try decode(proof.proveLocally())["status"] as? String, "proved")
        let descriptor = try Data(contentsOf: root.appendingPathComponent("client.json"))
        let deployment = try proof.startDevelopmentDeployment(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-deploy")
        )
        let deployReceipt = try finalize(deployment, on: XCTUnwrap(localnet))
        XCTAssertEqual(deployReceipt["event"] as? String, "Deploy")
        try deployment.close()

        let call = try proof.startDevelopmentCall(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-call")
        )
        let callReceipt: [String: Any]
        let state: Data
        switch submission {
        case .acknowledge:
            callReceipt = try finalize(call, on: XCTUnwrap(localnet))
            state = try call.finalizedState()
            try requireClaimState(state, receipt: callReceipt, deployment: deployReceipt)
            try call.close()
        case .discardReply:
            #if NOCTIUM_TEST_SUBMIT_LOSS && os(macOS)
            let ready = try decode(call.advance())
            guard ready["status"] as? String == "ready", ready["entrypoint"] as? String == "claim",
                  let address = ready["contractAddress"] as? String,
                  address == deployReceipt["contractAddress"] as? String else {
                throw WitnessSession.Failure.invalidResult
            }
            let prepared = try drive(call, on: XCTUnwrap(localnet), from: call.send(.prepare))
            guard prepared["phase"] as? String == "Prepared",
                  prepared["event"] as? String == "Call",
                  prepared["contractAddress"] as? String == address else {
                throw WitnessSession.Failure.invalidResult
            }
            let transactionID = try XCTUnwrap(prepared["transactionId"] as? String)
            let attemptID = try XCTUnwrap(prepared["attemptId"] as? String)
            let sealed = try call.sealedTransaction()
            var context = try call.recoveryContext()
            defer { context.resetBytes(in: context.startIndex..<context.endIndex) }
            var dispatches = 0
            var discarded = false
            let uncertain = try drive(
                call, on: XCTUnwrap(localnet), from: call.send(.submit), submission: .discardReply, allowWallet: false
            ) { lost in
                dispatches += 1
                discarded = lost
            }
            guard dispatches == 1, discarded else { throw WitnessSession.Failure.invalidResult }
            try requireUncertainClaim(uncertain, transactionID: transactionID, attemptID: attemptID, address: address)
            try call.close()
            localnet = nil

            let recoveryHost = try seedlessRecoveryHost(localnetConfig)
            let recovered = try DevelopmentTransaction.recover(descriptor: descriptor, context: context)
            context.resetBytes(in: context.startIndex..<context.endIndex)
            let pending = try recovered.advance()
            let load = try decode(pending)
            guard load["status"] as? String == "need_host", load["operation"] as? String == "journal.load.v1",
                  load["capability"] as? String == "store", load["schema"] as? String == "native.trusted-record.v1" else {
                throw WitnessSession.Failure.invalidResult
            }
            let restored = try decode(recovered.resolve(pending, using: recoveryHost))
            try requireUncertainClaim(restored, transactionID: transactionID, attemptID: attemptID, address: address)
            guard try recovered.sealedTransaction() == sealed else { throw WitnessSession.Failure.invalidResult }
            callReceipt = try observe(recovered, on: recoveryHost, allowWallet: false)
            state = try recovered.finalizedState()
            guard callReceipt["transactionId"] as? String == transactionID,
                  callReceipt["contractAddress"] as? String == address,
                  try recovered.sealedTransaction() == sealed else { throw WitnessSession.Failure.invalidResult }
            try requireClaimState(state, receipt: callReceipt, deployment: deployReceipt)
            let committed = try drive(recovered, on: recoveryHost, from: recovered.send(.commit), allowWallet: false)
            guard committed["phase"] as? String == "Committed", committed["durableAcknowledged"] as? Bool == true,
                  committed["transactionId"] as? String == transactionID else { throw WitnessSession.Failure.invalidResult }
            try recovered.close()
            #else
            throw WitnessSession.Failure.invalidResult
            #endif
        }
        let stateFile = "\(namespace).state"
        try state.write(to: root.appendingPathComponent(stateFile), options: .withoutOverwriting)
        var report: [String: Any] = ["deployment": deployReceipt, "call": callReceipt, "stateFile": stateFile]
        let marker: String
        if submission == .discardReply {
            report["recovery"] = ["boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                                  "recoveredSameTransaction": true, "seedless": true] as [String: Any]
            marker = "NOCTIUM_SWIFT_PRIVATE_CLAIM_LOST_SUBMIT"
        } else {
            marker = "NOCTIUM_SWIFT_PRIVATE_CLAIM"
        }
        let record = try encode(report)
        print("\(marker) \(String(decoding: record, as: UTF8.self))")
    }

    private func requireClaimState(_ state: Data, receipt: [String: Any], deployment: [String: Any]) throws {
        let digest = SHA256.hash(data: state).map { String(format: "%02x", $0) }.joined()
        guard receipt["event"] as? String == "Call",
              let address = receipt["contractAddress"] as? String, address == deployment["contractAddress"] as? String,
              state.count == 1_874, receipt["contractStateBytes"] as? Int == state.count,
              digest == "d03deaed2a47e077412acd4db0fb3069e47cd41d05472eebb3c8182f0c938dc3",
              receipt["contractStateSha256"] as? String == digest else { throw WitnessSession.Failure.invalidResult }
    }

    #if NOCTIUM_TEST_SUBMIT_LOSS && os(macOS)
    private func requireUncertainClaim(
        _ status: [String: Any], transactionID: String, attemptID: String, address: String
    ) throws {
        guard status["status"] as? String == "step_done", status["phase"] as? String == "Uncertain",
              status["durableAcknowledged"] as? Bool == true, status["event"] as? String == "Call",
              status["transactionId"] as? String == transactionID, status["attemptId"] as? String == attemptID,
              status["contractAddress"] as? String == address, status["receipt"] == nil else {
            throw WitnessSession.Failure.invalidResult
        }
    }
    #endif

    func testDevelopmentTransactionRecoversTypedPrivateCommit() throws {
        try recoverTypedPrivateCommit(submission: .acknowledge)
    }

    #if NOCTIUM_TEST_SUBMIT_LOSS
    func testDevelopmentTransactionRecoversLostSubmitReply() throws {
        try recoverTypedPrivateCommit(submission: .discardReply)
    }
    #endif

    private enum Submission {
        case acknowledge, discardReply
    }

    private func recoverTypedPrivateCommit(submission: Submission) throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_LOCALNET_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_LOCALNET_FIXTURE for an isolated development run")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        var config = try decode(Data(contentsOf: root.appendingPathComponent("localnet.json")))
        let descriptor = try Data(contentsOf: root.appendingPathComponent("client.json"))
        let attemptID = freshAttempt()
        let namespace = "swift-witness-\(attemptID.prefix(16))"
        config["journalDirectory"] = root.appendingPathComponent("journal-\(attemptID)").path
        let localnet = try DevelopmentLocalnet(
            configuration: encode(config), developmentSeed: Data(repeating: 0, count: 31) + Data([1])
        )
        let chain = try decode(localnet.context())
        let chainTime = try XCTUnwrap(UInt64(try XCTUnwrap(chain["blockTime"] as? String)))
        var captured: WitnessTrace?
        let proof = try prepareFixture(
            root: root, attemptID: attemptID, namespace: namespace, revision: "r0", ttl: chainTime + 1800,
            traceSink: { captured = $0 }
        )
        let trace = try XCTUnwrap(captured)
        XCTAssertTrue(trace.staleReplyRejected)
        XCTAssertEqual(try decode(proof.proveLocally())["status"] as? String, "proved")

        let deploy = try proof.startDevelopmentDeployment(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-deployment")
        )
        let initial = try deploy.send(.prepare)
        XCTAssertThrowsError(try deploy.close())
        #if NOCTIUM_TEST_SUBMIT_LOSS
        if submission == .discardReply {
            XCTAssertThrowsError(try deploy.discardSubmitReply(initial, using: localnet)) { error in
                XCTAssertEqual(error as? WitnessSession.Failure, .invalidResult)
            }
            XCTAssertTrue(try deploy.advance() == initial)
        }
        #endif
        try drive(deploy, on: localnet, from: initial)
        try drive(deploy, on: localnet, from: deploy.send(.submit), submission: .acknowledge)
        let deploymentReceipt = try observe(deploy, on: localnet)
        XCTAssertEqual(deploymentReceipt["event"] as? String, "Deploy")
        try drive(deploy, on: localnet, from: deploy.send(.commit))
        try deploy.close()

        let call = try proof.startDevelopmentCall(descriptor: descriptor)
        XCTAssertThrowsError(try proof.startDevelopmentCall(descriptor: descriptor))
        try drive(call, on: localnet, from: call.send(.prepare))
        let recovery = try call.recoveryContext()
        let sealed = try call.sealedTransaction()
        XCTAssertEqual(try localnet.privateValue(namespace: namespace, key: "cache/last"), Data("null".utf8))
        var callSubmitDispatches = 0
        var submitReplyDiscarded = false
        let submitted = try drive(call, on: localnet, from: call.send(.submit), submission: submission) { discarded in
            callSubmitDispatches += 1
            submitReplyDiscarded = discarded
        }
        XCTAssertEqual(callSubmitDispatches, 1)
        XCTAssertEqual(submitReplyDiscarded, submission == .discardReply)
        let phase = submission == .discardReply ? "Uncertain" : "Submitted"
        XCTAssertEqual(submitted["phase"] as? String, phase)
        XCTAssertEqual(submitted["durableAcknowledged"] as? Bool, true)
        let transactionID = try XCTUnwrap(submitted["transactionId"] as? String)
        XCTAssertTrue(try localnet.privateValue(namespace: namespace, key: "cache/last") == Data("null".utf8))
        try call.close()

        let recoveryHost = try seedlessRecoveryHost(config)
        let resumed = try DevelopmentTransaction.recover(descriptor: descriptor, context: recovery)
        let restored = try drive(resumed, on: recoveryHost, from: resumed.advance())
        XCTAssertEqual(restored["phase"] as? String, phase)
        XCTAssertEqual(restored["durableAcknowledged"] as? Bool, true)
        XCTAssertEqual(restored["transactionId"] as? String, transactionID)
        let sameBytes = try resumed.sealedTransaction() == sealed
        XCTAssertTrue(sameBytes)
        let callReceipt = try observe(resumed, on: recoveryHost)
        XCTAssertEqual(callReceipt["event"] as? String, "Call")
        XCTAssertEqual(callReceipt["transactionId"] as? String, transactionID)
        XCTAssertEqual(callReceipt["contractAddress"] as? String, deploymentReceipt["contractAddress"] as? String)
        let finalState = try resumed.finalizedState()
        let digest = SHA256.hash(data: finalState).map { String(format: "%02x", $0) }.joined()
        XCTAssertEqual(digest, "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600")
        XCTAssertEqual(callReceipt["contractStateSha256"] as? String, digest)
        XCTAssertEqual(try recoveryHost.privateValue(namespace: namespace, key: "cache/last"), Data("null".utf8))
        let committed = try drive(resumed, on: recoveryHost, from: resumed.send(.commit))
        XCTAssertEqual(committed["phase"] as? String, "Committed")
        XCTAssertEqual(committed["transactionId"] as? String, transactionID)
        XCTAssertEqual(committed["durableAcknowledged"] as? Bool, true)
        XCTAssertEqual(committed["privateCommitted"] as? Bool, true)
        XCTAssertEqual(committed["privateRevision"] as? String, "r1")
        XCTAssertEqual(committed["privateAcknowledged"] as? Bool, true)
        let saved = try decode(recoveryHost.privateValue(namespace: namespace, key: "cache/last"))
        let matched = saved["value"] as? String == trace.result
        XCTAssertTrue(matched)
        try resumed.close()
        var report: [String: Any] = [
            "deployment": deploymentReceipt, "call": callReceipt,
            "callbacks": trace.callbacks, "staleReplyRejected": trace.staleReplyRejected,
            "recoveredTransactionId": transactionID, "sameTransactionBytes": sameBytes,
            "privateAcknowledged": try XCTUnwrap(committed["privateAcknowledged"] as? Bool),
            "sourcePrivateValueMatched": matched,
        ]
        if submission == .discardReply {
            report["callSubmitDispatches"] = callSubmitDispatches
            report["submitReplyDiscarded"] = submitReplyDiscarded
            report["submittedPhase"] = submitted["phase"]
            report["restoredPhase"] = restored["phase"]
            report["restoredDurable"] = restored["durableAcknowledged"]
        }
        let receipts = try encode(report)
        print("NOCTIUM_SWIFT_RECEIPTS \(String(decoding: receipts, as: UTF8.self))")
    }

    @discardableResult
    private func drive(
        _ transaction: DevelopmentTransaction, on localnet: DevelopmentLocalnet, from initial: Data,
        submission: Submission? = nil, allowWallet: Bool = true, onSubmit: ((Bool) -> Void)? = nil
    ) throws -> [String: Any] {
        var pending = initial
        var expectedSubmit = submission
        for _ in 0..<128 {
            let step = try decode(pending)
            guard step["status"] as? String == "need_host" else {
                guard expectedSubmit == nil, step["status"] as? String == "step_done" else {
                    throw WitnessSession.Failure.invalidResult
                }
                return step
            }
            // No broadcast during reload, observation or commit. Each submit gets exactly one request.
            if step["operation"] as? String == "chain.submit.v1" {
                guard let mode = expectedSubmit else { throw WitnessSession.Failure.invalidResult }
                expectedSubmit = nil
                if mode == .discardReply {
                    #if NOCTIUM_TEST_SUBMIT_LOSS
                    pending = try transaction.discardSubmitReply(pending, using: localnet)
                    onSubmit?(true)
                    continue
                    #else
                    throw WitnessSession.Failure.invalidResult
                    #endif
                }
                onSubmit?(false)
            }
            let sign = step["operation"] as? String == "approval.sign.v1"
            if !allowWallet && (sign || step["operation"] as? String == "funding.native.v1") {
                throw WitnessSession.Failure.invalidResult
            }
            if sign {
                var crossed = step
                crossed["requestId"] = "1"
                XCTAssertThrowsError(try transaction.resolve(encode(crossed), using: localnet, approveSigning: true))
            }
            pending = try transaction.resolve(pending, using: localnet, approveSigning: sign)
        }
        throw WitnessSession.Failure.invalidResult
    }

    private func observe(
        _ transaction: DevelopmentTransaction, on localnet: DevelopmentLocalnet, allowWallet: Bool = true
    ) throws -> [String: Any] {
        for _ in 0..<180 {
            let observed = try drive(transaction, on: localnet, from: transaction.send(.observe), allowWallet: allowWallet)
            if let receipt = observed["receipt"] as? [String: Any] { return receipt }
            Thread.sleep(forTimeInterval: 0.5)
        }
        throw WitnessSession.Failure.invalidResult
    }

    private func finalize(_ transaction: DevelopmentTransaction, on localnet: DevelopmentLocalnet) throws -> [String: Any] {
        try drive(transaction, on: localnet, from: transaction.send(.prepare))
        try drive(transaction, on: localnet, from: transaction.send(.submit), submission: .acknowledge)
        let receipt = try observe(transaction, on: localnet)
        XCTAssertEqual(try drive(transaction, on: localnet, from: transaction.send(.commit))["phase"] as? String, "Committed")
        return receipt
    }

    private func seedlessRecoveryHost(_ funded: [String: Any]) throws -> DevelopmentLocalnet {
        var config = funded
        for key in ["parameterCache", "parameterSource", "dustSrsSha256"] {
            config.removeValue(forKey: key)
        }
        return try DevelopmentLocalnet(configuration: encode(config))
    }

    private func developmentSetup(namespace: String) throws -> Data {
        try encode([
            "hostContext": [
                "protocolVersion": 1, "namespace": namespace, "baseRevision": "r0",
                "attemptId": freshAttempt(), "operations": [], "providers": [],
                "commitCapability": "store",
                "capabilities": [["id": "store", "namespace": namespace, "keyPrefix": "fixture/",
                    "operations": ["private_state.stage.v1", "private_state.compare_exchange.v1"]]],
            ] as [String: Any],
            "stages": [],
        ])
    }

    private func freshAttempt() -> String {
        (UUID().uuidString + UUID().uuidString).replacingOccurrences(of: "-", with: "").lowercased()
    }
#endif

    private func assertPrivateClaimRejectsZeroSecret(
        descriptor: Data, configuration: Data, parameters: Data
    ) throws {
        var invalid = try decode(configuration)
        var inputs = try XCTUnwrap(invalid["inputs"] as? [String: Any])
        let secret = try XCTUnwrap(inputs["secret"] as? String)
        XCTAssertNotEqual(secret, "0")
        inputs["secret"] = "0"
        invalid["inputs"] = inputs
        XCTAssertThrowsError(try NativeProof(
            descriptor: descriptor, configuration: try encode(invalid), parameters: parameters
        )) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private func data(fromHex hex: String) throws -> Data {
        let bytes = Array(hex.utf8)
        guard bytes.count.isMultiple(of: 2) else { throw WitnessSession.Failure.invalidResult }
        var decoded = Data()
        decoded.reserveCapacity(bytes.count / 2)
        for index in stride(from: 0, to: bytes.count, by: 2) {
            let pair = String(decoding: bytes[index..<(index + 2)], as: UTF8.self)
            guard let byte = UInt8(pair, radix: 16) else { throw WitnessSession.Failure.invalidResult }
            decoded.append(byte)
        }
        return decoded
    }

    private typealias WitnessTrace = (callbacks: [String], result: String, staleReplyRejected: Bool)

    private func prepareFixture(
        root: URL, attemptID: String, namespace: String = "noctium",
        revision: String = "fixture-r0", ttl: UInt64? = nil, corpusPath: String? = nil,
        traceSink: ((WitnessTrace) -> Void)? = nil
    ) throws -> NativeProof {
        var descriptor = try decode(Data(contentsOf: root.appendingPathComponent("target.json")))
        if let ttl { descriptor["ttl"] = ttl }
        let targetDescriptor = try encode(descriptor)
        let bundle = try XCTUnwrap(descriptor["bundleDirectory"] as? String)
        let control = URL(fileURLWithPath: bundle).appendingPathComponent("witness/entrypoint.control.json")
        let plan = try Data(contentsOf: control)
        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let begin: Data
        if let corpus = corpusPath {
            begin = try Data(contentsOf: URL(fileURLWithPath: corpus))
            let context = try XCTUnwrap(decode(begin)["hostContext"] as? [String: Any])
            XCTAssertEqual(context["attemptId"] as? String, attemptID)
        } else {
            begin = try encode(beginFields(attemptID: attemptID, namespace: namespace, revision: revision))
        }
        let state = Data(#"{"state":{"total":"0"}}"#.utf8)
        var options = descriptor
        options.removeValue(forKey: "bundleDirectory")
        options["proofServiceCapability"] = "host.prover"
        options["maxResponseBytes"] = 1_048_576
        let proofDescriptor = try encode(options)

        XCTAssertThrowsError(try NativeWitness(
            targetDescriptor: targetDescriptor, initialState: state, parameters: parameters,
            plan: plan + Data([10]), begin: begin
        ))
        var wrongBundle = descriptor
        wrongBundle["trustedManifestSha256"] = String(repeating: "0", count: 64)
        XCTAssertThrowsError(try NativeWitness(
            targetDescriptor: encode(wrongBundle), initialState: state, parameters: parameters,
            plan: plan, begin: begin
        ))
        let target = try NativeWitness(
            targetDescriptor: targetDescriptor, initialState: state, parameters: parameters,
            plan: plan, begin: begin
        )
        XCTAssertEqual(try decode(target.targetInfo)["entrypoint"] as? String, "claim")
        XCTAssertThrowsError(try target.prepareProof(descriptor: proofDescriptor)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
        let trace = try complete(target.session, attemptID: attemptID)
        traceSink?(trace)
        let proof = try target.prepareProof(descriptor: proofDescriptor)
        XCTAssertThrowsError(try target.session.advance())
        XCTAssertThrowsError(try target.prepareProof(descriptor: proofDescriptor))
        return proof
    }

    private func beginFields(
        attemptID: String, namespace: String = "noctium", revision: String = "fixture-r0"
    ) throws -> [String: Any] {
        let context = try decode(Data("""
            {
              "protocolVersion":1,"namespace":"\(namespace)","baseRevision":"\(revision)",
              "attemptId":"\(attemptID)",
              "capabilities":[
                {"id":"private","namespace":"\(namespace)","keyPrefix":"cache/",
                 "operations":["private_state.read.v1","private_state.stage.v1","private_state.compare_exchange.v1"]},
                {"id":"lookup","namespace":"\(namespace)","keyPrefix":"lookup/","operations":["noctium.lookup.v1"]}
              ],
              "operations":[
                {"operation":"private_state.read.v1","argumentSchema":{"key":"Key"},"resultSchema":"UIntRange<256>"},
                {"operation":"noctium.lookup.v1","argumentSchema":{"seed":"UIntRange<256>"},"resultSchema":"UIntRange<256>"}
              ],
              "providers":[
                {"input":"cache","operation":"private_state.read.v1","capability":"private","arguments":{"key":"cache/last"}},
                {"input":"lookup","operation":"noctium.lookup.v1","capability":"lookup","arguments":{}}
              ],
              "commitCapability":"private","limits":{"requests":64,"writes":64,"privateBytes":65536}
            }
            """.utf8))
        return ["abiVersion": 1, "inputs": ["expected": "14", "seed": "7"], "hostContext": context]
    }

    @discardableResult
    private func complete(_ session: WitnessSession, attemptID: String) throws -> WitnessTrace {
        var previousReply: Data?
        var staleReplyRejected = false
        var callbacks: [String] = []
        for (index, name) in ["cache", "cache", "lookup", "cache", "lookup"].enumerated() {
            let pending = try session.advance()
            let step = try decode(pending)
            XCTAssertEqual(step["status"] as? String, "need_host")
            let request = try XCTUnwrap(step["request"] as? [String: Any])
            XCTAssertEqual(request["name"] as? String, name)
            callbacks.append(try XCTUnwrap(request["name"] as? String))
            XCTAssertNil(request["invocationWrites"])
            let privateRequestBytes = try session.privateRequest()
            let privateRequest = try decode(privateRequestBytes)
            let writes = try XCTUnwrap(privateRequest["invocationWrites"] as? [String: [String: String]])
            XCTAssertEqual(writes["cache/last"]?["value"], "1")

            var reply = request.filter { ["requestId", "operation", "capability", "schema"].contains($0.key) }
            reply["protocolVersion"] = 2
            reply["attemptId"] = attemptID
            reply["outcome"] = "value"
            reply["value"] = name == "cache" ? "1" : "14"
            if index == 0 {
                let requestID = try XCTUnwrap(reply["requestId"] as? String)
                let mismatchedID = requestID == "999" ? "998" : "999"
                let rejectedReplies: [(String, String, Any)] = [
                    ("protocol version", "protocolVersion", 1),
                    ("mismatched request ID", "requestId", mismatchedID),
                    ("noncanonical request ID", "requestId", "0" + requestID),
                    ("attempt ID", "attemptId", String(repeating: "c", count: 64)),
                    ("operation", "operation", "noctium.other.v1"),
                    ("capability", "capability", "lookup"),
                    ("schema", "schema", "UIntRange<255>"),
                ]
                for (label, field, value) in rejectedReplies {
                    var invalid = reply
                    invalid[field] = value
                    XCTAssertThrowsError(
                        try session.resume(encode(invalid), typed: true), label
                    ) {
                        XCTAssertEqual(
                            $0 as? WitnessSession.Failure, .nativeStatus(4), label
                        )
                    }
                    XCTAssertEqual(try session.advance(), pending, label)
                    XCTAssertEqual(try session.privateRequest(), privateRequestBytes, label)
                }
            }
            if index == 1 {
                let stale = try XCTUnwrap(previousReply)
                do {
                    _ = try session.resume(stale, typed: true)
                    XCTFail("accepted stale replay")
                } catch WitnessSession.Failure.nativeStatus(4) {
                    let retry = try session.advance()
                    let privateRetry = try session.privateRequest()
                    XCTAssertEqual(retry, pending, "stale replay")
                    XCTAssertEqual(privateRetry, privateRequestBytes, "stale replay")
                    staleReplyRejected = retry == pending && privateRetry == privateRequestBytes
                }
            }
            let validReply = try encode(reply)
            _ = try session.resume(validReply, typed: true)
            previousReply = validReply
        }
        let finished = try decode(session.advance())
        XCTAssertEqual(finished["status"] as? String, "completed")
        XCTAssertEqual(finished["result"] as? String, "14")
        return (callbacks, try XCTUnwrap(finished["result"] as? String), staleReplyRejected)
    }

    private func decode(_ bytes: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: bytes) as? [String: Any])
    }

    private func encode(_ value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: value)
    }
}
