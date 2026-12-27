import Dispatch
import Foundation
import Noctium
import XCTest
import CryptoKit

enum ChainParameters {
    enum Field: Int { case feePrice = 651, bridgeMinimum = 774 }

    static func fromFile() throws -> Data {
        let path = try XCTUnwrap(
            ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_CHAIN_PARAMETERS"],
            "Set NOCTIUM_SWIFT_CHAIN_PARAMETERS to a file with the chain's ledger parameters"
        )
        return try Data(contentsOf: URL(fileURLWithPath: path))
    }

    static func changing(_ field: Field, in current: Data) throws -> Data {
        guard current.count == 791 else { throw WitnessSession.Failure.invalidResult }
        var changed = [UInt8](current)
        changed[field.rawValue] &+= 1
        return Data(changed)
    }

    static func malformed(_ valid: Data) -> [Data] {
        [Data(), Data("{}".utf8), valid.dropLast(), valid + Data([0]), Data(count: 1_048_577)]
    }
}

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
            root: root, attemptID: String(repeating: "d", count: 64),
            chainParameters: ChainParameters.fromFile(), corpusPath: corpus,
            traceSink: { captured = $0 }
        )
        let trace = try XCTUnwrap(captured)
        XCTAssertTrue(trace.staleReplyRejected)
        let started = DispatchTime.now().uptimeNanoseconds
        let reply = try proof.proveLocally()
        let proveLocallySeconds = Double(DispatchTime.now().uptimeNanoseconds - started) / 1e9
        let intent = try decode(reply)
        XCTAssertEqual(intent["status"] as? String, "proved")
        XCTAssertEqual(intent["funded"] as? Bool, false)
        XCTAssertEqual(intent["submitted"] as? Bool, false)
        XCTAssertFalse(try XCTUnwrap(intent["publicIntentHex"] as? String).isEmpty)
        if corpus != nil {
            let report = try encode([
                "callbacks": trace.callbacks, "result": trace.result, "intent": intent,
                "staleReplyRejected": trace.staleReplyRejected,
                "crossedReplyRejected": trace.crossedReplyRejected,
                "wrongArtifactRejected": trace.wrongArtifactRejected,
                "proveLocallySeconds": proveLocallySeconds,
            ])
            print("NOCTIUM_SWIFT_STATEMENT \(String(decoding: report, as: UTF8.self))")
        }
    }

    private enum ClaimBundleRole: String {
        case fixture
        case deployment

        static func accepts(_ name: String?, digest: String) -> Bool {
            guard let name, let role = Self(rawValue: name) else { return false }
            return digest == role.manifest
        }

        var manifest: String {
            switch self {
            case .fixture: return "cb0cff22d0bda4f41147f71c46e05f974c8a99c35bbeba2b43361d80afd0625c"
            case .deployment: return "7096ae13c13bb3a98a49edc7c458b21ec86283a691321dd4a32c6f8d513327f5"
            }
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
        XCTAssertEqual(target["profile"] as? String, "midnight-ledger-10-zkir-4.0.0-rc.2")
        XCTAssertEqual(target["k"] as? Int, 9)
        XCTAssertEqual(
            target["proofParametersSha256"] as? String,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"
        )
        XCTAssertEqual(target["trustedManifestSha256"] as? String, manifestDigest)
        let roleName = ProcessInfo.processInfo.environment["NOCTIUM_CLAIM_BUNDLE_ROLE"]
        guard ClaimBundleRole.accepts(roleName, digest: manifestDigest) else {
            throw WitnessSession.Failure.invalidResult
        }

        let schemaBytes = try Data(contentsOf: bundle.appendingPathComponent("schema/noctium.json"))
        let schema = try decode(schemaBytes)
        let targetProfile = try XCTUnwrap(schema["targetProfile"] as? [String: Any])
        XCTAssertEqual(targetProfile["name"] as? String, "midnight-ledger-10-zkir-4.0.0-rc.2")
        let contracts = try XCTUnwrap(schema["contracts"] as? [[String: Any]])
        let contract = try XCTUnwrap(contracts.first { $0["name"] as? String == "PrivateClaim" })
        let entrypoints = try XCTUnwrap(contract["entrypoints"] as? [[String: Any]])
        XCTAssertTrue(entrypoints.contains { $0["name"] as? String == "claim" })

        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let parameterDigest = SHA256.hash(data: parameters).map { String(format: "%02x", $0) }.joined()
        XCTAssertEqual(parameterDigest, target["proofParametersSha256"] as? String)
        let configuration = try Data(contentsOf: root.appendingPathComponent("synthetic-claim.json"))
        var descriptor = target
        descriptor["bundleDirectory"] = try realPath(bundle)
        descriptor["proofServiceCapability"] = "host.prover"
        descriptor["maxResponseBytes"] = 1_048_576
        let proofDescriptor = try encode(descriptor)
        let chainParameters = try ChainParameters.fromFile()

        for malformed in ChainParameters.malformed(chainParameters) {
            XCTAssertThrowsError(try NativeProof(
                descriptor: proofDescriptor, configuration: configuration,
                chainParameters: malformed, parameters: parameters
            )) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(8))
            }
        }
        try assertPrivateClaimRejectsZeroSecret(
            descriptor: proofDescriptor, configuration: configuration,
            chainParameters: chainParameters, parameters: parameters
        )

        let proof = try NativeProof(
            descriptor: proofDescriptor, configuration: configuration,
            chainParameters: chainParameters, parameters: parameters
        )
        let outcome = try decode(proof.proveLocally())
        XCTAssertEqual(outcome["status"] as? String, "proved")
        XCTAssertEqual(outcome["profile"] as? String, "midnight-ledger-10-zkir-4.0.0-rc.2")
        XCTAssertEqual(outcome["funded"] as? Bool, false)
        XCTAssertEqual(outcome["submitted"] as? Bool, false)
        let publicIntentHex = try XCTUnwrap(outcome["publicIntentHex"] as? String)
        XCTAssertFalse(publicIntentHex.isEmpty)
        let publicIntent = try data(fromHex: publicIntentHex)
        let publicIntentDigest = SHA256.hash(data: publicIntent).map { String(format: "%02x", $0) }.joined()
        XCTAssertEqual(outcome["publicIntentSha256"] as? String, publicIntentDigest)

        let report = try encode([
            "status": "proved", "proofVerified": true, "operation": "PrivateClaim.claim",
            "profile": "midnight-ledger-10-zkir-4.0.0-rc.2", "k": 9,
            "manifestSha256": manifestDigest, "proofParametersSha256": parameterDigest,
            "publicIntentSha256": publicIntentDigest, "wrongSecretRejected": true,
            "funded": false, "submitted": false, "transactionSubmitted": false,
        ])
        print("NOCTIUM_SWIFT_PRIVATE_CLAIM_PROOF_ONLY \(String(decoding: report, as: UTF8.self))")
    }

#if NOCTIUM_LOCALNET
    func testOriginalPrivateClaimLocalnet() throws {
        let report = try runOriginalPrivateClaimLocalnet { call, host, deployment in
            let localnet = try XCTUnwrap(host.localnet)
            let receipt = try finalize(call, on: localnet)
            let state = try call.finalizedState()
            try requireClaimState(state, receipt: receipt, deployment: deployment)
            try call.close()
            return (receipt, state)
        }
        print("NOCTIUM_SWIFT_PRIVATE_CLAIM \(String(decoding: try encode(report), as: UTF8.self))")
    }

    /// Holds the only reference to the funded adapter, so a test can close it before recovery.
    final class ClaimHost {
        let configuration: [String: Any]
        let descriptor: Data
        var localnet: DevelopmentLocalnet?

        init(configuration: [String: Any], descriptor: Data, localnet: DevelopmentLocalnet) {
            self.configuration = configuration
            self.descriptor = descriptor
            self.localnet = localnet
        }
    }

    /// Deploys and proves the original claim, then lets `complete` submit it and return its receipt and state.
    func runOriginalPrivateClaimLocalnet(
        requiring check: ([String: Any]) throws -> Void = { _ in },
        complete: (DevelopmentTransaction, ClaimHost, [String: Any]) throws -> ([String: Any], Data)
    ) throws -> [String: Any] {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_PRIVATE_CLAIM_FIXTURE for the original private claim")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let id = freshAttempt()
        let namespace = "swift-claim-\(id.prefix(16))"
        var localnetConfig = try decode(Data(contentsOf: root.appendingPathComponent("localnet.json")))
        localnetConfig["journalDirectory"] = root.appendingPathComponent("journal-\(id)").path
        try check(localnetConfig)
        let descriptor = try Data(contentsOf: root.appendingPathComponent("client.json"))
        clientPolicy = try decode(descriptor)["policy"] as? [String: Any]
        let host = try ClaimHost(configuration: localnetConfig, descriptor: descriptor, localnet: DevelopmentLocalnet(
            configuration: encode(localnetConfig), developmentSeed: Data(repeating: 0, count: 31) + Data([1])
        ))
        let context = try decode(XCTUnwrap(host.localnet).context())
        let blockTime = try XCTUnwrap(context["blockTime"] as? String)
        var options = try decode(Data(contentsOf: root.appendingPathComponent("proof.json")))
        options["ttl"] = try XCTUnwrap(UInt64(blockTime)) + 1800
        let proofDescriptor = try encode(options)
        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let configuration = try Data(contentsOf: root.appendingPathComponent("runtime-config.json"))
        let chainParameters = try currentChainParameters(XCTUnwrap(host.localnet))
        try assertPrivateClaimRejectsZeroSecret(
            descriptor: proofDescriptor, configuration: configuration,
            chainParameters: chainParameters, parameters: parameters
        )
        let proof = try NativeProof(
            descriptor: proofDescriptor, configuration: configuration,
            chainParameters: chainParameters, parameters: parameters
        )
        provedIntents = try decode(proof.proveLocally())
        XCTAssertEqual(provedIntents["status"] as? String, "proved")
        let deployment = try proof.startDevelopmentDeployment(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-deploy")
        )
        let deployReceipt = try finalize(deployment, on: XCTUnwrap(host.localnet))
        XCTAssertEqual(deployReceipt["event"] as? String, "Deploy")
        try deployment.close()

        let call = try proof.startDevelopmentCall(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-call")
        )
        let (callReceipt, state) = try complete(call, host, deployReceipt)
        let stateFile = "\(namespace).state"
        try state.write(to: root.appendingPathComponent(stateFile), options: .withoutOverwriting)
        return ["deployment": deployReceipt, "call": callReceipt, "stateFile": stateFile]
    }

    func requireClaimState(_ state: Data, receipt: [String: Any], deployment: [String: Any]) throws {
        let digest = SHA256.hash(data: state).map { String(format: "%02x", $0) }.joined()
        guard receipt["event"] as? String == "Call",
              let address = receipt["contractAddress"] as? String, address == deployment["contractAddress"] as? String,
              state.count == 1_878, receipt["contractStateBytes"] as? Int == state.count,
              digest == "843a8cbaa90dfd3a5846586091e068e8b2c293622b6eb693a360c9691a2950a3",
              receipt["contractStateSha256"] as? String == digest else { throw WitnessSession.Failure.invalidResult }
    }

    func testDevelopmentTransactionRecoversTypedPrivateCommit() throws {
        let recovery = try recoverTypedPrivateCommit()
        print("NOCTIUM_SWIFT_RECEIPTS \(String(decoding: try encode(recovery.report), as: UTF8.self))")
    }

    /// Answers the one broadcast request that a submit makes.
    typealias SubmitService = (DevelopmentTransaction, Data, DevelopmentLocalnet) throws -> Data

    typealias SubmitCheck = (DevelopmentTransaction, Data, DevelopmentLocalnet) throws -> Void

    static func submit(
        _ transaction: DevelopmentTransaction, _ pending: Data, _ localnet: DevelopmentLocalnet
    ) throws -> Data {
        try transaction.resolve(pending, using: localnet)
    }

    /// Submits the call through `submitCall`, then recovers and commits it from the journal.
    /// `onDeployment` sees the deployment's first pending request before it is answered.
    func recoverTypedPrivateCommit(
        expecting phase: String = "Submitted",
        onDeployment: SubmitCheck = { _, _, _ in },
        submitCall: @escaping SubmitService = WitnessSessionTests.submit
    ) throws -> (report: [String: Any], submitted: [String: Any], restored: [String: Any]) {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_SWIFT_LOCALNET_FIXTURE"] else {
            throw XCTSkip("Set NOCTIUM_SWIFT_LOCALNET_FIXTURE for an isolated development run")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        var config = try decode(Data(contentsOf: root.appendingPathComponent("localnet.json")))
        let descriptor = try Data(contentsOf: root.appendingPathComponent("client.json"))
        clientPolicy = try decode(descriptor)["policy"] as? [String: Any]
        let attemptID = freshAttempt()
        let namespace = "swift-witness-\(attemptID.prefix(16))"
        config["journalDirectory"] = root.appendingPathComponent("journal-\(attemptID)").path
        let localnet = try DevelopmentLocalnet(
            configuration: encode(config), developmentSeed: Data(repeating: 0, count: 31) + Data([1])
        )
        let chain = try decode(localnet.context())
        let chainTime = try XCTUnwrap(UInt64(try XCTUnwrap(chain["blockTime"] as? String)))
        let current = try currentChainParameters(localnet)
        for (field, expected) in [
            (ChainParameters.Field.bridgeMinimum, DevelopmentTransaction.Refusal.chainParametersChanged),
            (.feePrice, .staleState),
        ] {
            let refusal = try refusalOfUndeployedCall(
                provedWith: ChainParameters.changing(field, in: current), root: root, descriptor: descriptor,
                ttl: chainTime + 1800, on: localnet
            )
            XCTAssertEqual(refusal, expected)
        }
        var captured: WitnessTrace?
        let proof = try prepareFixture(
            root: root, attemptID: attemptID, namespace: namespace, revision: "r0", ttl: chainTime + 1800,
            chainParameters: current, traceSink: { captured = $0 }
        )
        let trace = try XCTUnwrap(captured)
        XCTAssertTrue(trace.staleReplyRejected)
        provedIntents = try decode(proof.proveLocally())
        XCTAssertEqual(provedIntents["status"] as? String, "proved")

        let deploy = try proof.startDevelopmentDeployment(
            descriptor: descriptor, setup: developmentSetup(namespace: "\(namespace)-deployment")
        )
        let initial = try deploy.send(.prepare)
        XCTAssertThrowsError(try deploy.close())
        try onDeployment(deploy, initial, localnet)
        try drive(deploy, on: localnet, from: initial)
        try drive(deploy, on: localnet, from: deploy.send(.submit), submit: Self.submit)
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
        let submitted = try drive(call, on: localnet, from: call.send(.submit)) {
            callSubmitDispatches += 1
            return try submitCall($0, $1, $2)
        }
        XCTAssertEqual(callSubmitDispatches, 1)
        XCTAssertEqual(submitted["phase"] as? String, phase)
        XCTAssertEqual(submitted["durableAcknowledged"] as? Bool, true)
        let transactionID = try XCTUnwrap(submitted["transactionId"] as? String)
        XCTAssertTrue(try localnet.privateValue(namespace: namespace, key: "cache/last") == Data("null".utf8))
        try call.close()

        let recoveryHost = try seedlessRecoveryHost(config)
        let resumed = try DevelopmentTransaction.recover(
            descriptor: descriptor, context: recovery, expectedTransactionId: transactionID
        )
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
        XCTAssertEqual(digest, "30b870e204dfb45f07d75d9d95f61944ee7339ccbbbeacc44224f905c8dd89ac")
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
        let report: [String: Any] = [
            "deployment": deploymentReceipt, "call": callReceipt,
            "callbacks": trace.callbacks, "staleReplyRejected": trace.staleReplyRejected,
            "recoveredTransactionId": transactionID, "sameTransactionBytes": sameBytes,
            "privateAcknowledged": try XCTUnwrap(committed["privateAcknowledged"] as? Bool),
            "sourcePrivateValueMatched": matched,
        ]
        return (report, submitted, restored)
    }

    private func currentChainParameters(_ localnet: DevelopmentLocalnet) throws -> Data {
        try data(fromHex: XCTUnwrap(decode(localnet.context())["chainParameters"] as? String))
    }

    private func refusalOfUndeployedCall(
        provedWith chainParameters: Data, root: URL, descriptor: Data, ttl: UInt64, on localnet: DevelopmentLocalnet
    ) throws -> DevelopmentTransaction.Refusal? {
        let attemptID = freshAttempt()
        let proof = try prepareFixture(
            root: root, attemptID: attemptID, namespace: "swift-refused-\(attemptID.prefix(16))", revision: "r0",
            ttl: ttl, chainParameters: chainParameters
        )
        provedIntents = try decode(proof.proveLocally())
        XCTAssertEqual(provedIntents["status"] as? String, "proved")
        let call = try proof.startDevelopmentCall(descriptor: descriptor)
        let snapshot = try call.send(.prepare)
        XCTAssertEqual(try decode(snapshot)["operation"] as? String, "chain.snapshot.v1")
        let ended = try call.resolve(snapshot, using: localnet)
        let refusal = try DevelopmentTransaction.Refusal(step: ended)
        try call.close()
        return refusal
    }

    private var provedIntents: [String: Any] = [:]
    private var clientPolicy: [String: Any]?

    @discardableResult
    func drive(
        _ transaction: DevelopmentTransaction, on localnet: DevelopmentLocalnet, from initial: Data,
        allowWallet: Bool = true, submit: SubmitService? = nil
    ) throws -> [String: Any] {
        var pending = initial
        var expectedSubmit = submit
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
                guard let submit = expectedSubmit else { throw WitnessSession.Failure.invalidResult }
                expectedSubmit = nil
                pending = try submit(transaction, pending, localnet)
                continue
            }
            let approval = try approval(for: transaction, pending: pending)
            if let approval {
                guard allowWallet else { throw WitnessSession.Failure.invalidResult }
                var crossed = step
                crossed["requestId"] = approval.requestId + "0"
                XCTAssertThrowsError(try transaction.resolve(encode(crossed), using: localnet, approving: approval))
            }
            pending = try transaction.resolve(pending, using: localnet, approving: approval)
        }
        throw WitnessSession.Failure.invalidResult
    }

    /// Approves the action this test started, within the policy of its client descriptor.
    private func approval(for transaction: DevelopmentTransaction, pending: Data) throws -> ApprovalRequest? {
        let step = try decode(pending)
        guard ["funding.native.v1", "approval.sign.v1"].contains(step["operation"] as? String) else { return nil }
        let policy = try XCTUnwrap(clientPolicy)
        let event = try XCTUnwrap(ApprovalSubject.Event(rawValue: step["event"] as? String ?? ""))
        let subject = ApprovalSubject(
            profile: try XCTUnwrap(policy["profile"] as? String),
            attemptId: try XCTUnwrap(step["attemptId"] as? String),
            contractAddress: try XCTUnwrap(step["contractAddress"] as? String),
            event: event, entrypoint: event == .call ? "claim" : nil,
            networkId: try XCTUnwrap(policy["networkId"] as? String),
            maxDust: try XCTUnwrap(policy["maxDust"] as? String),
            intentSha256: try XCTUnwrap(provedIntents[event == .call ? "intentSha256" : "deploymentIntentSha256"] as? String)
        )
        let request = try transaction.approvalRequest(pending, expecting: subject)
        return try XCTUnwrap(request)
    }

    func observe(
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
        try drive(transaction, on: localnet, from: transaction.send(.submit), submit: Self.submit)
        let receipt = try observe(transaction, on: localnet)
        XCTAssertEqual(try drive(transaction, on: localnet, from: transaction.send(.commit))["phase"] as? String, "Committed")
        return receipt
    }

    func seedlessRecoveryHost(_ funded: [String: Any]) throws -> DevelopmentLocalnet {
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
        descriptor: Data, configuration: Data, chainParameters: Data, parameters: Data
    ) throws {
        var invalid = try decode(configuration)
        var inputs = try XCTUnwrap(invalid["inputs"] as? [String: Any])
        let secret = try XCTUnwrap(inputs["secret"] as? String)
        XCTAssertNotEqual(secret, "0")
        inputs["secret"] = "0"
        invalid["inputs"] = inputs
        XCTAssertThrowsError(try NativeProof(
            descriptor: descriptor, configuration: try encode(invalid),
            chainParameters: chainParameters, parameters: parameters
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

    private struct WitnessTrace {
        var callbacks: [String] = []
        var result = ""
        var staleReplyRejected = false
        var crossedReplyRejected = false
        var wrongArtifactRejected = false
    }

    private func prepareFixture(
        root: URL, attemptID: String, namespace: String = "noctium",
        revision: String = "fixture-r0", ttl: UInt64? = nil, chainParameters: Data, corpusPath: String? = nil,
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
        let state = Data(#"{"state":{}}"#.utf8)
        var options = descriptor
        options.removeValue(forKey: "bundleDirectory")
        options["proofServiceCapability"] = "host.prover"
        options["maxResponseBytes"] = 1_048_576
        let proofDescriptor = try encode(options)

        let changedPlan = isRefused(try NativeWitness(
            targetDescriptor: targetDescriptor, initialState: state,
            chainParameters: chainParameters, parameters: parameters,
            plan: plan + Data([10]), begin: begin
        ))
        var wrongBundle = descriptor
        wrongBundle["trustedManifestSha256"] = String(repeating: "0", count: 64)
        let untrustedBundle = isRefused(try NativeWitness(
            targetDescriptor: encode(wrongBundle), initialState: state,
            chainParameters: chainParameters, parameters: parameters,
            plan: plan, begin: begin
        ))
        XCTAssertTrue(changedPlan && untrustedBundle)
        try assertLinkedBundleIsRefused(bundle) { path in
            var linked = descriptor
            linked["bundleDirectory"] = path
            _ = try NativeWitness(
                targetDescriptor: encode(linked), initialState: state,
                chainParameters: chainParameters, parameters: parameters,
                plan: plan, begin: begin
            )
        }
        for malformed in ChainParameters.malformed(chainParameters) {
            XCTAssertThrowsError(try NativeWitness(
                targetDescriptor: targetDescriptor, initialState: state,
                chainParameters: malformed, parameters: parameters,
                plan: plan, begin: begin
            )) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(8))
            }
        }
        let target = try NativeWitness(
            targetDescriptor: targetDescriptor, initialState: state,
            chainParameters: chainParameters, parameters: parameters,
            plan: plan, begin: begin
        )
        XCTAssertEqual(try decode(target.targetInfo)["entrypoint"] as? String, "claim")
        XCTAssertThrowsError(try target.prepareProof(descriptor: proofDescriptor)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(3))
        }
        var trace = try complete(target.session, attemptID: attemptID)
        trace.wrongArtifactRejected = changedPlan && untrustedBundle
        traceSink?(trace)
        let proof = try target.prepareProof(descriptor: proofDescriptor)
        XCTAssertThrowsError(try target.session.advance())
        XCTAssertThrowsError(try target.prepareProof(descriptor: proofDescriptor))
        return proof
    }

    private func realPath(_ url: URL) throws -> String {
        let path = try XCTUnwrap(realpath(url.path, nil))
        defer { free(path) }
        return String(cString: path)
    }

    private func assertLinkedBundleIsRefused(_ bundle: String, open: (String) throws -> Void) throws {
        let directory = FileManager.default.temporaryDirectory.appendingPathComponent(UUID().uuidString)
        try FileManager.default.createDirectory(at: directory, withIntermediateDirectories: false)
        addTeardownBlock { try FileManager.default.removeItem(at: directory) }
        let root = URL(fileURLWithPath: try realPath(directory))
        let target = URL(fileURLWithPath: bundle)
        let linkedBundle = root.appendingPathComponent("bundle")
        let linkedParent = root.appendingPathComponent("parent")
        try FileManager.default.createSymbolicLink(at: linkedBundle, withDestinationURL: target)
        try FileManager.default.createSymbolicLink(
            at: linkedParent, withDestinationURL: target.deletingLastPathComponent()
        )
        for path in [linkedBundle, linkedParent.appendingPathComponent(target.lastPathComponent)] {
            XCTAssertThrowsError(try open(path.path)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .bundle(status: 1, reason: "unsafe_path"))
            }
            XCTAssertNoThrow(try open(realPath(path)))
        }
    }

    private func isRefused<T>(_ operation: @autoclosure () throws -> T) -> Bool {
        do { _ = try operation() } catch { return error is WitnessSession.Failure }
        return false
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
        var trace = WitnessTrace()
        for (index, name) in ["cache", "cache", "lookup", "cache", "lookup"].enumerated() {
            let pending = try session.advance()
            let step = try decode(pending)
            XCTAssertEqual(step["status"] as? String, "need_host")
            let request = try XCTUnwrap(step["request"] as? [String: Any])
            XCTAssertEqual(request["name"] as? String, name)
            trace.callbacks.append(try XCTUnwrap(request["name"] as? String))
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
                var crossed = reply
                crossed["attemptId"] = String(repeating: "c", count: 64)
                trace.crossedReplyRejected = try isRefused(session.resume(encode(crossed), typed: true))
                    && session.advance() == pending && session.privateRequest() == privateRequestBytes
                XCTAssertTrue(trace.crossedReplyRejected)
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
                    trace.staleReplyRejected = retry == pending && privateRetry == privateRequestBytes
                }
            }
            let validReply = try encode(reply)
            _ = try session.resume(validReply, typed: true)
            previousReply = validReply
        }
        let finished = try decode(session.advance())
        XCTAssertEqual(finished["status"] as? String, "completed")
        XCTAssertEqual(finished["result"] as? String, "14")
        trace.result = try XCTUnwrap(finished["result"] as? String)
        return trace
    }

    func decode(_ bytes: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: bytes) as? [String: Any])
    }

    func encode(_ value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: value)
    }
}
