import CNoctium
import Foundation
@testable import Noctium
import XCTest

// The recovery replays copy this file into the test target of a package they built. package.sh never ships it.

extension DevelopmentTransaction {
    /// Broadcasts through the development submit service, then reports its reply as lost.
    func discardSubmitReply(_ pending: Data, using localnet: DevelopmentLocalnet) throws -> Data {
        try respond(to: pending) { operation, request, reply in
            guard operation == "chain.submit.v1" else { throw WitnessSession.Failure.invalidResult }
            var discarded: UInt64 = 0
            try WitnessSession.check(noctium_localnet_resolve(localnet.handle, request, 0, nil, 0, &discarded))
            try WitnessSession.check(noctium_client_service_free(discarded))
            return noctium_client_service_failure(request, reply)
        }
    }
}

extension WitnessSessionTests {
    func testDevelopmentTransactionRecoversLostSubmitReply() throws {
        var dispatches = 0
        let recovery = try recoverTypedPrivateCommit(expecting: "Uncertain", onDeployment: { deploy, initial, localnet in
            XCTAssertThrowsError(try deploy.discardSubmitReply(initial, using: localnet)) { error in
                XCTAssertEqual(error as? WitnessSession.Failure, .invalidResult)
            }
            XCTAssertTrue(try deploy.advance() == initial)
        }, submitCall: { call, pending, localnet in
            let reply = try call.discardSubmitReply(pending, using: localnet)
            dispatches += 1
            return reply
        })
        var report = recovery.report
        report["callSubmitDispatches"] = dispatches
        report["submitReplyDiscarded"] = dispatches == 1
        report["submittedPhase"] = recovery.submitted["phase"]
        report["restoredPhase"] = recovery.restored["phase"]
        report["restoredDurable"] = recovery.restored["durableAcknowledged"]
        print("NOCTIUM_SWIFT_RECEIPTS \(String(decoding: try encode(report), as: UTF8.self))")
    }

    #if os(macOS)
    func testOriginalPrivateClaimRecoversLostSubmitReply() throws {
        var report = try runOriginalPrivateClaimLocalnet(requiring: { configuration in
            guard configuration["endpoint"] as? String == "http://127.0.0.1:39944",
                  configuration["parameterSource"] as? String == "http://127.0.0.1:39944" else {
                throw WitnessSession.Failure.invalidResult
            }
        }, complete: recoverLostClaim)
        report["recovery"] = ["boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                              "recoveredSameTransaction": true, "seedless": true] as [String: Any]
        print("NOCTIUM_SWIFT_PRIVATE_CLAIM_LOST_SUBMIT \(String(decoding: try encode(report), as: UTF8.self))")
    }

    private func recoverLostClaim(
        _ call: DevelopmentTransaction, on host: ClaimHost, deployment: [String: Any]
    ) throws -> ([String: Any], Data) {
        let ready = try decode(call.advance())
        guard ready["status"] as? String == "ready", ready["entrypoint"] as? String == "claim",
              let address = ready["contractAddress"] as? String,
              address == deployment["contractAddress"] as? String else {
            throw WitnessSession.Failure.invalidResult
        }
        let prepared = try drive(call, on: XCTUnwrap(host.localnet), from: call.send(.prepare))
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
        let uncertain = try drive(
            call, on: XCTUnwrap(host.localnet), from: call.send(.submit), allowWallet: false
        ) { call, pending, localnet in
            let reply = try call.discardSubmitReply(pending, using: localnet)
            dispatches += 1
            return reply
        }
        guard dispatches == 1 else { throw WitnessSession.Failure.invalidResult }
        try requireUncertainClaim(uncertain, transactionID: transactionID, attemptID: attemptID, address: address)
        try call.close()
        host.localnet = nil

        let recoveryHost = try seedlessRecoveryHost(host.configuration)
        let recovered = try DevelopmentTransaction.recover(
            descriptor: host.descriptor, context: context, expectedTransactionId: transactionID
        )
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
        let receipt = try observe(recovered, on: recoveryHost, allowWallet: false)
        let state = try recovered.finalizedState()
        guard receipt["transactionId"] as? String == transactionID,
              receipt["contractAddress"] as? String == address,
              try recovered.sealedTransaction() == sealed else { throw WitnessSession.Failure.invalidResult }
        try requireClaimState(state, receipt: receipt, deployment: deployment)
        let committed = try drive(recovered, on: recoveryHost, from: recovered.send(.commit), allowWallet: false)
        guard committed["phase"] as? String == "Committed", committed["durableAcknowledged"] as? Bool == true,
              committed["transactionId"] as? String == transactionID else { throw WitnessSession.Failure.invalidResult }
        try recovered.close()
        return (receipt, state)
    }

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
}
