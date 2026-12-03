import Foundation
import Noctium
import XCTest

final class WitnessVisibilitySessionTests: XCTestCase {
    func testPrivateBytesSurviveRejectedTypedReply() throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_WITNESS_VISIBILITY_DIR"] else {
            throw XCTSkip("Set NOCTIUM_WITNESS_VISIBILITY_DIR to the fresh WitnessVisibility fixture directory")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let stem = "WitnessVisibility.selectedByte"
        let hostPlan = try object(Data(contentsOf: root.appendingPathComponent("\(stem).host.control.json")))
        let nativePlan = try object(Data(contentsOf: root.appendingPathComponent("\(stem).witness.control.json")))
        XCTAssertEqual(hostPlan["mode"] as? String, "host")
        XCTAssertTrue(hostPlan["binding"] is NSNull)
        XCTAssertEqual(nativePlan["mode"] as? String, "native")
        XCTAssertNotNil(nativePlan["binding"] as? String)
        for key in ["name", "inputs", "witnesses", "functions", "entry"] {
            XCTAssertEqual(try canonical(hostPlan[key]), try canonical(nativePlan[key]), key)
        }

        let witness = try XCTUnwrap((hostPlan["witnesses"] as? [[String: Any]])?.first)
        let operation = try XCTUnwrap(witness["operation"] as? String)
        let capability = try XCTUnwrap(witness["capability"] as? String)
        let name = try XCTUnwrap(witness["name"] as? String)
        let attemptID = String(repeating: "d", count: 64)
        let secret: [String: Any] = ["kind": "bytes", "values": [11, 22, 33, 44]]
        let context: [String: Any] = [
            "protocolVersion": 1, "namespace": "noctium", "baseRevision": "r0",
            "attemptId": attemptID,
            "capabilities": [
                ["id": capability, "namespace": "noctium", "keyPrefix": "lookup/", "operations": [operation]],
                ["id": "commit", "namespace": "noctium", "keyPrefix": "claims/", "operations": ["private_state.compare_exchange.v1"]],
            ],
            "operations": [[
                "operation": operation,
                "argumentSchema": ["amount": "UIntRange<256>", "secret": "Bytes<4>"],
                "resultSchema": "Bytes<4>",
            ]],
            "providers": [["input": name, "operation": operation, "capability": capability, "arguments": [:]]],
            "commitCapability": "commit",
        ]
        let begin = try encode([
            "abiVersion": 1,
            "plan": hostPlan,
            "inputs": ["amount": "9", "secret": secret],
            "hostContext": context,
        ])
        let session = try WitnessSession(begin: begin)
        let pendingBytes = try session.advance()
        let pending = try object(pendingBytes)
        XCTAssertEqual(Set(pending.keys), ["abiVersion", "status", "request"])
        XCTAssertEqual(pending["abiVersion"] as? Int, 1)
        XCTAssertEqual(pending["status"] as? String, "need_host")
        let request = try XCTUnwrap(pending["request"] as? [String: Any])
        XCTAssertEqual(Set(request.keys), [
            "protocolVersion", "requestId", "attemptId", "name", "operation", "capability", "schema", "arguments",
        ])
        XCTAssertEqual(request["protocolVersion"] as? Int, 2)
        let requestID = try XCTUnwrap(request["requestId"] as? String)
        XCTAssertFalse(requestID.isEmpty)
        XCTAssertEqual(request["attemptId"] as? String, attemptID)
        XCTAssertEqual(request["name"] as? String, name)
        XCTAssertEqual(request["operation"] as? String, operation)
        XCTAssertEqual(request["capability"] as? String, capability)
        XCTAssertEqual(request["schema"] as? String, "Bytes<4>")
        XCTAssertEqual(try canonical(request["arguments"]), try canonical([
            ["name": "amount", "type": "UIntRange<256>"],
            ["name": "secret", "type": "Bytes<4>"],
        ]))

        let privateBytes = try session.privateRequest()
        let privateRequest = try object(privateBytes)
        XCTAssertEqual(privateRequest["requestId"] as? String, requestID)
        let arguments = try XCTUnwrap(privateRequest["arguments"] as? [String: Any])
        XCTAssertEqual(Set(arguments.keys), ["amount", "secret"])
        XCTAssertEqual(arguments["amount"] as? String, "9")
        XCTAssertEqual(try canonical(arguments["secret"]), try canonical(secret))

        var response = request.filter { ["requestId", "operation", "capability", "schema"].contains($0.key) }
        response["protocolVersion"] = 2
        response["attemptId"] = attemptID
        response["outcome"] = "value"
        response["value"] = ["kind": "bytes", "values": [55, 66, 77]]
        XCTAssertThrowsError(try session.resume(encode(response), typed: true)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(4))
        }
        XCTAssertEqual(try session.advance(), pendingBytes)
        XCTAssertEqual(try session.privateRequest(), privateBytes)

        response["value"] = ["kind": "bytes", "values": [55, 66, 77, 88]]
        _ = try session.resume(encode(response), typed: true)
        let completed = try object(session.advance())
        XCTAssertEqual(Set(completed.keys), ["abiVersion", "status", "result"])
        XCTAssertEqual(completed["abiVersion"] as? Int, 1)
        XCTAssertEqual(completed["status"] as? String, "completed")
        XCTAssertEqual(completed["result"] as? String, "77")
    }

    private func object(_ bytes: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: bytes) as? [String: Any])
    }

    private func encode(_ value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: value, options: [.sortedKeys])
    }

    private func canonical(_ value: Any?) throws -> Data {
        try JSONSerialization.data(withJSONObject: try XCTUnwrap(value), options: [.fragmentsAllowed, .sortedKeys])
    }
}
