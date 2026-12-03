import CryptoKit
import Foundation
import Noctium
import XCTest

final class SelectedRecordAssertionTests: XCTestCase {
    private let controlDigest = "203939d3f4fc4a7397dd69449bf5f1aeaa75d5f4b2910d69debbd5cb0ff70380"

    func testSelectedRecordAssertionThroughPackagedWitnessSession() throws {
        let fixture = try XCTUnwrap(Bundle.module.resourceURL?
            .appendingPathComponent("Fixtures/SelectedRecordAssertion/compareHost.control.json"))
        let controlBytes = try Data(contentsOf: fixture)
        XCTAssertEqual(SHA256.hash(data: controlBytes).map { String(format: "%02x", $0) }.joined(), controlDigest)
        let plan = try decode(controlBytes)
        let witnesses = try XCTUnwrap(plan["witnesses"] as? [[String: Any]]).map(HostWitness.init)
        XCTAssertEqual(witnesses.map(\.name), [
            "SelectedRecordAssertion.markLeft", "SelectedRecordAssertion.markRight",
        ])

        let attemptID = String(repeating: "a", count: 64)
        for (choice, first, second, selected, value) in [
            (true, true, false, "SelectedRecordAssertion.markLeft", "7"),
            (false, false, true, "SelectedRecordAssertion.markRight", "9"),
        ] {
            let session = try begin(
                plan: plan, witnesses: witnesses, attemptID: attemptID,
                choice: choice, first: first, second: second
            )
            let pending = try decode(session.advance())
            XCTAssertEqual(pending["status"] as? String, "need_host")
            let request = try XCTUnwrap(pending["request"] as? [String: Any])
            XCTAssertEqual(request["name"] as? String, selected)
            XCTAssertNil(pending["result"])

            var reply = request.filter { ["requestId", "operation", "capability", "schema"].contains($0.key) }
            reply["protocolVersion"] = 2
            reply["attemptId"] = attemptID
            reply["outcome"] = "value"
            reply["value"] = value
            _ = try session.resume(encode(reply), typed: true)
            let completed = try decode(session.advance())
            XCTAssertEqual(completed["status"] as? String, "completed")
            XCTAssertEqual(completed["result"] as? String, value)
            XCTAssertNil(completed["request"])
        }

        for (choice, first, second, message) in [
            (true, false, true, "left record denied"),
            (false, true, false, "right record denied"),
        ] {
            let session = try begin(
                plan: plan, witnesses: witnesses, attemptID: attemptID,
                choice: choice, first: first, second: second
            )
            let failed = try decode(session.advance())
            XCTAssertEqual(failed["status"] as? String, "failed")
            let error = try XCTUnwrap(failed["error"] as? [String: Any])
            XCTAssertEqual(error["message"] as? String, message)
            XCTAssertNil(failed["request"])
            XCTAssertNil(failed["result"])
            XCTAssertThrowsError(try session.privateRequest())
        }
    }

    private func begin(
        plan: [String: Any], witnesses: [HostWitness], attemptID: String,
        choice: Bool, first: Bool, second: Bool
    ) throws -> WitnessSession {
        let capabilities = witnesses.map { witness in
            ["id": witness.capability, "namespace": "noctium", "keyPrefix": "noctium/",
             "operations": [witness.operation]] as [String: Any]
        }
        let operations = witnesses.map { witness in
            ["operation": witness.operation, "argumentSchema": [:],
             "resultSchema": witness.resultType] as [String: Any]
        }
        let providers = witnesses.map { witness in
            ["input": witness.name, "operation": witness.operation,
             "capability": witness.capability, "arguments": [:]] as [String: Any]
        }
        let hostContext: [String: Any] = [
            "protocolVersion": 1, "namespace": "noctium", "baseRevision": "r0",
            "attemptId": attemptID,
            "capabilities": capabilities + [[
                "id": "commit", "namespace": "noctium", "keyPrefix": "noctium/",
                "operations": ["private_state.compare_exchange.v1"],
            ]],
            "operations": operations, "providers": providers, "commitCapability": "commit",
            "limits": ["requests": 64, "writes": 64, "privateBytes": 65536],
        ]
        return try WitnessSession(begin: encode([
            "abiVersion": 1,
            "plan": plan,
            "inputs": ["choice": choice, "firstAllowed": first, "secondAllowed": second],
            "hostContext": hostContext,
        ]))
    }

    private func decode(_ data: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: data) as? [String: Any])
    }

    private func encode(_ value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: value, options: [.sortedKeys])
    }

    private struct HostWitness {
        let name: String
        let operation: String
        let capability: String
        let resultType: String

        init(_ value: [String: Any]) throws {
            name = try XCTUnwrap(value["name"] as? String)
            operation = try XCTUnwrap(value["operation"] as? String)
            capability = try XCTUnwrap(value["capability"] as? String)
            resultType = try XCTUnwrap(value["resultType"] as? String)
        }
    }
}
