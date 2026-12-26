import CoreFoundation
import Foundation
import Noctium
import XCTest

final class NestedEitherWitnessTests: XCTestCase {
    private let roles = ["value.is_left", "value.left", "value.right.is_some", "value.right.value"]

    func testNestedEitherMatchesRustControl() throws {
        guard let directory = ProcessInfo.processInfo.environment["NOCTIUM_COMPOSITE_EITHER_INPUT_DIR"] else {
            throw XCTSkip("Set NOCTIUM_COMPOSITE_EITHER_INPUT_DIR to fresh selected-profile ledger and witness output")
        }
        let root = URL(fileURLWithPath: directory, isDirectory: true)
        let name = "CompositeEitherInput.echoNested"
        let controlBytes = try Data(contentsOf: root.appendingPathComponent("\(name).witness.control.json"))
        let control = try object(controlBytes)
        let hostControl = try object(Data(contentsOf: root.appendingPathComponent("\(name).host.control.json")))
        let impact = try object(Data(contentsOf: root.appendingPathComponent("\(name).impact.json")))
        XCTAssertEqual(control["mode"] as? String, "native")
        XCTAssertEqual(hostControl["mode"] as? String, "host")
        var comparableHost = hostControl
        comparableHost["mode"] = control["mode"]
        comparableHost["binding"] = control["binding"]
        XCTAssertEqual(try JSONSerialization.data(withJSONObject: comparableHost, options: .sortedKeys),
                       try JSONSerialization.data(withJSONObject: control, options: .sortedKeys))
        let circuit = try XCTUnwrap(impact["circuit"] as? [String: Any])
        let inputs = try XCTUnwrap(circuit["inputs"] as? [[String: Any]])
        XCTAssertEqual(inputs.compactMap { $0["name"] as? String }, roles)
        let declarations = try XCTUnwrap(control["inputs"] as? [[String: Any]])
        XCTAssertEqual(declarations.count, 1)
        XCTAssertEqual(declarations[0]["name"] as? String, "value")
        XCTAssertEqual(declarations[0]["visibility"] as? String, "public")
        let binding = try object(Data(try XCTUnwrap(control["binding"] as? String).utf8))
        let target = try XCTUnwrap(binding["target"] as? [String: Any])
        XCTAssertEqual(control["name"] as? String, "noctium.witness-circuit.CompositeEitherInput.echoNested.v1")
        XCTAssertEqual(impact["contractName"] as? String, "CompositeEitherInput")
        XCTAssertEqual(impact["entrypoint"] as? String, "echoNested")
        XCTAssertEqual(impact["target"] as? String, "midnight-ledger-10-zkir-4.0.0-rc.2")
        XCTAssertEqual(target["contractName"] as? String, "CompositeEitherInput")
        XCTAssertEqual(target["entrypoint"] as? String, "echoNested")
        XCTAssertEqual(target["targetProfile"] as? String, "midnight-ledger-10-zkir-4.0.0-rc.2")
        XCTAssertNotNil(binding["nativeRelation"])

        let descriptor = try Data(contentsOf: root.appendingPathComponent("target.json"))
        let chainParameters = try ChainParameters.fromFile()
        let parameters = try Data(contentsOf: root.appendingPathComponent("srs"))
        let initialState = Data(#"{"state":{"seen":false}}"#.utf8)
        func invocation(_ value: [String: Any]) throws -> NativeWitness {
            try NativeWitness(
                targetDescriptor: descriptor, initialState: initialState,
                chainParameters: chainParameters, parameters: parameters,
                plan: controlBytes, begin: begin(value: value)
            )
        }

        let casesURL = try XCTUnwrap(Bundle.module.url(
            forResource: "composite-either-nested-maybe-cases", withExtension: "json", subdirectory: "Fixtures"
        ))
        let cases = try object(Data(contentsOf: casesURL))
        let accepted = try XCTUnwrap(cases["accepted"] as? [[String: Any]])
        var rejected = try XCTUnwrap(cases["rejected"] as? [[String: Any]])
        XCTAssertEqual(accepted.count, 3)
        XCTAssertEqual(rejected.count, 2)
        let expected: [(Bool, Bool, Bool, String)] = [
            (true, false, true, "255"),
            (false, true, false, "17"),
            (false, true, true, "0"),
        ]
        for (row, values) in zip(accepted, expected) {
            let supplied = try typed(row)
            let bound = try invocation(supplied)
            XCTAssertEqual(try object(bound.targetInfo)["entrypoint"] as? String, "echoNested")
            let step = try object(bound.session.advance())
            XCTAssertEqual(step["status"] as? String, "completed")
            try assertTyped(step["result"], matches: values)
            try assertTyped(supplied, matches: values)
        }

        var inactive = accepted[0]
        var inactiveRight = try XCTUnwrap(inactive["right"] as? [String: Any])
        inactiveRight["value"] = 256
        inactive["right"] = inactiveRight
        rejected.append(inactive)
        for row in rejected {
            let supplied = try typed(row)
            XCTAssertThrowsError(try invocation(supplied)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
    }

    private func typed(_ row: [String: Any]) throws -> [String: Any] {
        let right = try XCTUnwrap(row["right"] as? [String: Any])
        let number = try XCTUnwrap(right["value"] as? NSNumber)
        return [
            "kind": "struct", "id": "CompositeEitherInput.BoolOrMaybeUInt8",
            "fields": [
                ["name": "is_left", "value": ["kind": "bool", "value": try XCTUnwrap(row["is_left"])]],
                ["name": "left", "value": ["kind": "bool", "value": try XCTUnwrap(row["left"])]],
                ["name": "right", "value": [
                    "kind": "struct", "id": "CompositeEitherInput.MaybeUInt8",
                    "fields": [
                        ["name": "is_some", "value": ["kind": "bool", "value": try XCTUnwrap(right["is_some"])]],
                        ["name": "value", "value": ["kind": "uint", "maximum": "255", "value": number.stringValue]],
                    ],
                ]],
            ],
        ]
    }

    private func assertTyped(_ raw: Any?, matches expected: (Bool, Bool, Bool, String)) throws {
        let outer = try XCTUnwrap(raw as? [String: Any])
        XCTAssertEqual(outer["kind"] as? String, "struct")
        XCTAssertEqual(outer["id"] as? String, "CompositeEitherInput.BoolOrMaybeUInt8")
        let fields = try XCTUnwrap(outer["fields"] as? [[String: Any]])
        XCTAssertEqual(fields.compactMap { $0["name"] as? String }, ["is_left", "left", "right"])
        try assertBool(fields[0]["value"], expected.0)
        try assertBool(fields[1]["value"], expected.1)
        let right = try XCTUnwrap(fields[2]["value"] as? [String: Any])
        XCTAssertEqual(right["kind"] as? String, "struct")
        XCTAssertEqual(right["id"] as? String, "CompositeEitherInput.MaybeUInt8")
        let inner = try XCTUnwrap(right["fields"] as? [[String: Any]])
        XCTAssertEqual(inner.compactMap { $0["name"] as? String }, ["is_some", "value"])
        try assertBool(inner[0]["value"], expected.2)
        let leaf = try XCTUnwrap(inner[1]["value"] as? [String: Any])
        XCTAssertEqual(leaf["kind"] as? String, "uint")
        XCTAssertEqual(leaf["maximum"] as? String, "255")
        XCTAssertEqual(leaf["value"] as? String, expected.3)
    }

    private func assertBool(_ raw: Any?, _ expected: Bool) throws {
        let leaf = try XCTUnwrap(raw as? [String: Any])
        XCTAssertEqual(leaf["kind"] as? String, "bool")
        let value = try XCTUnwrap(leaf["value"] as? NSNumber)
        XCTAssertEqual(CFGetTypeID(value), CFBooleanGetTypeID())
        XCTAssertEqual(value.boolValue, expected)
    }

    private func begin(value: [String: Any]) throws -> Data {
        try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "inputs": ["value": value],
            "hostContext": [
                "protocolVersion": 1, "namespace": "noctium", "baseRevision": "fixture-r0",
                "attemptId": String(repeating: "b", count: 64),
                "capabilities": [[
                    "id": "commit", "namespace": "noctium", "keyPrefix": "noctium/",
                    "operations": ["private_state.compare_exchange.v1"],
                ]],
                "operations": [], "providers": [], "commitCapability": "commit",
                "limits": ["requests": 64, "writes": 64, "privateBytes": 65_536],
            ],
        ])
    }

    private func object(_ data: Data) throws -> [String: Any] {
        try XCTUnwrap(JSONSerialization.jsonObject(with: data) as? [String: Any])
    }
}
