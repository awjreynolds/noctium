import CryptoKit
import Foundation
import Noctium
import XCTest

final class NestedRecordMerklePathTests: XCTestCase {
    private let planDigest = "197a02c75fca966c62d90b0a1ebabbd16c87dc8ace828f842355fce44d67608b"
    private let stateDigest = "0e14af9ddaf230c25c28d04b935e2d488f53d5d75ee1e40a10e1138540a08b48"
    private let oracleDigest = "d62f6052ec8cf997fd0da4846a136aac9275b37d8017d01271e28c5844a234af"
    private let compactRoot = "41498041122156615907734201443800972360403159218673782910906735168768629395736"
    private let schema = #"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;t3;[b3;sBsU65535;]NoctiumCompositeLayoutV1;0;0;","layout":{"kind":"tuple","items":[{"kind":"bytes","length":3},{"kind":"scalar","leaf":{"kind":"bool"}},{"kind":"scalar","leaf":{"kind":"uint","maximum":"65535"}}]},"counts":{"leaves":5,"expandedNodes":7,"layoutNodes":4}}"#

    func testPackagedNestedRecordMerklePath() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/NestedRecordMerklePath"))
        let plan = try Data(contentsOf: root.appendingPathComponent("plan.impact.json"))
        let state = try Data(contentsOf: root.appendingPathComponent("append.state"))
        let oracleBytes = try Data(contentsOf: root.appendingPathComponent("compact.json"))
        XCTAssertEqual(sha256(plan), planDigest)
        XCTAssertEqual(sha256(state), stateDigest)
        XCTAssertEqual(sha256(oracleBytes), oracleDigest)
        let oracle = try JSONDecoder().decode(Oracle.self, from: oracleBytes)
        XCTAssertEqual(oracle.ordinary.append.root, compactRoot)
        XCTAssertEqual(oracle.ordinaryAppendPath, [
            .init(sibling: "0", goesLeft: true),
            .init(sibling: "0", goesLeft: true),
        ])

        let expected = Path(abiVersion: 1, kind: "merklePath", snapshotRoot: oracle.ordinary.append.root,
                            candidateRoot: oracle.ordinary.append.root, steps: oracle.ordinaryAppendPath)
        let request = try pathRequest(stateDigest: stateDigest, index: "0", count: "258")
        let first = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
        XCTAssertEqual(try JSONDecoder().decode(Path.self, from: first), expected)
        let repeated = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
        XCTAssertEqual(try JSONDecoder().decode(Path.self, from: repeated), expected)

        for rejected in [
            try pathRequest(stateDigest: stateDigest, index: "4", count: "258"),
            try pathRequest(stateDigest: stateDigest, index: "0", count: "65536"),
            try pathRequest(stateDigest: String(repeating: "0", count: 64), index: "0", count: "258"),
        ] {
            XCTAssertThrowsError(try LedgerSnapshot.collectionPage(request: rejected, plan: plan, snapshot: state)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
    }

    private struct Path: Decodable, Equatable {
        struct Step: Decodable, Equatable {
            let sibling: String
            let goesLeft: Bool
        }
        let abiVersion: Int
        let kind: String
        let snapshotRoot: String
        let candidateRoot: String
        let steps: [Step]
    }

    private struct Oracle: Decodable {
        struct Ordinary: Decodable {
            struct Append: Decodable {
                let root: String
            }
            let append: Append
        }
        let ordinary: Ordinary
        let ordinaryAppendPath: [Path.Step]
    }

    private func pathRequest(stateDigest: String, index: String, count: String) throws -> Data {
        let value = ["kind": "tuple", "items": [
            ["kind": "bytes", "values": [12, 0, 0]],
            ["kind": "bool", "value": true],
            ["kind": "uint", "maximum": "65535", "value": count],
        ]] as [String: Any]
        let valueData = try JSONSerialization.data(withJSONObject: value, options: [.sortedKeys])
        let valueJson = try XCTUnwrap(String(data: valueData, encoding: .utf8))
        return try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": stateDigest,
            "name": "ordinary",
            "keys": [],
            "merklePath": ["leaf": ["kind": "structured", "schemaJson": schema, "valueJson": valueJson],
                           "index": index],
        ], options: [.sortedKeys])
    }

    private func sha256(_ data: Data) -> String {
        SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined()
    }
}
