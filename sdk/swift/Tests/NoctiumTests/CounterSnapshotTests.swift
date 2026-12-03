import CryptoKit
import Foundation
import Noctium
import XCTest

final class CounterSnapshotTests: XCTestCase {
    private let planDigest = "22dc1281a2526793100ebbe69e8264c878403b3dd5849cac727db1b241debe30"
    private let oracleDigest = "f69be54124cfb7c9b11bbe3b6950462fef9205ea681b44248514a7947c123baa"
    private let snapshots = [
        ("bump", "51ea6ccc146b65170606b47f62c7b429da452eb0a24d8461692cd4eee4451eba"),
        ("reduce", "dc1702998ef68e6849f56d6fd9a349489b1ceedb3fb1c9e751f0594a11efb8ea"),
        ("resetCounters", "69e42cd599b3bd93970b9f966fee98ad53fd3c4f0b89ab083654dd20e0c65b36"),
    ]

    func testPackagedTwoParentCounterMatchesCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/CounterSnapshot"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let oracle = try JSONDecoder().decode(
            Oracle.self, from: pinned("compact.json", digest: oracleDigest, in: root)
        )
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
        XCTAssertEqual(oracle.snapshots.map(\.step), snapshots.map(\.0))
        XCTAssertEqual(oracle.snapshots.map(\.ledgerGetters), [["3", "1"], ["1", "0"], ["0", "0"]])

        for (index, item) in snapshots.enumerated() {
            let state = try pinned("\(item.0).state", digest: item.1, in: root)
            let result = try LedgerSnapshot.counter(
                request: request(stateDigest: item.1, secondParent: 7),
                plan: plan,
                snapshot: state
            )
            XCTAssertEqual(result.value, oracle.snapshots[index].ledgerGetters[1])

            if index == 0 {
                XCTAssertThrowsError(try LedgerSnapshot.counter(
                    request: request(stateDigest: String(repeating: "0", count: 64), secondParent: 7),
                    plan: plan,
                    snapshot: state
                )) {
                    XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
                }
                XCTAssertThrowsError(try LedgerSnapshot.counter(
                    request: request(stateDigest: item.1, secondParent: 9),
                    plan: plan,
                    snapshot: state
                )) {
                    XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
                }
                XCTAssertEqual(try LedgerSnapshot.counter(
                    request: request(stateDigest: item.1, secondParent: 7),
                    plan: plan,
                    snapshot: state
                ).value, "1")
            }
        }
    }

    private func request(stateDigest: String, secondParent: UInt8) throws -> Data {
        func key(_ byte: UInt8) -> [String: Any] {
            ["type": "Bytes<32>", "value": ["kind": "bytes", "values": [UInt8](repeating: byte, count: 32)]]
        }
        return try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": stateDigest,
            "name": "epochs",
            "keys": [key(4), key(secondParent)],
        ], options: [.sortedKeys])
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private struct Oracle: Decodable {
        let compact: String
        let runtime: String
        let snapshots: [Snapshot]
    }

    private struct Snapshot: Decodable {
        let step: String
        let ledgerGetters: [String]
    }
}
