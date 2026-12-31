import CryptoKit
import Foundation
import Noctium
import XCTest

final class CounterSnapshotTests: XCTestCase {
    private let planDigest = "ce6f39b4313f62b5297ed7f9e8012b39bf8a283f79977246c2d98c485e327e9b"
    private let oracleDigest = "0ab98d0d684b7b371abf70cedbf838d576f1bfb0a3ded7f272bc780525d90e16"
    private let snapshots = [
        ("bump", "fe9d1546934cd0c37fe7f523c5cd44a35fa2d5ede8555f1c5fb03271b66f222d"),
        ("reduce", "dcac716ac8fc5c3b9a639437a6398c5c964b65125d684b7fd79fcd1ab36868d9"),
        ("resetCounters", "057c82dda8cd51dd6dd262da82be0db09293cc8533d8bf2f1f3e77d8c534fe2f"),
    ]

    func testPackagedTwoParentCounterMatchesCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/CounterSnapshot"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let oracle = try JSONDecoder().decode(
            Oracle.self, from: pinned("compact.json", digest: oracleDigest, in: root)
        )
        XCTAssertEqual(oracle.compact, "0.38.0 (d542da7d7 2026-12-18)")
        XCTAssertEqual(oracle.runtime, "0.23.0")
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
