import CryptoKit
import Foundation
import Noctium
import XCTest

final class GuardedNestedHistoryPageTests: XCTestCase {
    private let planDigest = "d26503d7ef61f97b7a08fb436f1249fdf8e8302c1a3b4f6b877209316fcd2122"
    private let beforeDigest = "71ecc071060847ad05c154da8d32f1aea568c50308fe34d6be648c341b15655e"
    private let afterDigest = "2f6b7ce60331a9c9354b15797e5ae3de0e18ada42509502f28e4c9b1b7feaf9e"
    private let compactDigest = "f6ccbee7b0fc7c475201293ae081d83f0fe53ce48e88f6214f9dfd6690daa303"

    func testPackagedGuardedNestedHistoryPagesAcrossClear() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/GuardedNestedHistory"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let before = try pinned("before.state", digest: beforeDigest, in: root)
        let after = try pinned("after.state", digest: afterDigest, in: root)
        let compact = try JSONDecoder().decode(
            Oracle.self, from: pinned("compact.json", digest: compactDigest, in: root)
        )
        let owner = [UInt8](repeating: 7, count: 32)

        let selectedBefore = try (0...3).map { try page(
            plan: plan, state: before, digest: beforeDigest, owner: owner, bucket: 1, offset: $0
        ) }
        let older = try XCTUnwrap(compact.selectedBefore.history.first {
            $0 != "0" && $0 != compact.selectedBefore.root
        })
        XCTAssertEqual(selectedBefore.map(\.entries), [[compact.selectedBefore.root], ["0"], [older], []])
        XCTAssertEqual(Set(selectedBefore.flatMap(\.entries)), Set(compact.selectedBefore.history))
        XCTAssertEqual(selectedBefore.map(\.nextOffset), [1, 2, nil, nil])
        for item in selectedBefore {
            XCTAssertEqual(item.abiVersion, 1)
            XCTAssertEqual(item.kind, "historicMerkleTree")
            XCTAssertEqual(item.root, compact.selectedBefore.root)
            XCTAssertEqual(item.firstFree, compact.selectedBefore.cursor)
        }
        XCTAssertEqual(compact.selectedBefore.cursor, "2")

        let selectedAfter = try (0...1).map { try page(
            plan: plan, state: after, digest: afterDigest, owner: owner, bucket: 1, offset: $0
        ) }
        XCTAssertEqual(selectedAfter.map(\.entries), compact.selectedAfter.history.map { [$0] } + [[]])
        XCTAssertEqual(selectedAfter.map(\.nextOffset), [nil, nil])
        for item in selectedAfter {
            XCTAssertEqual(item.root, compact.selectedAfter.root)
            XCTAssertEqual(item.firstFree, compact.selectedAfter.cursor)
        }
        XCTAssertEqual(compact.selectedBefore.root, compact.selectedAfter.root)
        XCTAssertEqual(compact.selectedAfter.cursor, "2")

        let siblingBefore = try (0...3).map { try rawPage(
            plan: plan, state: before, digest: beforeDigest, owner: owner, bucket: 2, offset: $0
        ) }
        let siblingAfter = try (0...3).map { try rawPage(
            plan: plan, state: after, digest: afterDigest, owner: owner, bucket: 2, offset: $0
        ) }
        XCTAssertEqual(siblingAfter, siblingBefore)
        let siblingPages = try siblingBefore.map { try JSONDecoder().decode(Page.self, from: $0) }
        XCTAssertEqual(Set(siblingPages.flatMap(\.entries)), Set(compact.sibling.history))
        XCTAssertEqual(siblingPages.map(\.nextOffset), [1, 2, nil, nil])
        for item in siblingPages {
            XCTAssertEqual(item.root, compact.sibling.root)
            XCTAssertEqual(item.firstFree, compact.sibling.cursor)
        }

        for (bucket, digest) in [(3, afterDigest), (1, String(repeating: "0", count: 64))] {
            XCTAssertThrowsError(try page(
                plan: plan, state: after, digest: digest, owner: owner, bucket: bucket, offset: 0
            )) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
        XCTAssertEqual(try page(
            plan: plan, state: after, digest: afterDigest, owner: owner, bucket: 1, offset: 0
        ), selectedAfter[0])
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func page(
        plan: Data, state: Data, digest: String, owner: [UInt8], bucket: Int, offset: Int
    ) throws -> Page {
        try JSONDecoder().decode(Page.self, from: rawPage(
            plan: plan, state: state, digest: digest, owner: owner, bucket: bucket, offset: offset
        ))
    }

    private func rawPage(
        plan: Data, state: Data, digest: String, owner: [UInt8], bucket: Int, offset: Int
    ) throws -> Data {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "archives",
            "keys": [
                ["type": "Bytes<32>", "value": ["kind": "bytes", "values": owner]],
                ["type": "Native", "value": String(bucket)],
            ],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        return try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
    }

    private struct Oracle: Decodable {
        let selectedBefore: History
        let selectedAfter: History
        let sibling: History
    }

    private struct History: Decodable {
        let root: String
        let cursor: String
        let history: [String]
    }

    private struct Page: Decodable, Equatable {
        let abiVersion: Int
        let kind: String
        let root: String
        let firstFree: String
        let entries: [String]
        let nextOffset: Int?
    }
}
