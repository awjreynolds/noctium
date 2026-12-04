import CryptoKit
import Foundation
import Noctium
import XCTest

final class FixedByteRecordSetPageTests: XCTestCase {
    private let planDigest = "c096e6d03ffe4dc3ca68a4b6ec2158e2d23110491cd939e95d0c1e16c138493e"
    private let stateDigest = "e2eaaf3fec7b42b9932f93c051d6e883c43c573aee27aaf5600a8ed2abf43d5a"
    private let compactDigest = "9000bf7e8390bdd7514376520d0e26729e9307fa9558194bfc055c036be025e2"

    func testBytes33RecordSetPagesMatchCompactAcrossOwners() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/FixedByteRecordSet"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let state = try pinned("populated.state", digest: stateDigest, in: root)
        let compact = try JSONDecoder().decode(
            CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root)
        )
        XCTAssertEqual(compact.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(compact.runtime, "0.21.0")
        XCTAssertEqual(compact.selectedPageEntries.count, 2)
        XCTAssertEqual(compact.siblingPageEntries.count, 1)

        let first = try page(plan: plan, state: state, owner: [UInt8](repeating: 1, count: 32), offset: 0)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "set")
        XCTAssertEqual(first.entries, [compact.selectedPageEntries[0]])
        XCTAssertEqual(first.nextOffset, 1)

        let second = try page(plan: plan, state: state, owner: [UInt8](repeating: 1, count: 32), offset: 1)
        XCTAssertEqual(second.entries, [compact.selectedPageEntries[1]])
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual((first.entries + second.entries).map(\.tag.values), [[7], [7]])
        XCTAssertEqual((first.entries + second.entries).map(\.id.values), [
            [UInt8](repeating: 3, count: 33),
            [UInt8](repeating: 3, count: 32) + [4],
        ])

        let terminal = try page(plan: plan, state: state, owner: [UInt8](repeating: 1, count: 32), offset: 2)
        XCTAssertEqual(terminal.entries, [])
        XCTAssertNil(terminal.nextOffset)
        let sibling = try page(plan: plan, state: state, owner: [UInt8](repeating: 2, count: 32), offset: 0)
        XCTAssertEqual(sibling.entries, compact.siblingPageEntries)
        XCTAssertEqual(sibling.entries, [compact.selectedPageEntries[0]])
        XCTAssertNil(sibling.nextOffset)

        for (owner, type) in [
            ([UInt8](repeating: 1, count: 31), "Bytes<31>"),
            ([UInt8](repeating: 9, count: 32), "Bytes<32>"),
        ] {
            XCTAssertThrowsError(try page(plan: plan, state: state, owner: owner, type: type, offset: 0)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
        XCTAssertThrowsError(try page(
            plan: plan, state: state, owner: [UInt8](repeating: 1, count: 32),
            offset: 0, digest: String(repeating: "0", count: 64)
        )) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertEqual(
            try page(plan: plan, state: state, owner: [UInt8](repeating: 1, count: 32), offset: 0).entries,
            first.entries
        )
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func page(
        plan: Data, state: Data, owner: [UInt8], type: String = "Bytes<32>",
        offset: Int, digest: String? = nil
    ) throws -> Page {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest ?? stateDigest,
            "name": "buckets",
            "keys": [["type": type, "value": ["kind": "bytes", "values": owner]]],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        return try JSONDecoder().decode(
            Page.self, from: LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
        )
    }

    private struct CompactOracle: Decodable {
        let compact: String
        let runtime: String
        let selectedPageEntries: [Entry]
        let siblingPageEntries: [Entry]
    }

    private struct Page: Decodable {
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Entry: Decodable, Equatable {
        let tag: ByteValue
        let id: ByteValue
    }

    private struct ByteValue: Decodable, Equatable {
        let kind: String
        let values: [UInt8]
    }
}
