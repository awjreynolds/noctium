import CryptoKit
import Foundation
import Noctium
import XCTest

final class FixedByteRecordSetPageTests: XCTestCase {
    private let planDigest = "8b5cbaf302781437b446096c09ecd4a4fa297472ceef7ec5c056139e646b2d9e"
    private let stateDigest = "3b35ca53a587b0904a364586f152036047555359c1b57fe1dfa908e4f9acd172"
    private let compactDigest = "563924f9ef81c32e9e52db40e69160dcd1fa3b95ceb054dc8f83878988b23fef"

    func testBytes33RecordSetPagesMatchCompactAcrossOwners() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/FixedByteRecordSet"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let state = try pinned("populated.state", digest: stateDigest, in: root)
        let compact = try JSONDecoder().decode(
            CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root)
        )
        XCTAssertEqual(compact.compact, "0.38.0 (d542da7d7 2026-12-18)")
        XCTAssertEqual(compact.runtime, "0.23.0")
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
