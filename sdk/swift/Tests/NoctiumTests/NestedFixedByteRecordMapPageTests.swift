import CryptoKit
import Foundation
import Noctium
import XCTest

final class NestedFixedByteRecordMapPageTests: XCTestCase {
    private let planDigest = "597b74549e8f263820151a471b644b4819d82fcbc5f9a3063df8c58e68cee1d6"
    private let emptyDigest = "9b400c85a40e9a8b8f6c7808b315261124d65223e326ce6b2d71339285494c22"
    private let populatedDigest = "801add060fe5a3b8a14a943e90997510c2f2da114ea57c5457e3480ed979c5e0"
    private let malformedDigest = "e46479698fd994e67c4ae7745307b46de8ef623d655d3e7ff683392a8989aa37"
    private let compactDigest = "6f0d006ff3bc3b4b9d8a632f46151024fec20b99f2121dc9dd5c8e259396fb5c"

    func testOwnerSelectedRecordMapPagesMatchCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/NestedFixedByteRecordMap"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let empty = try pinned("empty.state", digest: emptyDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let malformed = try pinned("malformed.state", digest: malformedDigest, in: root)
        let oracle = try JSONDecoder().decode(CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
        XCTAssertEqual(oracle.selected.count, 2)
        XCTAssertEqual(oracle.sibling.count, 1)

        let initial = try page(plan: plan, snapshot: empty, digest: emptyDigest, owner: 1, offset: 0)
        XCTAssertEqual(initial.abiVersion, 1)
        XCTAssertEqual(initial.kind, "map")
        XCTAssertEqual(initial.entries, [])
        XCTAssertNil(initial.nextOffset)

        let first = try page(plan: plan, snapshot: populated, digest: populatedDigest, owner: 1, offset: 0)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "map")
        XCTAssertEqual(first.entries.count, 1)
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 1)
        let second = try page(plan: plan, snapshot: populated, digest: populatedDigest, owner: 1, offset: continuation)
        XCTAssertEqual(second.entries.count, 1)
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual(first.entries + second.entries, oracle.selected)
        XCTAssertEqual(oracle.selected.map(\.key.tag.values), [[7], [7]])
        XCTAssertEqual(oracle.selected.map(\.key.id.values.count), [33, 33])
        XCTAssertEqual(oracle.selected.map { $0.key.id.values.last }, [4, 6])
        XCTAssertEqual(oracle.selected.map(\.value), [
            Receipt(accepted: false, code: "303"),
            Receipt(accepted: false, code: "606"),
        ])

        let end = try page(plan: plan, snapshot: populated, digest: populatedDigest, owner: 1, offset: 2)
        XCTAssertEqual(end.entries, [])
        XCTAssertNil(end.nextOffset)
        let sibling = try page(plan: plan, snapshot: populated, digest: populatedDigest, owner: 2, offset: 0)
        XCTAssertEqual(sibling.entries, oracle.sibling)
        XCTAssertNil(sibling.nextOffset)
        XCTAssertEqual(sibling.entries.map(\.value), [Receipt(accepted: true, code: "909")])

        for (snapshot, digest, ownerByte) in [(empty, emptyDigest, 3), (populated, populatedDigest, 3)] {
            XCTAssertThrowsError(try page(plan: plan, snapshot: snapshot, digest: digest, owner: UInt8(ownerByte), offset: 0)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
        XCTAssertThrowsError(try page(plan: plan, snapshot: malformed, digest: malformedDigest, owner: 1, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertThrowsError(try page(plan: plan, snapshot: populated, digest: emptyDigest, owner: 1, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func page(
        plan: Data, snapshot: Data, digest: String, owner: UInt8, offset: Int
    ) throws -> Page {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "records",
            "keys": [[
                "type": "Bytes<32>",
                "value": ["kind": "bytes", "values": [UInt8](repeating: owner, count: 32)],
            ]],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        let result = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: snapshot)
        return try JSONDecoder().decode(Page.self, from: result)
    }

    private struct CompactOracle: Decodable {
        let compact: String
        let runtime: String
        let selected: [Entry]
        let sibling: [Entry]
    }

    private struct Page: Decodable {
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Entry: Decodable, Equatable {
        let key: RecordKey
        let value: Receipt
    }

    private struct RecordKey: Decodable, Equatable {
        let tag: ByteValue
        let id: ByteValue
    }

    private struct ByteValue: Decodable, Equatable {
        let kind: String
        let values: [UInt8]
    }

    private struct Receipt: Decodable, Equatable {
        let accepted: Bool
        let code: String
    }
}
