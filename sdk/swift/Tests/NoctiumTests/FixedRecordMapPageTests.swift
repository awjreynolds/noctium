import CryptoKit
import Foundation
import Noctium
import XCTest

final class FixedRecordMapPageTests: XCTestCase {
    private let planDigest = "76413eb11cd722434b4c4ccb1529eae65fd69983b510547764aebab0cd8f0c4a"
    private let populatedDigest = "84d1bf49cb9cb04b8ba97c0dcc9501ff913573e9ba91d6a3a0c64e5490544387"
    private let malformedDigest = "0971eed94cb83c6d8bc8fbe255f207c161bb67444ef0e600ad2b28688e15a9cf"
    private let compactDigest = "dc3f300b95cf4026ed40ce4337728de7a73805f1490365cd03adbabb11cbaf94"

    func testFixedByteRecordMapPagesMatchCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/FixedRecordMap"))
        func fixture(_ name: String, digest: String) throws -> Data {
            let data = try Data(contentsOf: root.appendingPathComponent(name))
            XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
            return data
        }

        let plan = try fixture("plan.impact.json", digest: planDigest)
        let populated = try fixture("populated.state", digest: populatedDigest)
        let malformed = try fixture("malformed.state", digest: malformedDigest)
        let oracle = try JSONDecoder().decode(CompactOracle.self, from: fixture("compact.json", digest: compactDigest))
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
        XCTAssertEqual(oracle.recordMapPageEntries.count, 2)
        let firstKey = try XCTUnwrap(oracle.recordMapPageEntries.first?.key)
        let secondKey = try XCTUnwrap(oracle.recordMapPageEntries.last?.key)
        XCTAssertEqual(firstKey.tag, ByteValue(kind: "bytes", values: [7]))
        XCTAssertEqual(secondKey.tag, firstKey.tag)
        XCTAssertEqual(firstKey.id.values.count, 33)
        XCTAssertEqual(secondKey.id.values.count, 33)
        XCTAssertEqual(firstKey.id.values.prefix(32), secondKey.id.values.prefix(32))
        XCTAssertEqual(firstKey.id.values.last, 3)
        XCTAssertEqual(secondKey.id.values.last, 4)

        let first = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: 0)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "map")
        XCTAssertEqual(first.entries.count, 1)
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 1)
        let second = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: continuation)
        XCTAssertEqual(second.abiVersion, 1)
        XCTAssertEqual(second.kind, "map")
        XCTAssertEqual(second.entries.count, 1)
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual(first.entries + second.entries, oracle.recordMapPageEntries)
        XCTAssertEqual((first.entries + second.entries).map(\.value), ["101", "303"])

        let end = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: 2)
        XCTAssertEqual(end.entries, [])
        XCTAssertNil(end.nextOffset)

        // A stored 32-byte ID violates the plan's Bytes33 key schema despite a valid state digest.
        XCTAssertThrowsError(try page(plan: plan, snapshot: malformed, digest: malformedDigest, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        let wrongDigest = (populatedDigest.first == "0" ? "1" : "0") + String(populatedDigest.dropFirst())
        XCTAssertThrowsError(try page(plan: plan, snapshot: populated, digest: wrongDigest, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private func page(plan: Data, snapshot: Data, digest: String, offset: Int) throws -> MapPage {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "memos",
            "keys": [],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        let output = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: snapshot)
        return try JSONDecoder().decode(MapPage.self, from: output)
    }

    private struct CompactOracle: Decodable {
        let compact: String
        let runtime: String
        let recordMapPageEntries: [Entry]
    }

    private struct MapPage: Decodable {
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Entry: Decodable, Equatable {
        let key: RecordKey
        let value: String
    }

    private struct RecordKey: Decodable, Equatable {
        let tag: ByteValue
        let id: ByteValue
    }

    private struct ByteValue: Decodable, Equatable {
        let kind: String
        let values: [UInt8]
    }
}
