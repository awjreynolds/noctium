import CryptoKit
import Foundation
import Noctium
import XCTest

final class FixedRecordMapPageTests: XCTestCase {
    private let planDigest = "12d2b61068e462e1c371ca6e4ebf3ef865ef543573b8a83812fb98a38517cdd0"
    private let populatedDigest = "e0e1902f38793f81a0be77a15508d6df1ea7d2f840dec9a6456d9c7fed9a0bc3"
    private let malformedDigest = "9c9fc7a46effd33a894e91d6da5e5bc55947d1cd1b5b7a4c906147427f7614e4"
    private let compactDigest = "224a8b97651b7f51308b2eb8913ff411ba28cd465220b80fd050a837506dd128"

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
        XCTAssertEqual(oracle.compact, "0.38.0 (d542da7d7 2026-12-18)")
        XCTAssertEqual(oracle.runtime, "0.23.0")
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
