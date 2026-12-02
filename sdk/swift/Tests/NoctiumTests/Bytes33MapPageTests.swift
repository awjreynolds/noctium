import CryptoKit
import Foundation
import Noctium
import XCTest

final class Bytes33MapPageTests: XCTestCase {
    private let planDigest = "a0f0247ad9bf67aae1dccff8b4ab0d88cc63cf826c5fdfb941ee465c2893ebb7"
    private let populatedDigest = "51da23c8f0b3b56539cc4287c96f32ec795c23861b29deb525e0bf42c3336d3b"
    private let compactDigest = "c8f0ad8c6796a518cfcf33b21c74f8e84cf6ea7728e06bfefde8f03c196cbe57"
    private let collectionName = "nlm_16288565938969572259_state_0"

    func testSharedPrefixPagesMatchCompactAfterOverwrite() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/Bytes33Map"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let oracle = try JSONDecoder().decode(Oracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
        let prefix = Array(UInt8(1)...UInt8(32))
        XCTAssertEqual(oracle.bytes33PageEntries.map(\.key), [prefix + [1], prefix + [128], prefix + [255]])
        XCTAssertEqual(oracle.bytes33PageEntries.map(\.value), ["11", "80", "255"])

        let first = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: 0)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "map")
        XCTAssertEqual(first.entries.count, 2)
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 2)
        let second = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: continuation)
        XCTAssertEqual(second.abiVersion, 1)
        XCTAssertEqual(second.kind, "map")
        XCTAssertEqual(second.entries.count, 1)
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual((first.entries + second.entries).map { OracleEntry(key: $0.key.values, value: $0.value) },
                       oracle.bytes33PageEntries)
        XCTAssertTrue((first.entries + second.entries).allSatisfy { $0.key.kind == "bytes" && $0.key.values.count == 33 })

        let end = try page(plan: plan, snapshot: populated, digest: populatedDigest, offset: 3)
        XCTAssertEqual(end.entries, [])
        XCTAssertNil(end.nextOffset)
        XCTAssertThrowsError(try page(plan: plan, snapshot: populated, digest: String(repeating: "0", count: 64), offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let bytes = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: bytes).map { String(format: "%02x", $0) }.joined(), digest)
        return bytes
    }

    private func page(plan: Data, snapshot: Data, digest: String, offset: Int) throws -> Page {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": collectionName,
            "keys": [],
            "offset": offset,
            "limit": 2,
        ], options: [.sortedKeys])
        let output = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: snapshot)
        return try JSONDecoder().decode(Page.self, from: output)
    }

    private struct Oracle: Decodable {
        let compact: String
        let runtime: String
        let bytes33PageEntries: [OracleEntry]
    }

    private struct OracleEntry: Decodable, Equatable {
        let key: [UInt8]
        let value: String
    }

    private struct Page: Decodable {
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Entry: Decodable, Equatable {
        let key: ByteValue
        let value: String
    }

    private struct ByteValue: Decodable, Equatable {
        let kind: String
        let values: [UInt8]
    }
}
