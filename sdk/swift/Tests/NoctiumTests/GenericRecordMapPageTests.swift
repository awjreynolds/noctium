import CryptoKit
import Foundation
import Noctium
import XCTest

final class GenericRecordMapPageTests: XCTestCase {
    private let planDigest = "0a4611a6194d20a17d522a7d53daac6be0d8420ff0204195be3d084aee08d26e"
    private let populatedDigest = "20b5d1c8bbb36a8ce97ec5505bcb35441ed2ba7aea0a589a0fc56f6da7b7b9a2"
    private let malformedDigest = "f8defe3b99549c5012991a1e754f4c7cdc3a38b883639e972b9397a7f01f2a9d"
    private let compactDigest = "728f50acdb575981c802cd9cb68bbecd7f352d2470631058b7019d8889117dc1"

    func testSourceEmittedRecordMapPagesMatchCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/GenericRecordMap"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let malformed = try pinned("malformed.state", digest: malformedDigest, in: root)
        let oracle = try JSONDecoder().decode(Oracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.38.0 (d542da7d7 2026-12-18)")
        XCTAssertEqual(oracle.runtime, "0.23.0")
        XCTAssertEqual(oracle.entries, [
            Entry(key: "11", value: Receipt(amount: "101", active: true)),
            Entry(key: "12", value: Receipt(amount: "303", active: true)),
        ])

        let first = try page(plan: plan, state: populated, digest: populatedDigest, offset: 0)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "map")
        XCTAssertEqual(first.entries, [oracle.entries[0]])
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 1)
        let second = try page(plan: plan, state: populated, digest: populatedDigest, offset: continuation)
        XCTAssertEqual(second.abiVersion, 1)
        XCTAssertEqual(second.kind, "map")
        XCTAssertEqual(second.entries, [oracle.entries[1]])
        XCTAssertNil(second.nextOffset)
        let end = try page(plan: plan, state: populated, digest: populatedDigest, offset: 2)
        XCTAssertEqual(end.entries, [])
        XCTAssertNil(end.nextOffset)

        // A selected Receipt with only amount fails despite the recomputed state digest.
        XCTAssertThrowsError(try page(plan: plan, state: malformed, digest: malformedDigest, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertThrowsError(try page(plan: plan, state: populated, digest: malformedDigest, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let bytes = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: bytes).map { String(format: "%02x", $0) }.joined(), digest)
        return bytes
    }

    private func page(plan: Data, state: Data, digest: String, offset: Int) throws -> Page {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "nlm_512935148750951597_state_0",
            "keys": [],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        let output = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
        return try JSONDecoder().decode(Page.self, from: output)
    }

    private struct Oracle: Decodable {
        let compact: String
        let runtime: String
        let entries: [Entry]
    }

    private struct Page: Decodable {
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Entry: Decodable, Equatable {
        let key: String
        let value: Receipt
    }

    private struct Receipt: Decodable, Equatable {
        let amount: String
        let active: Bool
    }
}
