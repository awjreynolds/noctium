import CryptoKit
import Foundation
import Noctium
import XCTest

final class GenericRecordMapPageTests: XCTestCase {
    private let planDigest = "51a7651ac0114df7c895142d96ed520378574dae87b7624fdda7390dc805d78b"
    private let populatedDigest = "d2c28848da77394fbb905d7e291c7a3b0296b27687ea6941ca56990b801f2ed0"
    private let malformedDigest = "ca1f147070957bfeb97e4ac4cc55c743314e808a99f29da0680fb965b934218f"
    private let compactDigest = "01e923d5450b2f088243e23e5ac846c68e5d0c3cc2932512ec6b80e507164461"

    func testSourceEmittedRecordMapPagesMatchCompact() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/GenericRecordMap"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let malformed = try pinned("malformed.state", digest: malformedDigest, in: root)
        let oracle = try JSONDecoder().decode(Oracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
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
