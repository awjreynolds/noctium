import CryptoKit
import Foundation
import Noctium
import XCTest

final class RecordListPageTests: XCTestCase {
    private let planDigest = "be4785aac72b66bae7f6ed542e62e35a112ddea2516a49126c671d20e5185bfd"
    private let emptyDigest = "dcf2770b031b0aca4f6232a1cd5ef755c42e0091c6057a69f8548e27010da151"
    private let populatedDigest = "6e9c4fe592aed1560cd39ec40c1167c3847e4a04a0a3d67e0fd641db969c837a"
    private let malformedDigest = "9723ce65656a75d506dc1efe08af5c2c23074d80832031f008943dd6b7cdf838"

    func testFourFieldRecordListPagesAndRejection() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/RecordList"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let empty = try pinned("empty.state", digest: emptyDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let malformed = try pinned("malformed.state", digest: malformedDigest, in: root)

        XCTAssertEqual(try readAll(plan: plan, snapshot: empty, digest: emptyDigest), [])
        XCTAssertEqual(try readAll(plan: plan, snapshot: populated, digest: populatedDigest), [
            record(["5", "6", "7", "8"]),
            record(["9", "10", "11", "12"]),
            record(["13", "14", "15", "16"]),
        ])

        // The first node is a record, but its tail is a Cell instead of a List.
        XCTAssertThrowsError(try readAll(plan: plan, snapshot: malformed, digest: malformedDigest)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        let wrongDigest = (populatedDigest.first == "0" ? "1" : "0") + String(populatedDigest.dropFirst())
        XCTAssertThrowsError(try readAll(plan: plan, snapshot: populated, digest: wrongDigest)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
    }

    private struct Page: Decodable {
        struct Entry: Decodable, Equatable {
            struct Field: Decodable, Equatable {
                struct Value: Decodable, Equatable {
                    let kind: String
                    let value: String
                }
                let name: String
                let value: Value
            }
            let kind: String
            let id: String
            let fields: [Field]
        }
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private func record(_ values: [String]) -> Page.Entry {
        Page.Entry(
            kind: "struct",
            id: "Issue69CompositeMap.Ciphertext4",
            fields: zip(["c1x", "c1y", "c2x", "c2y"], values).map { name, value in
                Page.Entry.Field(name: name, value: .init(kind: "native", value: value))
            }
        )
    }

    private func readAll(plan: Data, snapshot: Data, digest: String) throws -> [Page.Entry] {
        var entries: [Page.Entry] = []
        var offset = 0
        repeat {
            let request = try JSONSerialization.data(withJSONObject: [
                "abiVersion": 1,
                "planSha256": planDigest,
                "stateSha256": digest,
                "name": "recordList",
                "keys": [],
                "offset": offset,
                "limit": 1,
            ], options: [.sortedKeys])
            let bytes = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: snapshot)
            let page = try JSONDecoder().decode(Page.self, from: bytes)
            guard page.abiVersion == 1, page.kind == "list", page.entries.count <= 1 else {
                throw WitnessSession.Failure.invalidResult
            }
            entries.append(contentsOf: page.entries)
            guard let next = page.nextOffset else { return entries }
            guard next > offset else { throw WitnessSession.Failure.invalidResult }
            offset = next
        } while true
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let bytes = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: bytes).map { String(format: "%02x", $0) }.joined(), digest)
        return bytes
    }
}
