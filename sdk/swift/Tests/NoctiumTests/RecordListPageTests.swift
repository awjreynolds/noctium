import CryptoKit
import Foundation
import Noctium
import XCTest

final class RecordListPageTests: XCTestCase {
    private let planDigest = "53d36ae57a9ffc9042851a0e6bd5f0d6b1831aa05c09ef6bd83c9fa4156bd962"
    private let emptyDigest = "8391437b1fb777a562bf859c7914404a92f8d841997bff4a69280520e4ed3546"
    private let populatedDigest = "715e67cf28149cf15375cda1004be7d9c066c87217a7f7d4d3afdeb4f2951c5a"
    private let malformedDigest = "2eff675168569c71fda6b39377e99dd9a6af55a8a0687c16e838c29d02fc6a06"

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
