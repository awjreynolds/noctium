import CryptoKit
import Foundation
import Noctium
import XCTest

final class NestedSetPageTests: XCTestCase {
    private let planDigest = "d018c8111504f76aa212453e97a89e965ee5ee6b84812f96293451ee6baeb7b2"
    private let emptyDigest = "44ad4a2dac63cb630d791951764129ea3dc4d12910b2fcff09c3a1d28ef93eb6"
    private let insertedDigest = "06e74a0d256928dc2b7493c00192bb39c9aaa9f70ec7c7a222eb60b6b601ce1c"
    private let removedDigest = "b27addf0730bab543239fa7d35086702165b2462ad33ca5f25101e46a1750e0f"

    func testNestedBytes32SetPagesAndTypedParentRejection() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/NestedSet"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let empty = try pinned("empty.state", digest: emptyDigest, in: root)
        let inserted = try pinned("inserted.state", digest: insertedDigest, in: root)
        let removed = try pinned("removed.state", digest: removedDigest, in: root)

        let first = parent(1)
        let second = parent(2)
        let missing = parent(3)
        XCTAssertEqual(try readAll(plan: plan, snapshot: empty, digest: emptyDigest, path: first).entries, [])
        XCTAssertEqual(try readAll(plan: plan, snapshot: empty, digest: emptyDigest, path: second).entries, [])

        let firstInserted = try readAll(plan: plan, snapshot: inserted, digest: insertedDigest, path: first)
        XCTAssertEqual(firstInserted.entries, [member(1), member(4), member(9)])
        XCTAssertEqual(firstInserted.continuations, [1, 2])
        let secondInserted = try readAll(plan: plan, snapshot: inserted, digest: insertedDigest, path: second)
        XCTAssertEqual(secondInserted.entries, [member(2), member(5)])
        XCTAssertEqual(secondInserted.continuations, [1])

        let firstRemoved = try readAll(plan: plan, snapshot: removed, digest: removedDigest, path: first)
        XCTAssertEqual(firstRemoved.entries, [member(1), member(9)])
        XCTAssertEqual(firstRemoved.continuations, [1])
        XCTAssertEqual(
            try readAll(plan: plan, snapshot: removed, digest: removedDigest, path: second).entries,
            secondInserted.entries
        )

        for invalidPath in [missing, ["type": "Native", "value": "7"]] {
            XCTAssertThrowsError(try readAll(plan: plan, snapshot: empty, digest: emptyDigest, path: invalidPath)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
    }

    private struct Page: Decodable {
        struct Entry: Decodable, Equatable {
            let kind: String
            let values: [UInt8]
        }
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private func parent(_ suffix: UInt8) -> [String: Any] {
        ["type": "Bytes<32>", "value": [
            "kind": "bytes",
            "values": [UInt8](repeating: 7, count: 31) + [suffix],
        ]]
    }

    private func member(_ byte: UInt8) -> Page.Entry {
        Page.Entry(kind: "bytes", values: [UInt8](repeating: byte, count: 32))
    }

    private func readAll(
        plan: Data, snapshot: Data, digest: String, path: [String: Any]
    ) throws -> (entries: [Page.Entry], continuations: [Int]) {
        var entries: [Page.Entry] = []
        var continuations: [Int] = []
        var offset = 0
        repeat {
            let request = try JSONSerialization.data(withJSONObject: [
                "abiVersion": 1,
                "planSha256": planDigest,
                "stateSha256": digest,
                "name": "nestedMembers",
                "keys": [path],
                "offset": offset,
                "limit": 1,
            ], options: [.sortedKeys])
            let bytes = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: snapshot)
            let page = try JSONDecoder().decode(Page.self, from: bytes)
            guard page.abiVersion == 1, page.kind == "set", page.entries.count <= 1 else {
                throw WitnessSession.Failure.invalidResult
            }
            entries.append(contentsOf: page.entries)
            guard let next = page.nextOffset else { return (entries, continuations) }
            guard next > offset else { throw WitnessSession.Failure.invalidResult }
            continuations.append(next)
            offset = next
        } while true
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let bytes = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: bytes).map { String(format: "%02x", $0) }.joined(), digest)
        return bytes
    }
}
