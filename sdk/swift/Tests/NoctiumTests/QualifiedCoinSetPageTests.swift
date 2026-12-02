import CryptoKit
import Foundation
import Noctium
import XCTest

final class QualifiedCoinSetPageTests: XCTestCase {
    private let planDigest = "a3ecec1963cd63d63eec5bb1e48f9d8f671312ddfc80250dc30b1db41b3ba257"
    private let emptyDigest = "32b1f32bb88d3ccec220f59514a6c005774500d164d408124344d83ff3344121"
    private let populatedDigest = "6f5e5909580f3dcd6279ab0e60ab546e0ec4bfae3929a0e9ca4bf6e7a53e06cd"
    private let markerDigest = "6dff89621b1883b72efb102242709c5432b5ec0ad000f6c6e48cabb59437973d"
    private let keyDigest = "34a31bf40c019b9595ef0fc204e189fd6be8a6936cea672d8570682952bbba5b"
    private let compactDigest = "7287ef8e96470633fb43d98ef0f9900c2d5f544bdd44cf09b2e09214e4385c0b"

    func testQualifiedCoinSetPagesAndOffPageRejection() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/QualifiedCoinSet"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let empty = try pinned("empty.state", digest: emptyDigest, in: root)
        let populated = try pinned("populated.state", digest: populatedDigest, in: root)
        let malformedMarker = try pinned("malformed-marker.state", digest: markerDigest, in: root)
        let malformedKey = try pinned("malformed-key.state", digest: keyDigest, in: root)
        let oracle = try JSONDecoder().decode(Oracle.self,
            from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compiler, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")
        XCTAssertEqual(oracle.set, [coin(nonce: 2, value: "5"), coin(nonce: 3, value: "7")])

        XCTAssertEqual(try page(plan: plan, state: empty, digest: emptyDigest, offset: 0),
            Page(abiVersion: 1, kind: "set", entries: [], nextOffset: nil))
        XCTAssertEqual(try page(plan: plan, state: populated, digest: populatedDigest, offset: 0),
            Page(abiVersion: 1, kind: "set", entries: [oracle.set[0]], nextOffset: 1))
        XCTAssertEqual(try page(plan: plan, state: populated, digest: populatedDigest, offset: 1),
            Page(abiVersion: 1, kind: "set", entries: [oracle.set[1]], nextOffset: nil))
        XCTAssertEqual(try page(plan: plan, state: populated, digest: populatedDigest, offset: 2),
            Page(abiVersion: 1, kind: "set", entries: [], nextOffset: nil))

        for (state, digest) in [(malformedMarker, markerDigest), (malformedKey, keyDigest)] {
            XCTAssertThrowsError(try page(plan: plan, state: state, digest: digest, offset: 0)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
    }

    private struct Page: Decodable, Equatable {
        struct Entry: Decodable, Equatable {
            struct Bytes: Decodable, Equatable {
                let kind: String
                let values: [UInt8]
            }
            let nonce: Bytes
            let color: Bytes
            let value: String
            let mtIndex: String
        }
        let abiVersion: Int
        let kind: String
        let entries: [Entry]
        let nextOffset: Int?
    }

    private struct Oracle: Decodable {
        let compiler: String
        let runtime: String
        let set: [Page.Entry]
    }

    private func coin(nonce: UInt8, value: String) -> Page.Entry {
        Page.Entry(nonce: .init(kind: "bytes", values: [UInt8](repeating: nonce, count: 32)),
                   color: .init(kind: "bytes", values: [UInt8](repeating: 1, count: 32)),
                   value: value, mtIndex: "0")
    }

    private func page(plan: Data, state: Data, digest: String, offset: Int) throws -> Page {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1, "planSha256": planDigest, "stateSha256": digest,
            "name": "coinSet", "keys": [], "offset": offset, "limit": 1,
        ], options: [.sortedKeys])
        let bytes = try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
        return try JSONDecoder().decode(Page.self, from: bytes)
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let bytes = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: bytes).map { String(format: "%02x", $0) }.joined(), digest)
        return bytes
    }
}
