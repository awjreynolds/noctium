import CryptoKit
import Foundation
import Noctium
import XCTest

final class NestedFieldBoolMapPageTests: XCTestCase {
    private let planDigest = "07d6f9592f362e4d82a541058af545a5567d014960f82360d7972ba99bf6c5f4"
    private let stateDigest = "ed5c8f6c5615afbfc55380af5cb59e3797e5f2100e6d91946d297ac3be6982fa"
    private let compactDigest = "aead1fb9310c361946bfe741252b65a9f98696492cf8061eec78e5bef727eb39"

    func testSelectedParentPagesMatchCompactAndRejectInvalidParents() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/NestedFieldBoolMap"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let state = try pinned("populated.state", digest: stateDigest, in: root)
        let oracle = try JSONDecoder().decode(
            CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(oracle.runtime, "0.21.0")

        let first = try page(plan: plan, state: state, parent: bytesParent(7), offset: 0)
        XCTAssertEqual(first.entries.map { Entry(key: $0.key, value: $0.value) }, Array(oracle.selected.prefix(2)))
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 2)
        let second = try page(plan: plan, state: state, parent: bytesParent(7), offset: continuation)
        XCTAssertEqual(second.entries.map { Entry(key: $0.key, value: $0.value) }, Array(oracle.selected.dropFirst(2)))
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual(oracle.selected.map(\.key), ["1", "2", "10"])
        XCTAssertEqual(oracle.selected.map(\.value), [true, false, true])

        let sibling = try page(plan: plan, state: state, parent: bytesParent(9), offset: 0)
        XCTAssertEqual(sibling.entries.map { Entry(key: $0.key, value: $0.value) }, oracle.sibling)
        XCTAssertNil(sibling.nextOffset)
        XCTAssertEqual(oracle.sibling.map(\.key), ["4", "8"])
        XCTAssertEqual(oracle.sibling.map(\.value), [true, false])

        for parent in [bytesParent(8), ["type": "Native", "value": "7"] as [String: Any]] {
            XCTAssertThrowsError(try page(plan: plan, state: state, parent: parent, offset: 0)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func bytesParent(_ value: UInt8) -> [String: Any] {
        ["type": "Bytes<32>", "value": ["kind": "bytes", "values": [UInt8](repeating: value, count: 32)]]
    }

    private func page(
        plan: Data, state: Data, parent: [String: Any], offset: Int
    ) throws -> LedgerSnapshot.FieldBoolMapPage {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": stateDigest,
            "name": "nestedFlags",
            "keys": [parent],
            "offset": offset,
            "limit": 2,
        ], options: [.sortedKeys])
        return try LedgerSnapshot.fieldBoolMapPage(request: request, plan: plan, snapshot: state)
    }

    private struct CompactOracle: Decodable {
        let compact: String
        let runtime: String
        let selected: [Entry]
        let sibling: [Entry]
    }

    private struct Entry: Decodable, Equatable {
        let key: String
        let value: Bool
    }
}
