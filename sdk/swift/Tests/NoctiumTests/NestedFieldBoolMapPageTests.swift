import CryptoKit
import Foundation
import Noctium
import XCTest

final class NestedFieldBoolMapPageTests: XCTestCase {
    private let planDigest = "854bbeebef9e864d2fb7e27835a8213b6c86d49b1e3595bc25c4a237dcad9c2d"
    private let stateDigest = "9df611c5b3f49c73ff06b1295271b785b5a9307b635aa8135c9c6e679e908726"
    private let compactDigest = "b1134c99a1d26f81284788318582cc3d0e1fbaf26c2f8e2655ebf6a8f3f9c6d5"

    func testSelectedParentPagesMatchCompactAndRejectInvalidParents() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/NestedFieldBoolMap"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let state = try pinned("populated.state", digest: stateDigest, in: root)
        let oracle = try JSONDecoder().decode(
            CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root))
        XCTAssertEqual(oracle.compact, "0.38.0 (d542da7d7 2026-12-18)")
        XCTAssertEqual(oracle.runtime, "0.23.0")

        let first = try page(plan: plan, state: state, parent: bytesParent(7), offset: 0)
        XCTAssertEqual(first.entries.map { Entry(key: $0.key, value: $0.value) }, Array(oracle.selected.prefix(2)))
        let continuation = try XCTUnwrap(first.nextOffset)
        XCTAssertEqual(continuation, 2)
        let second = try page(plan: plan, state: state, parent: bytesParent(7), offset: continuation)
        XCTAssertEqual(second.entries.map { Entry(key: $0.key, value: $0.value) }, Array(oracle.selected.dropFirst(2)))
        XCTAssertNil(second.nextOffset)
        XCTAssertEqual(oracle.selected.map(\.key), [
            "10", "18446744073709551617", "18446744073709551618",
        ])
        XCTAssertEqual(oracle.selected.map(\.value), [true, true, false])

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
        XCTAssertThrowsError(try page(
            plan: plan, state: state, parent: bytesParent(7), offset: 0,
            stateSha256: String(repeating: "0", count: 64)
        )) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        let numericKeyPage = Data(#"{"abiVersion":1,"kind":"map","entries":[{"key":18446744073709551617,"value":true}],"nextOffset":null}"#.utf8)
        XCTAssertThrowsError(try JSONDecoder().decode(LedgerSnapshot.FieldBoolMapPage.self, from: numericKeyPage))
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
        plan: Data, state: Data, parent: [String: Any], offset: Int,
        stateSha256: String? = nil
    ) throws -> LedgerSnapshot.FieldBoolMapPage {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": stateSha256 ?? stateDigest,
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
