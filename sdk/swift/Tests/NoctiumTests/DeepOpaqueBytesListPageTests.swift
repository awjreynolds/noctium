import CryptoKit
import Foundation
import Noctium
import XCTest

final class DeepOpaqueBytesListPageTests: XCTestCase {
    private let planDigest = "0be7fc31e91943e35cd6cd6a345f5bc4cb9f6888e10ca0d1fe99365d2e14295c"
    private let binaryDigest = "ba8cb97e709f39cdd6c3c12e2d0851607ab70b47aa899ec65ae04f3cc7998ea7"
    private let poppedDigest = "dd000a991e70b132b3f72525d527a7f4d54f4a4067679b3a3a4942601bce272e"
    private let compactDigest = "1e20493e540aa2c867baa01c5ca333b99cf62657fea5ad9e8fa7de8683e67261"

    func testPackagedOpaqueBytesListPagesPreservePresentEmptyItem() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/DeepOpaqueBytesList"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let binary = try pinned("afterBinaryPush.state", digest: binaryDigest, in: root)
        let popped = try pinned("afterFinalPop.state", digest: poppedDigest, in: root)
        let compact = try JSONDecoder().decode(
            CompactOracle.self, from: pinned("compact.json", digest: compactDigest, in: root)
        )
        XCTAssertEqual(compact.compact, "0.36.1 (7fa3a117c 2026-11-11)")
        XCTAssertEqual(compact.runtime, "0.21.0")
        XCTAssertEqual(compact.afterBinaryPush.selected.items, [[0, 255], []])
        XCTAssertEqual(compact.afterFinalPop.selected.items, [])

        let owner = [UInt8](repeating: 0x61, count: 32)
        let selected = [UInt8](repeating: 0x62, count: 32)
        let sibling = [UInt8](repeating: 0x63, count: 32)
        let firstRaw = try rawPage(plan: plan, state: binary, digest: binaryDigest,
                                   owner: owner, group: selected, offset: 0)
        let first = try JSONDecoder().decode(Page.self, from: firstRaw)
        XCTAssertEqual(first.abiVersion, 1)
        XCTAssertEqual(first.kind, "list")
        XCTAssertEqual(first.entries.map(\.values), [compact.afterBinaryPush.selected.items[0]])
        XCTAssertEqual(first.entries.map(\.kind), ["opaqueBytes"])
        XCTAssertEqual(first.nextOffset, 1)

        let second = try page(plan: plan, state: binary, digest: binaryDigest,
                              owner: owner, group: selected, offset: 1)
        XCTAssertEqual(second.entries.count, 1, "the empty item is present")
        XCTAssertEqual(second.entries.map(\.values), [compact.afterBinaryPush.selected.items[1]])
        XCTAssertEqual(second.entries.map(\.kind), ["opaqueBytes"])
        XCTAssertNil(second.nextOffset)

        let terminal = try page(plan: plan, state: binary, digest: binaryDigest,
                                owner: owner, group: selected, offset: 2)
        XCTAssertEqual(terminal.entries, [])
        XCTAssertNil(terminal.nextOffset)
        let afterPop = try page(plan: plan, state: popped, digest: poppedDigest,
                                owner: owner, group: selected, offset: 0)
        XCTAssertEqual(afterPop.entries, [])
        XCTAssertNil(afterPop.nextOffset)

        let siblingBefore = try rawPage(plan: plan, state: binary, digest: binaryDigest,
                                        owner: owner, group: sibling, offset: 0)
        let siblingAfter = try rawPage(plan: plan, state: popped, digest: poppedDigest,
                                       owner: owner, group: sibling, offset: 0)
        XCTAssertEqual(siblingAfter, siblingBefore)
        let siblingPage = try JSONDecoder().decode(Page.self, from: siblingBefore)
        XCTAssertEqual(siblingPage.entries.map(\.values), compact.afterBinaryPush.sibling.items)
        XCTAssertEqual(siblingPage.entries.map(\.values), compact.afterFinalPop.sibling.items)
        XCTAssertEqual(siblingPage.entries.map(\.kind), ["opaqueBytes"])
        XCTAssertEqual(siblingPage.entries.map(\.values), [[128, 0, 254]])
        XCTAssertNil(siblingPage.nextOffset)

        XCTAssertThrowsError(try page(plan: plan, state: binary, digest: binaryDigest,
                                      owner: owner, group: [UInt8](repeating: 0x62, count: 31),
                                      groupType: "Bytes<31>", offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertThrowsError(try page(plan: plan, state: binary,
                                      digest: String(repeating: "0", count: 64),
                                      owner: owner, group: selected, offset: 0)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
        }
        XCTAssertEqual(try rawPage(plan: plan, state: binary, digest: binaryDigest,
                                   owner: owner, group: selected, offset: 0), firstRaw)
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func page(plan: Data, state: Data, digest: String, owner: [UInt8], group: [UInt8],
                      groupType: String = "Bytes<32>", offset: Int) throws -> Page {
        try JSONDecoder().decode(Page.self, from: rawPage(
            plan: plan, state: state, digest: digest, owner: owner,
            group: group, groupType: groupType, offset: offset
        ))
    }

    private func rawPage(plan: Data, state: Data, digest: String, owner: [UInt8], group: [UInt8],
                         groupType: String = "Bytes<32>", offset: Int) throws -> Data {
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "payloads",
            "keys": [
                ["type": "Bytes<32>", "value": ["kind": "bytes", "values": owner]],
                ["type": groupType, "value": ["kind": "bytes", "values": group]],
            ],
            "offset": offset,
            "limit": 1,
        ], options: [.sortedKeys])
        return try LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state)
    }

    private struct CompactOracle: Decodable {
        let compact: String
        let runtime: String
        let afterBinaryPush: Observation
        let afterFinalPop: Observation
    }

    private struct Observation: Decodable {
        let selected: ListObservation
        let sibling: ListObservation
    }

    private struct ListObservation: Decodable {
        let items: [[UInt8]]
    }

    private struct Page: Decodable, Equatable {
        let abiVersion: Int
        let kind: String
        let entries: [ByteValue]
        let nextOffset: Int?
    }

    private struct ByteValue: Decodable, Equatable {
        let kind: String
        let values: [UInt8]
    }
}
