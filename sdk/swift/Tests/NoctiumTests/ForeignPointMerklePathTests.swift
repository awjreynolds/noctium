import CryptoKit
import Foundation
import Noctium
import XCTest

final class ForeignPointMerklePathTests: XCTestCase {
    private let planDigest = "201a5ebd7b61427d0b8b88179135146195be2cda89f9f142fc1d5b80f52a5084"
    private let stateDigest = "fcf23529bf18e87872137e8b3370801aadafac3d2691d033aa4b4eefe7be1873"
    private let compactDigest = "0a86d7267fbd23a16573d8118e62c8561ad980c73872c3b14a938321979d4468"
    private let expectedRoot = "17865294659918532450170579375912081156927611529862550924677711585931925144957"
    private let generator = Array(Data(hex: "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"))

    func testPackagedSecp256k1MerklePath() throws {
        let root = try XCTUnwrap(Bundle.module.resourceURL?.appendingPathComponent("Fixtures/ForeignPointMerklePath"))
        let plan = try pinned("plan.impact.json", digest: planDigest, in: root)
        let state = try pinned("append.state", digest: stateDigest, in: root)
        let oracle = try JSONDecoder().decode([Vector].self,
            from: pinned("compact.json", digest: compactDigest, in: root))
        let vector = try XCTUnwrap(oracle.first { $0.leaf.type == "Secp256k1Point" && $0.leaf.bytes == generator })
        XCTAssertEqual(vector.root, expectedRoot)

        let expectedSteps = [Step(sibling: "0", goesLeft: true), Step(sibling: "0", goesLeft: true)]
        for index in ["0", nil] {
            let found = try page(plan: plan, state: state, digest: stateDigest, leaf: generator, index: index)
            XCTAssertEqual(found.abiVersion, 1)
            XCTAssertEqual(found.kind, "merklePath")
            XCTAssertEqual(found.snapshotRoot, expectedRoot)
            XCTAssertEqual(found.candidateRoot, expectedRoot)
            XCTAssertEqual(found.steps, expectedSteps)
        }

        let identity = try page(plan: plan, state: state, digest: stateDigest,
                                leaf: [UInt8](repeating: 0, count: 33), index: nil)
        XCTAssertEqual(identity.snapshotRoot, expectedRoot)
        XCTAssertNil(identity.candidateRoot)
        XCTAssertNil(identity.steps)

        for (leaf, digest) in [
            (Array(generator.prefix(32)), stateDigest),
            (generator, String(repeating: "0", count: 64)),
        ] {
            XCTAssertThrowsError(try page(plan: plan, state: state, digest: digest, leaf: leaf, index: nil)) {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1))
            }
        }
        XCTAssertEqual(try page(plan: plan, state: state, digest: stateDigest,
                                leaf: generator, index: "0").steps, expectedSteps)
    }

    private func pinned(_ name: String, digest: String, in root: URL) throws -> Data {
        let data = try Data(contentsOf: root.appendingPathComponent(name))
        XCTAssertEqual(SHA256.hash(data: data).map { String(format: "%02x", $0) }.joined(), digest)
        return data
    }

    private func page(plan: Data, state: Data, digest: String, leaf: [UInt8], index: String?) throws -> Path {
        var merklePath: [String: Any] = ["leaf": ["kind": "foreign", "type": "Secp256k1Point", "bytes": leaf]]
        if let index { merklePath["index"] = index }
        let request = try JSONSerialization.data(withJSONObject: [
            "abiVersion": 1,
            "planSha256": planDigest,
            "stateSha256": digest,
            "name": "k1PointTree",
            "keys": [],
            "merklePath": merklePath,
        ], options: [.sortedKeys])
        return try JSONDecoder().decode(Path.self,
            from: LedgerSnapshot.collectionPage(request: request, plan: plan, snapshot: state))
    }

    private struct Vector: Decodable {
        struct Leaf: Decodable {
            let type: String?
            let bytes: [UInt8]?
        }
        let leaf: Leaf
        let root: String
    }

    private struct Step: Decodable, Equatable {
        let sibling: String
        let goesLeft: Bool
    }

    private struct Path: Decodable {
        let abiVersion: Int
        let kind: String
        let snapshotRoot: String
        let candidateRoot: String?
        let steps: [Step]?
    }
}

private extension Data {
    init(hex: String) {
        self.init(stride(from: 0, to: hex.count, by: 2).map {
            UInt8(hex[hex.index(hex.startIndex, offsetBy: $0)..<hex.index(hex.startIndex, offsetBy: $0 + 2)], radix: 16)!
        })
    }
}
