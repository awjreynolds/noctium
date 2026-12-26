import Foundation
import Noctium
import XCTest

final class WitnessChainParametersTests: XCTestCase {
    func testWitnessRefusesUnreadableChainParametersBeforeItsTarget() throws {
        func open(_ chainParameters: Data) throws -> NativeWitness {
            let unreadable = Data("{}".utf8)
            return try NativeWitness(
                targetDescriptor: unreadable, initialState: unreadable,
                chainParameters: chainParameters, parameters: unreadable,
                plan: unreadable, begin: unreadable
            )
        }
        let current = try ChainParameters.fromFile()
        for malformed in ChainParameters.malformed(current) {
            XCTAssertThrowsError(try open(malformed), "\(malformed.count) bytes") {
                XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(8), "\(malformed.count) bytes")
            }
        }
        XCTAssertThrowsError(try open(current)) {
            XCTAssertEqual($0 as? WitnessSession.Failure, .nativeStatus(1), "the target descriptor is refused next")
        }
    }
}
