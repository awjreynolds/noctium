import Foundation
import XCTest

/// Gives the packaged SDK tests their public fixture inside the app container and keeps their
/// output in two files, which qualify-device.py copies back. XCTest creates this class first.
@objc(DeviceCheck)
final class DeviceCheck: NSObject, XCTestObservation {
    override init() {
        super.init()
        do {
            try prepare()
        } catch {
            fatalError("Cannot prepare the device fixture: \(error)")
        }
        XCTestObservationCenter.shared.addTestObserver(self)
    }

    private func prepare() throws {
        let files = FileManager.default
        let documents = try files.url(
            for: .documentDirectory, in: .userDomainMask, appropriateFor: nil, create: true)
        // Separate files keep a system message on stderr from splitting a report line on stdout.
        guard freopen(documents.appendingPathComponent("device-check.out").path, "w", stdout) != nil,
            freopen(documents.appendingPathComponent("device-check.err").path, "w", stderr) != nil
        else { throw CocoaError(.fileWriteUnknown) }
        setvbuf(stdout, nil, _IOLBF, 0)

        let resources = try XCTUnwrap(Bundle(for: DeviceCheck.self).resourceURL)
            .appendingPathComponent("Fixture", isDirectory: true)
        let work = files.temporaryDirectory.appendingPathComponent(
            "device-check-\(UUID().uuidString)", isDirectory: true)
        try files.createDirectory(at: work, withIntermediateDirectories: true)
        try files.copyItem(
            at: resources.appendingPathComponent("srs"), to: work.appendingPathComponent("srs"))
        let target = try Data(contentsOf: resources.appendingPathComponent("target.json"))
        var descriptor = try XCTUnwrap(JSONSerialization.jsonObject(with: target) as? [String: Any])
        descriptor["bundleDirectory"] = try canonicalPath(resources.appendingPathComponent("bundle"))
        try JSONSerialization.data(withJSONObject: descriptor)
            .write(to: work.appendingPathComponent("target.json"))
        setenv("NOCTIUM_SWIFT_PROOF_FIXTURE", work.path, 1)
        setenv(
            "NOCTIUM_SWIFT_CHAIN_PARAMETERS", resources.appendingPathComponent("chain.params").path, 1)
        setenv(
            "NOCTIUM_SWIFT_CROSS_HOST_CORPUS", resources.appendingPathComponent("corpus.json").path, 1)
    }

    private func canonicalPath(_ url: URL) throws -> String {
        guard let path = realpath(url.path, nil) else { throw CocoaError(.fileNoSuchFile) }
        defer { free(path) }
        return String(cString: path)
    }

    func testBundleDidFinish(_ testBundle: Bundle) {
        var info = task_vm_info_data_t()
        var count = mach_msg_type_number_t(
            MemoryLayout<task_vm_info_data_t>.size / MemoryLayout<natural_t>.size)
        let status = withUnsafeMutablePointer(to: &info) { pointer in
            pointer.withMemoryRebound(to: integer_t.self, capacity: Int(count)) {
                task_info(mach_task_self_, task_flavor_t(TASK_VM_INFO), $0, &count)
            }
        }
        if status == KERN_SUCCESS {
            print("NOCTIUM_DEVICE_PEAK_MEMORY \(info.ledger_phys_footprint_peak)")
        }
        fflush(stdout)
    }
}
