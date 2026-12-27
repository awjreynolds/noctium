import CNoctium
import Foundation
import Security

func bundleDescriptor(_ data: Data) throws -> Data {
    struct Directory: Decodable {
        let bundleDirectory: String
    }
    let path: String
    do {
        path = try JSONDecoder().decode(Directory.self, from: data).bundleDirectory
    } catch is DecodingError {
        return data
    }
    guard path.hasPrefix("/tmp/") || path.hasPrefix("/var/"),
          !path.utf8.contains(0), !path.split(separator: "/").contains(".."),
          var json = String(data: data, encoding: .utf8) else { return data }
    let alias = String(path.prefix(4))
    guard let pointer = realpath(alias, nil) else { throw WitnessSession.Failure.bundlePath }
    defer { free(pointer) }
    guard String(cString: pointer) == "/private" + alias else { return data }
    let pattern = #""bundleDirectory"\s*:\s*"(?:\\?/)(?:tmp|var)(?:\\?/)"#
    guard let match = json.range(of: pattern, options: .regularExpression),
          let quote = json[match].lastIndex(of: "\"") else { return data }
    json.insert(contentsOf: "/private", at: json.index(after: quote))
    return Data(json.utf8)
}

private func checkOpen(_ status: Int32) throws {
    guard status != NOCTIUM_NATIVE_OK else { return }
    var code = [UInt8](repeating: 0, count: 64)
    let length = code.withUnsafeMutableBufferPointer { noctium_native_bundle_reason($0.baseAddress, $0.count) }
    if length > 0 {
        throw WitnessSession.Failure.bundle(status: status, reason: String(decoding: code.prefix(length), as: UTF8.self))
    }
    try WitnessSession.check(status)
}

/// Owns one authenticated native target and its source witness invocation. Use serially.
public final class NativeWitness {
    public let targetInfo: Data
    public let session: WitnessSession

    private let chainParameters: Data
    private let parameters: Data
    private var target: UInt64?

    /// The descriptors and begin envelope use the formats in the native and Control C headers.
    /// Provide the exact witness control bytes retained in the authenticated bundle.
    /// `chainParameters` holds the current ledger parameters of the chain that will run the call, in tagged
    /// Ledger 10 encoding. Read them again for each attempt. Empty, malformed or oversized bytes give status 8
    /// before the session exists, so no provider is asked in a call that cannot be proved.
    public init(
        targetDescriptor: Data, initialState: Data, chainParameters: Data, parameters: Data, plan: Data, begin: Data
    ) throws {
        try WitnessSession.check(chainParameters.withBytePointer(noctium_native_check_chain_parameters))
        let targetDescriptor = try bundleDescriptor(targetDescriptor)
        var target: UInt64 = 0
        var result: UInt64 = 0
        try withEntropy { entropy, entropySize in
            let status = targetDescriptor.withBytePointer { descriptor, descriptorSize in
                initialState.withBytePointer { state, stateSize in
                    parameters.withBytePointer { srs, srsSize in
                        noctium_native_witness_target_begin(
                            descriptor, descriptorSize, state, stateSize,
                            srs, srsSize, entropy, entropySize, &target, &result
                        )
                    }
                }
            }
            try checkOpen(status)
        }
        do {
            targetInfo = try takeNativeResult(result)
            var control: UInt64 = 0
            let status = plan.withBytePointer { planBytes, planSize in
                begin.withBytePointer { config, configSize in
                    noctium_control_begin_from_native_target(
                        target, planBytes, planSize, config, configSize, &control
                    )
                }
            }
            try WitnessSession.check(status)
            session = WitnessSession(handle: control)
        } catch {
            _ = noctium_native_target_context_free(target)
            throw error
        }
        self.target = target
        self.chainParameters = chainParameters
        self.parameters = parameters
    }

    deinit {
        if let target { _ = noctium_native_target_context_free(target) }
    }

    /// Consumes the target and completed witness session on success.
    public func prepareProof(descriptor: Data) throws -> NativeProof {
        guard let target else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_HANDLE))
        }
        let control = try session.activeHandle()
        var proof: UInt64 = 0
        try withEntropy { entropy, entropySize in
            let status = descriptor.withBytePointer { bytes, size in
                chainParameters.withBytePointer { chain, chainSize in
                    parameters.withBytePointer { srs, srsSize in
                        noctium_native_begin_from_witness(
                            bytes, size, target, control, chain, chainSize,
                            srs, srsSize, entropy, entropySize, &proof
                        )
                    }
                }
            }
            try checkOpen(status)
        }
        self.target = nil
        session.markConsumed()
        return NativeProof(handle: proof)
    }
}

public final class PreparedCall {
    private let handle: UInt64

    public init(descriptor: Data, inputs: Data, callerParameters: Data, calleeParameters: Data = Data()) throws {
        var session: UInt64 = 0
        let status = descriptor.withBytePointer { options, optionsSize in
            inputs.withBytePointer { args, argsSize in
                callerParameters.withBytePointer { caller, callerSize in
                    calleeParameters.withBytePointer { callee, calleeSize in
                        noctium_native_prepare_call(options, optionsSize, args, argsSize,
                            caller, callerSize, callee, calleeSize, &session)
                    }
                }
            }
        }
        try WitnessSession.check(status)
        handle = session
    }

    public func summary() throws -> Data {
        var result: UInt64 = 0
        try WitnessSession.check(noctium_native_advance(handle, &result))
        return try takeNativeResult(result)
    }

    deinit { _ = noctium_native_free(handle) }
}

/// An authenticated proof session. Local proving runs synchronously on the caller's thread.
public final class NativeProof {
    let handle: UInt64

    /// Prepares an authenticated entrypoint using the plan's declared inputs and initial state.
    /// `chainParameters` holds the current ledger parameters of the chain that will run the call, in tagged
    /// Ledger 10 encoding. Read them again for each attempt. Empty, malformed or oversized bytes give status 8.
    public convenience init(
        descriptor: Data, configuration: Data, chainParameters: Data, parameters: Data
    ) throws {
        let descriptor = try bundleDescriptor(descriptor)
        var session: UInt64 = 0
        try withEntropy { entropy, entropySize in
            let status = descriptor.withBytePointer { options, optionsSize in
                configuration.withBytePointer { inputs, inputsSize in
                    chainParameters.withBytePointer { chain, chainSize in
                        parameters.withBytePointer { srs, srsSize in
                            noctium_native_begin(
                                options, optionsSize, inputs, inputsSize, chain, chainSize,
                                srs, srsSize, entropy, entropySize, &session
                            )
                        }
                    }
                }
            }
            try checkOpen(status)
        }
        self.init(handle: session)
    }

    fileprivate init(handle: UInt64) {
        self.handle = handle
    }

    deinit { _ = noctium_native_free(handle) }

    /// Generates and verifies the native proof before returning the public intent projection.
    public func proveLocally() throws -> Data {
        struct Reply: Codable {
            let abiVersion: Int
            let requestId: UInt64
            let operation: String
            let capability: String
            let profile: String
        }
        var result: UInt64 = 0
        try WitnessSession.check(noctium_native_advance(handle, &result))
        let request = try JSONDecoder().decode(Reply.self, from: takeNativeResult(result))
        let reply = try JSONEncoder().encode(request)
        var payload: UInt64 = 0
        try WitnessSession.check(noctium_native_private_request(handle, &payload))
        defer { _ = noctium_native_private_free(payload) }
        try withEntropy { entropy, size in
            try WitnessSession.check(noctium_native_local_prove(payload, entropy, size, &result))
        }
        let response = try takeNativeResult(result)
        let status = reply.withBytePointer { metadata, metadataSize in
            response.withBytePointer { proof, proofSize in
                noctium_native_resume(handle, metadata, metadataSize, proof, proofSize, &result)
            }
        }
        try WitnessSession.check(status)
        return try takeNativeResult(result)
    }

    public func cancel() throws {
        try WitnessSession.check(noctium_native_cancel(handle))
    }
}

func takeNativeResult(_ token: UInt64, privateResult: Bool = false) throws -> Data {
    try takeResult(
        token,
        length: privateResult ? noctium_native_private_length : noctium_native_result_length,
        copy: privateResult ? noctium_native_private_copy : noctium_native_result_copy,
        free: privateResult ? noctium_native_private_free : noctium_native_result_free
    )
}

func withEntropy<T>(_ body: (UnsafePointer<UInt8>?, Int) throws -> T) throws -> T {
    try withUnsafeTemporaryAllocation(of: UInt8.self, capacity: 32) { bytes in
        let pointer = bytes.baseAddress!
        defer { pointer.update(repeating: 0, count: bytes.count) }
        let status = SecRandomCopyBytes(kSecRandomDefault, bytes.count, pointer)
        guard status == errSecSuccess else { throw WitnessSession.Failure.entropyUnavailable(status) }
        return try body(pointer, bytes.count)
    }
}
