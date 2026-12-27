#if NOCTIUM_LOCALNET
import CNoctium
import Foundation

/// The native SDK's loopback-only development adapter. Supply an empty seed for recovery.
public final class DevelopmentLocalnet {
    let handle: UInt64

    public init(configuration: Data, developmentSeed: Data = Data()) throws {
        var adapter: UInt64 = 0
        let status = configuration.withBytePointer { config, configSize in
            developmentSeed.withBytePointer { seed, seedSize in
                noctium_localnet_open(config, configSize, seed, seedSize, &adapter)
            }
        }
        try WitnessSession.check(status)
        handle = adapter
    }

    deinit { _ = noctium_localnet_free(handle) }

    public func context() throws -> Data {
        var token: UInt64 = 0
        try WitnessSession.check(noctium_localnet_context(handle, &token))
        return try takeNativeResult(token)
    }

    /// Reads a value from the local development journal. Treat the result as private.
    public func privateValue(namespace: String, key: String) throws -> Data {
        let query = try JSONEncoder().encode(["namespace": namespace, "key": key])
        var token: UInt64 = 0
        let status = query.withBytePointer { bytes, size in
            noctium_localnet_private_value(handle, bytes, size, &token)
        }
        try WitnessSession.check(status)
        return try takeNativeResult(token, privateResult: true)
    }
}

public extension NativeProof {
    func startDevelopmentDeployment(descriptor: Data, setup: Data) throws -> DevelopmentTransaction {
        try startDevelopment(kind: 0, descriptor: descriptor, setup: setup)
    }

    /// Starts a call prepared from explicit inputs. Setup is the host's private journal configuration.
    /// The call is proved on the deployment's initial state. Once the deployed contract has any other state,
    /// `prepare` ends as `staleState` and no call from this handle can succeed.
    func startDevelopmentCall(descriptor: Data, setup: Data) throws -> DevelopmentTransaction {
        try startDevelopment(kind: 1, descriptor: descriptor, setup: setup)
    }

    private func startDevelopment(kind: UInt32, descriptor: Data, setup: Data) throws -> DevelopmentTransaction {
        var client: UInt64 = 0
        let status = descriptor.withBytePointer { config, configSize in
            setup.withBytePointer { privacy, privacySize in
                noctium_client_start(handle, kind, config, configSize, privacy, privacySize, &client)
            }
        }
        try WitnessSession.check(status)
        return DevelopmentTransaction(handle: client)
    }

    /// Transfers the staged private writes from the proved witness into the call.
    /// The call is proved on the deployment's initial state. Once the deployed contract has any other state,
    /// `prepare` ends as `staleState` and no call from this handle can succeed.
    func startDevelopmentCall(descriptor: Data) throws -> DevelopmentTransaction {
        var client: UInt64 = 0
        let status = descriptor.withBytePointer { bytes, size in
            noctium_client_start_from_witness(handle, bytes, size, &client)
        }
        try WitnessSession.check(status)
        return DevelopmentTransaction(handle: client)
    }
}

/// The action an application expects its wallet owner to fund and sign.
public struct ApprovalSubject: Equatable, Sendable {
    public enum Event: String, Sendable {
        case call = "Call", deploy = "Deploy", maintain = "Maintain"
    }

    public let profile: String
    public let attemptId: String
    public let contractAddress: String
    public let event: Event
    /// Only a call names an entrypoint.
    public let entrypoint: String?
    public let networkId: String
    /// The policy's fee limit in atomic DUST. This is not a quote.
    public let maxDust: String
    public let intentSha256: String

    public init(
        profile: String, attemptId: String, contractAddress: String, event: Event, entrypoint: String?,
        networkId: String, maxDust: String, intentSha256: String
    ) {
        self.profile = profile
        self.attemptId = attemptId
        self.contractAddress = contractAddress
        self.event = event
        self.entrypoint = entrypoint
        self.networkId = networkId
        self.maxDust = maxDust
        self.intentSha256 = intentSha256
    }
}

/// One funding or signing request from Rust, copied from its pending bytes.
/// Show it to the owner, then pass the same value to `resolve` to approve it.
public struct ApprovalRequest: Equatable, Sendable {
    public enum Operation: String, Sendable {
        case funding = "funding.native.v1", signing = "approval.sign.v1"
    }

    public let operation: Operation
    public let requestId: String
    public let capability: String
    public let subject: ApprovalSubject

    /// Returns nil when the pending request needs no owner decision.
    fileprivate init?(pending: Data) throws {
        let invalid = WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_RESPONSE))
        guard let fields = try JSONSerialization.jsonObject(with: pending) as? [String: Any] else { throw invalid }
        guard let name = fields["operation"] as? String, let operation = Operation(rawValue: name) else { return nil }
        func text(_ key: String) throws -> String {
            guard let value = fields[key] as? String, !value.isEmpty else { throw invalid }
            return value
        }
        guard let event = ApprovalSubject.Event(rawValue: try text("event")) else { throw invalid }
        let entrypoint = event == .call ? try text("entrypoint") : nil
        guard event == .call || fields["entrypoint"] is NSNull else { throw invalid }
        guard let digest = fields["intentSha256"], !(digest is NSNull) else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_MISSING_INTENT_SHA256))
        }
        guard let intentSha256 = digest as? String, intentSha256.utf8.count == 64,
              intentSha256.utf8.allSatisfy({ (48...57).contains($0) || (97...102).contains($0) }) else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH))
        }
        self.operation = operation
        requestId = try text("requestId")
        capability = try text("capability")
        subject = ApprovalSubject(
            profile: try text("profile"), attemptId: try text("attemptId"),
            contractAddress: try text("contractAddress"), event: event, entrypoint: entrypoint,
            networkId: try text("networkId"), maxDust: try text("maxDust"), intentSha256: intentSha256
        )
    }
}

/// Holds clients that Rust refused to detach after their Swift owner was released.
private final class UnreleasedClients: @unchecked Sendable {
    static let shared = UnreleasedClients()
    private let lock = NSLock()
    private var clients: [UInt64] = []

    func add(_ client: UInt64) { lock.withLock { clients.append(client) } }

    func take() -> [UInt64] {
        lock.withLock {
            defer { clients = [] }
            return clients
        }
    }
}

/// Drives an existing Rust transaction state machine. Use serially on a worker.
/// Keep the object until work settles and close succeeds, or recover from durable state.
public final class DevelopmentTransaction {
    public enum Command: String {
        case prepare, submit, observe, commit, cancel, deadline, reload, discard
    }

    /// An ended step that needs its own response from the application.
    /// No private write was committed for any of them.
    public enum Refusal: Hashable, Sendable {
        /// The contract state changed after the call was proved. The wallet was not asked.
        /// A witness or proof handle keeps its initial contract state, so no call from this handle can succeed now.
        /// A call on a later state needs `noctium_client_contract_call_start` or
        /// `noctium_client_contract_witness_start` from the C ABI, which this package does not wrap.
        case staleState
        /// The chain's ledger parameters differ from the ones that the call was proved with. A difference in the
        /// fee prices alone is accepted. The wallet was not asked.
        /// Read the parameters from the chain again and prove a new call.
        case outsideTimeToDismiss
        case chainParametersChanged
        /// The journal holds no such attempt. Do not wait for this attempt.
        /// This says nothing about the chain. If the journal was lost, read the contract state first.
        case noRecord
        /// Another finalized transaction carried this attempt, so it can never land again. It may have failed there.
        /// Read the contract state before deciding what to do. Never repeat the call blindly.
        case includedElsewhere
        /// The call is finalized and took effect. Another transaction also changed the contract after the call
        /// was prepared. Never repeat the call. Keep the journal record, because it holds the staged private
        /// values. Read the contract state and reconcile them.
        case stateSuperseded
        /// The call is finalized, but it failed in part. The fee was taken. `guaranteedPartApplied` is true when
        /// the part before the checkpoint, or token movements, also took effect.
        /// Read the contract state and the balances. Never repeat the call blindly.
        case failedInPart(guaranteedPartApplied: Bool)
        /// Not final. A relay reports that the attempt expired, and Rust could not check that. The transaction may
        /// still land, so a replacement can take effect twice. Observe again. `DevelopmentLocalnet` never reports it.
        case reportedExpired
        /// Final. The attempt can never land. Either the chain adapter reported from the first submission that no
        /// node can have taken it, or its time to live passed and Rust's own complete scan of finalized blocks did
        /// not find it. Prove a new call if it is still needed.
        case rejected
        /// The call was accepted and took effect, but the private store held another revision, so none of the
        /// call's private writes was applied. Never repeat the call. Keep the journal record, because it holds the
        /// staged private values. Read the contract state and reconcile the private state.
        case conflicted

        /// Returns nil for a request, every other finished step and every other error.
        public init?(step: Data) throws {
            let status = try JSONDecoder().decode(Status.self, from: step)
            switch (status.status, status.status == "step_error" ? status.error : status.phase) {
            case ("step_error", "noctium_client_StaleState"): self = .staleState
            case ("step_error", "noctium_client_OutsideTimeToDismiss"): self = .outsideTimeToDismiss
            case ("step_error", "noctium_client_ChainParametersChanged"): self = .chainParametersChanged
            case ("step_error", "noctium_client_NoRecord"): self = .noRecord
            case ("step_error", "noctium_client_IncludedElsewhere"): self = .includedElsewhere
            case ("step_error", "noctium_client_StateSuperseded"): self = .stateSuperseded
            case ("step_error", "noctium_client_FailedInPart"):
                guard let applied = status.guaranteedPartApplied else {
                    throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_RESPONSE))
                }
                self = .failedInPart(guaranteedPartApplied: applied)
            case ("step_error", "noctium_client_ReportedExpired"): self = .reportedExpired
            // Rust journals this phase only when the state at the checkpoint is the one it predicted.
            case ("step_done", "PartiallyAccepted") where status.durableAcknowledged == true:
                self = .failedInPart(guaranteedPartApplied: true)
            case ("step_done", "Rejected") where status.durableAcknowledged == true: self = .rejected
            case ("step_done", "Conflicted") where status.durableAcknowledged == true: self = .conflicted
            default: return nil
            }
        }
    }

    private struct Correlation: Codable {
        let abiVersion: Int
        let requestId: String
        let operation: String
        let capability: String
        let schema: String
        let profile: String
        let intentSha256: String?
    }

    private struct Status: Decodable {
        let status: String
        let operation: String?
        let error: String?
        let phase: String?
        let durableAcknowledged: Bool?
        let guaranteedPartApplied: Bool?
    }

    private var handle: UInt64?

    fileprivate init(handle: UInt64) { self.handle = handle }

    /// Restores one attempt from the journal. Supply the transaction ID saved outside that journal
    /// before submission. If the record holds any other transaction, the first step reports
    /// `noctium_client_Identity` and Rust refuses to act on it.
    public static func recover(
        descriptor: Data, context: Data, expectedTransactionId: String
    ) throws -> DevelopmentTransaction {
        var client: UInt64 = 0
        let status = descriptor.withBytePointer { config, configSize in
            context.withBytePointer { bytes, size in
                Data(expectedTransactionId.utf8).withBytePointer { id, idSize in
                    noctium_client_recover_checked(config, configSize, bytes, size, id, idSize, &client)
                }
            }
        }
        try WitnessSession.check(status)
        return DevelopmentTransaction(handle: client)
    }

    deinit {
        guard let handle, noctium_client_detach(handle) != NOCTIUM_NATIVE_OK else { return }
        UnreleasedClients.shared.add(handle)
    }

    /// Takes back every client that Rust refused to detach when its owner was released.
    /// Settle each one, then close it.
    public static func takeUnreleased() -> [DevelopmentTransaction] {
        UnreleasedClients.shared.take().map(DevelopmentTransaction.init(handle:))
    }

    /// Releases the handle after the runtime confirms it has no unsettled work.
    public func close() throws {
        guard let handle else { return }
        try WitnessSession.check(noctium_client_detach(handle))
        self.handle = nil
    }

    /// Releases the handle, reloading the journal record first when Rust needs to confirm it.
    /// Pending requests fail. Nothing is funded, signed or broadcast. A refusal keeps the handle.
    public func close(using localnet: DevelopmentLocalnet) throws {
        do {
            return try close()
        } catch WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_STATE)) {}
        try settle(result(noctium_client_advance))
        do {
            var pending = try send(.reload)
            for _ in 0..<16 where try Self.operation(of: pending) == "journal.load.v1" {
                pending = try respond(to: pending) { _, request, reply in
                    noctium_localnet_resolve(localnet.handle, request, 0, nil, 0, reply)
                }
            }
            try settle(pending)
            if try JSONDecoder().decode(Status.self, from: pending).error == "noctium_client_NoRecord" {
                _ = try send(.discard)
            }
        } catch {
            // A failed reload leaves the refusal below in charge.
        }
        try close()
    }

    private func settle(_ initial: Data) throws {
        var pending = initial
        for _ in 0..<16 where try Self.operation(of: pending) != nil {
            pending = try respond(to: pending) { _, request, reply in noctium_client_service_failure(request, reply) }
        }
    }

    private static func operation(of pending: Data) throws -> String? {
        let status = try JSONDecoder().decode(Status.self, from: pending)
        return status.status == "need_host" ? status.operation : nil
    }

    public func send(_ command: Command) throws -> Data {
        try result { client, token in
            Data(command.rawValue.utf8).withBytePointer { bytes, size in
                noctium_client_command(client, bytes, size, token)
            }
        }
    }

    public func advance() throws -> Data {
        try result(noctium_client_advance)
    }

    /// Reads the funding or signing request to show the owner. Refuses one for any other action.
    /// Returns nil when the pending request needs no owner decision.
    public func approvalRequest(_ pending: Data, expecting subject: ApprovalSubject) throws -> ApprovalRequest? {
        let pending = pending.ownedCopy()
        guard try advance() == pending else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_RESPONSE))
        }
        guard let request = try ApprovalRequest(pending: pending) else { return nil }
        guard request.subject.intentSha256 == subject.intentSha256 else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH))
        }
        guard request.subject == subject else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_RESPONSE))
        }
        return request
    }

    /// Resolves the exact pending host request. Funding needs the owner's approval of that request.
    /// Signing without approval records a refusal. Other requests accept no approval.
    public func resolve(
        _ pending: Data, using localnet: DevelopmentLocalnet, approving approval: ApprovalRequest? = nil
    ) throws -> Data {
        let pending = pending.ownedCopy()
        let request = try ApprovalRequest(pending: pending)
        if let request, let approval, request.subject.intentSha256 != approval.subject.intentSha256 {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH))
        }
        if approval != nil || request?.operation == .funding {
            guard let request, request == approval else {
                throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_ARGUMENT))
            }
        }
        return try respond(to: pending) { _, request, reply in
            guard let approval else {
                return noctium_localnet_resolve(localnet.handle, request, 0, nil, 0, reply)
            }
            let approve: UInt32 = approval.operation == .signing ? 1 : 0
            return try withEntropy { entropy, size in
                noctium_localnet_resolve(localnet.handle, request, approve, entropy, size, reply)
            }
        }
    }

    public func reportServiceFailure(_ pending: Data) throws -> Data {
        try respond(to: pending.ownedCopy()) { _, request, reply in noctium_client_service_failure(request, reply) }
    }

    /// Persist these private bytes separately before submitting if you need process recovery.
    public func recoveryContext() throws -> Data {
        try result(noctium_client_recovery_context, privateResult: true)
    }

    public func finalizedState() throws -> Data {
        try result(noctium_client_receipt_state)
    }

    public func sealedTransaction() throws -> Data {
        try result(noctium_client_transaction)
    }

    private func activeHandle() throws -> UInt64 {
        guard let handle else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_HANDLE))
        }
        return handle
    }

    private func result(
        _ operation: (UInt64, UnsafeMutablePointer<UInt64>?) -> Int32,
        privateResult: Bool = false
    ) throws -> Data {
        var token: UInt64 = 0
        try WitnessSession.check(operation(try activeHandle(), &token))
        return try takeNativeResult(token, privateResult: privateResult)
    }

    func respond(
        to pending: Data,
        _ service: (String, UInt64, UnsafeMutablePointer<UInt64>?) throws -> Int32
    ) throws -> Data {
        let client = try activeHandle()
        let correlation = try JSONDecoder().decode(Correlation.self, from: pending)
        let metadata = try JSONEncoder().encode(correlation)
        guard try result(noctium_client_advance) == pending else {
            throw WitnessSession.Failure.nativeStatus(Int32(NOCTIUM_NATIVE_INVALID_RESPONSE))
        }
        var request: UInt64 = 0
        var reply: UInt64 = 0
        try WitnessSession.check(noctium_client_request_or_reply(client, &request, &reply))
        if request != 0 {
            defer { _ = noctium_client_service_free(request) }
            try WitnessSession.check(service(correlation.operation, request, &reply))
        }
        return try result { client, token in
            let status = metadata.withBytePointer { bytes, size in
                noctium_client_resume(client, bytes, size, reply, token)
            }
            if status != NOCTIUM_NATIVE_LIMIT { _ = noctium_client_service_free(reply) }
            return status
        }
    }
}

private extension Data {
    /// `Data(bytesNoCopy:)` shares memory with its creator, who could change it between two reads.
    func ownedCopy() -> Data { withUnsafeBytes { Data($0) } }
}
#endif
