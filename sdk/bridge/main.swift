// Checks the Swift transaction bridge against a scripted C client. Run check-swift.sh.
import CNoctium
import Foundation

struct CheckFailure: Error, CustomStringConvertible { let description: String }

func check(_ condition: Bool, _ message: String) throws {
    guard condition else { throw CheckFailure(description: message) }
}

func refuses<T>(_ status: Int, _ message: String, _ body: () throws -> T) throws {
    do { _ = try body() } catch WitnessSession.Failure.nativeStatus(Int32(status)) { return }
    throw CheckFailure(description: "not refused with status \(status): \(message)")
}

let (invalidArgument, invalidState, invalidResponse, limit, invalidChainParameters) = (1, 3, 4, 5, 8)
let expectedId = String(repeating: "b", count: 64)
let otherId = String(repeating: "d", count: 64)
let subject = ApprovalSubject(
    profile: "midnight-ledger-10-zkir-4.0.0-rc.2", attemptId: String(repeating: "a", count: 64),
    contractAddress: String(repeating: "c", count: 64), event: .call, entrypoint: "claim",
    networkId: "undeployed", maxDust: "10000000000000000000000", intentSha256: expectedId
)

func script(refusals: Int32 = 0, _ steps: [[String: Any]]) throws {
    noctium_fake_reset(refusals)
    for step in steps { noctium_fake_step(String(decoding: try JSONSerialization.data(withJSONObject: step), as: UTF8.self)) }
}

func calls() -> [String] {
    String(cString: noctium_fake_calls()).split(separator: "\n").map(String.init)
}

func request(_ operation: String, id: String = "7", _ changes: [String: Any] = [:]) -> [String: Any] {
    var step: [String: Any] = [
        "abiVersion": 1, "status": "need_host", "requestId": id, "operation": operation,
        "capability": "dev.host", "schema": "native.v1", "profile": subject.profile, "hasPrivateArguments": true,
    ]
    if ["funding.native.v1", "approval.sign.v1"].contains(operation) {
        step.merge([
            "attemptId": subject.attemptId, "contractAddress": subject.contractAddress, "event": "Call",
            "entrypoint": "claim", "networkId": subject.networkId, "maxDust": subject.maxDust, "intentSha256": subject.intentSha256,
        ]) { $1 }
    }
    return step.merging(changes) { $1 }
}

func done(_ id: String? = expectedId, _ changes: [String: Any] = [:]) -> [String: Any] {
    var step: [String: Any] = ["status": "step_done", "phase": "Prepared", "durableAcknowledged": true]
    step["transactionId"] = id
    return step.merging(changes) { $1 }
}

nonisolated(unsafe) let localnet = try DevelopmentLocalnet(configuration: Data("{}".utf8))

let refusedChainParameters = ["", "other", String(repeating: "c", count: 1_048_577)]

func opened(chainParameters: String = "chain", descriptor: String = "descriptor") throws -> NativeProof {
    try NativeProof(
        descriptor: Data(descriptor.utf8), configuration: Data("configuration".utf8),
        chainParameters: Data(chainParameters.utf8), parameters: Data("srs".utf8)
    )
}

func started() throws -> DevelopmentTransaction {
    let proof = try opened()
    return try proof.startDevelopmentDeployment(descriptor: Data("{}".utf8), setup: Data("{}".utf8))
}

func recovered(expecting id: String = expectedId) throws -> DevelopmentTransaction {
    try .recover(descriptor: Data("{}".utf8), context: Data("context".utf8), expectedTransactionId: id)
}

func approval(for operation: String) throws -> ApprovalRequest {
    try script([request(operation)])
    let transaction = try started()
    guard let approval = try transaction.approvalRequest(transaction.advance(), expecting: subject) else {
        throw CheckFailure(description: "\(operation) needs no approval")
    }
    return approval
}

struct Table: Decodable {
    struct Decision: Decodable {
        struct Dispatch: Decodable { let approve: Int, entropyBytes: Int }
        let operation: String, decision: String, dispatch: Dispatch?
    }
    struct StepError: Decodable { let error: String, refusal: String?, guaranteedPartApplied: Bool? }
    struct Phase: Decodable { let phase: String, durableAcknowledged: Bool, guaranteedPartApplied: Bool?, refusal: String? }
    let decisions: [Decision], stepErrors: [StepError], observedPhases: [Phase], submittedPhases: [Phase]
}

func checkDecisions(_ rows: [Table.Decision]) throws {
    try check(rows.count == 24, "expected every operation and decision")
    let decisions = [
        "funding": try approval(for: "funding.native.v1"), "signing": try approval(for: "approval.sign.v1"),
    ]
    for row in rows {
        let name = "\(row.operation) with \(row.decision)"
        try script([request(row.operation), done()])
        let transaction = try started()
        let pending = try transaction.advance()
        let resolve = { try transaction.resolve(pending, using: localnet, approving: decisions[row.decision]) }
        guard let dispatch = row.dispatch else {
            try refuses(invalidArgument, name, resolve)
            try check(calls() == ["start"], "\(name) reached the native service")
            continue
        }
        _ = try resolve()
        try check(calls().last == "resolve approve=\(dispatch.approve) entropy=\(dispatch.entropyBytes)", name)
    }
}

func checkRefusals(_ rows: [Table.StepError], _ phases: [Table.Phase]) throws {
    func name(_ refusal: DevelopmentTransaction.Refusal) -> String {
        switch refusal {
        case .staleState: "stale_state"
        case .outsideTimeToDismiss: "outside_time_to_dismiss"
        case .chainParametersChanged: "chain_parameters_changed"
        case .noRecord: "no_record"
        case .includedElsewhere: "included_elsewhere"
        case .stateSuperseded: "state_superseded"
        case .failedInPart: "failed_in_part"
        case .reportedExpired: "reported_expired"
        case .rejected: "rejected"
        case .conflicted: "conflicted"
        }
    }
    func applied(_ refusal: DevelopmentTransaction.Refusal?) -> Bool? {
        guard case .failedInPart(let applied) = refusal else { return nil }
        return applied
    }
    let expected: Set = ["stale_state", "outside_time_to_dismiss", "chain_parameters_changed", "no_record", "included_elsewhere",
                         "state_superseded", "failed_in_part", "reported_expired", "rejected", "conflicted"]
    try check(Set(rows.compactMap(\.refusal) + phases.compactMap(\.refusal)) == expected, "expected a row for every refusal")
    try check(rows.count == 28 && phases.count == 16, "expected every step error and phase")
    for row in rows {
        var step: [String: Any] = ["status": "step_error", "error": row.error]
        step["guaranteedPartApplied"] = row.guaranteedPartApplied
        try script([request("journal.load.v1"), step])
        let transaction = try recovered()
        let pending = try transaction.advance()
        try check(DevelopmentTransaction.Refusal(step: pending) == nil, "a request was read as a refusal")
        let refusal = try DevelopmentTransaction.Refusal(step: transaction.resolve(pending, using: localnet))
        try check(refusal.map(name) == row.refusal && applied(refusal) == row.guaranteedPartApplied, row.error)
    }
    try refuses(invalidResponse, "read a partial failure that does not say what took effect") {
        try DevelopmentTransaction.Refusal(step: JSONSerialization.data(
            withJSONObject: ["status": "step_error", "error": "noctium_client_FailedInPart"]))
    }
    for row in phases {
        let step = try JSONSerialization.data(withJSONObject: [
            "status": "step_done", "phase": row.phase, "durableAcknowledged": row.durableAcknowledged,
        ])
        let refusal = try DevelopmentTransaction.Refusal(step: step)
        try check(refusal.map(name) == row.refusal && applied(refusal) == row.guaranteedPartApplied, "\(row)")
    }
    let finished = try JSONSerialization.data(withJSONObject: ["status": "step_done", "error": rows[0].error])
    try check(DevelopmentTransaction.Refusal(step: finished) == nil, "a finished step was read as a refusal")
}

func checkApprovalIdentity() throws {
    for operation in ["funding.native.v1", "approval.sign.v1"] {
        let shown = try approval(for: operation)
        try check(shown.subject == subject && shown.requestId == "7" && shown.capability == "dev.host"
            && shown.operation.rawValue == operation, "wrong approval contents")
        for (digest, status) in [(nil, 9), (otherId, 10), ("bad", 10)] {
            var changed = request(operation)
            changed["intentSha256"] = digest
            try script([changed, done()])
            let transaction = try started()
            let pending = try transaction.advance()
            try refuses(status, "intent mismatch") { try transaction.approvalRequest(pending, expecting: subject) }
            try refuses(status, "reused approval") { try transaction.resolve(pending, using: localnet, approving: shown) }
            try check(calls() == ["start"], "dispatched a crossed intent")
        }
        let crossings: [[String: Any]] = [
            ["profile": "other"], ["attemptId": otherId], ["contractAddress": otherId], ["entrypoint": "drain"],
            ["event": "Deploy", "entrypoint": NSNull()], ["networkId": "preview"], ["maxDust": "1"],
            ["entrypoint": NSNull()], ["event": "Deploy"], ["event": "Upgrade"], ["maxDust": 1],
            ["networkId": NSNull()], ["contractAddress": ""],
        ]
        for change in crossings {
            try script([request(operation, change), done()])
            let transaction = try started()
            let pending = try transaction.advance()
            try refuses(invalidResponse, "showed a crossed request \(change)") {
                try transaction.approvalRequest(pending, expecting: subject)
            }
            var refused = false
            do { _ = try transaction.resolve(pending, using: localnet, approving: shown) } catch { refused = true }
            try check(refused && calls() == ["start"], "approval covered another request \(change)")
        }
        try script([request(operation, id: "8"), done()])
        let transaction = try started()
        try refuses(invalidArgument, "approval was reused for another request") {
            try transaction.resolve(transaction.advance(), using: localnet, approving: shown)
        }
    }
    try script([request("journal.load.v1")])
    let transaction = try started()
    try check(transaction.approvalRequest(transaction.advance(), expecting: subject) == nil, "a journal read asked the owner")
}

func checkActionsWithoutEntrypoint() throws {
    for event in [ApprovalSubject.Event.deploy, .maintain] {
        let expected = ApprovalSubject(
            profile: subject.profile, attemptId: subject.attemptId, contractAddress: subject.contractAddress,
            event: event, entrypoint: nil, networkId: subject.networkId, maxDust: subject.maxDust,
            intentSha256: subject.intentSha256
        )
        let named = request("approval.sign.v1", ["event": event.rawValue])
        var absent = named
        absent["entrypoint"] = nil
        try script([named.merging(["entrypoint": NSNull()]) { $1 }])
        var transaction = try started()
        try check(transaction.approvalRequest(transaction.advance(), expecting: expected)?.subject == expected,
            "\(event) was not shown")
        for (step, message) in [(named, "names an entrypoint"), (absent, "omits the entrypoint field")] {
            try script([step])
            transaction = try started()
            try refuses(invalidResponse, "\(event) \(message)") {
                try transaction.approvalRequest(transaction.advance(), expecting: expected)
            }
        }
    }
}

nonisolated(unsafe) var rewrite: (() -> Void)?

/// Runs `body` on data backed by memory that becomes `other` inside the next advance call.
func whileChanging<T>(_ bytes: Data, to other: Data, _ body: (Data) throws -> T) throws -> T {
    try check(bytes.count == other.count && bytes != other, "the rewrite needs equal lengths")
    let shared = UnsafeMutableRawBufferPointer.allocate(byteCount: bytes.count, alignment: 1)
    defer { shared.deallocate() }
    shared.copyBytes(from: bytes)
    rewrite = { shared.copyBytes(from: other) }
    noctium_fake_on_advance { rewrite?() }
    let result = try body(Data(bytesNoCopy: shared.baseAddress!, count: shared.count, deallocator: .none))
    try check(shared.elementsEqual(other), "the memory did not change")
    return result
}

/// The caller's memory changes between the approval check and the comparison with Rust's request.
func checkChangedData() throws {
    for operation in ["funding.native.v1", "approval.sign.v1"] {
        let shown = try approval(for: operation)
        try script([request(operation)])
        let approved = try started().advance()
        try script([request(operation, ["entrypoint": "drain"]), done()])
        var transaction = try started()
        let other = try transaction.advance()
        try whileChanging(approved, to: other) { pending in
            try refuses(invalidResponse, "\(operation) approved a request that changed") {
                try transaction.resolve(pending, using: localnet, approving: shown)
            }
        }
        try check(calls() == ["start"], "\(operation) signed a changed request")

        try script([request(operation)])
        transaction = try started()
        let displayed = try whileChanging(transaction.advance(), to: other) {
            try transaction.approvalRequest($0, expecting: subject)
        }
        try check(displayed?.subject == subject, "\(operation) showed a changed request")

        try script([request(operation), ["status": "step_error"]])
        transaction = try started()
        _ = try whileChanging(transaction.advance(), to: other) { try transaction.reportServiceFailure($0) }
        try check(calls().last == "failure", "\(operation) failed a changed request")
    }
}

/// Rust compares the record with this ID. The bridge has to pass it on unchanged.
func checkRecoveredTransaction() throws {
    try script([request("journal.load.v1"), done(), done()])
    try refuses(invalidArgument, "no transaction ID") { try recovered(expecting: "") }
    try refuses(limit, "a long transaction ID") { try recovered(expecting: expectedId + "b") }
    try check(calls().isEmpty, "a refused transaction ID opened a client")
    let transaction = try recovered()
    try check(calls() == ["recover {} context \(expectedId)"], "recovery lost an argument")
    _ = try transaction.resolve(transaction.advance(), using: localnet)
    _ = try transaction.send(.observe)
    _ = try transaction.finalizedState()
    try check(calls().suffix(2) == ["command observe", "read state"], "a recovered client was not driven")
    try transaction.close()
}

func checkProofInputs() throws {
    for path in ["/tmp/a", "/var/mobile/a", #"\/tmp\/a"#, "/tmp/linked/child", "/private/tmp/a", "/tmp/../a"] {
        let descriptor = #"{"ttl":18446744073709551615,"bundleDirectory" : "\#(path)","profile":"\/tmp\/a"}"#
        let original = path.hasPrefix("/private/") || path.contains("..")
        let expected = original ? descriptor : descriptor.replacingOccurrences(
            of: #""bundleDirectory" : ""#, with: #""bundleDirectory" : "/private"#)
        let result = try bundleDescriptor(Data(descriptor.utf8))
        try check(result == Data(expected.utf8), "bundle path or another field changed: " + path)
    }
    print("Swift system aliases preserve descriptor bytes and nested paths")
    try script([])
    _ = try opened()
    _ = try opened(descriptor: #"{"bundleDirectory":"/tmp/a"}"#)
    do {
        _ = try opened(descriptor: "old")
        throw CheckFailure(description: "old bundle accepted")
    } catch WitnessSession.Failure.bundle(status: 1, reason: "invalid_abi") {
        print("Swift bundle refusal invalid_abi")
    }
    try refuses(invalidArgument, "stale bundle error") { try opened(descriptor: "bad") }
    for refused in refusedChainParameters {
        try refuses(invalidChainParameters, "chain parameters of a proof") { try opened(chainParameters: refused) }
    }
}

func checkWitnessInputs() throws {
    func witness(_ chainParameters: String, descriptor: String = "target") throws -> NativeWitness {
        try NativeWitness(
            targetDescriptor: Data(descriptor.utf8), initialState: Data("state".utf8),
            chainParameters: Data(chainParameters.utf8), parameters: Data("srs".utf8),
            plan: Data("plan".utf8), begin: Data("begin".utf8)
        )
    }
    for refused in refusedChainParameters {
        try script([done()])
        try refuses(invalidChainParameters, "chain parameters of a witness") { try witness(refused) }
        try check(calls() == ["check chain parameters"], "a witness opened before its chain parameters were accepted")
    }
    try script([done()])
    _ = try witness("chain", descriptor: #"{"bundleDirectory":"/tmp/a"}"#)
    try script([done()])
    let accepted = try witness("chain")
    let opening = ["check chain parameters", "open target", "open witness"]
    try check(calls() == opening, "a witness was not opened in order")
    _ = try accepted.prepareProof(descriptor: Data("descriptor".utf8))
    try check(calls() == opening + ["prepare proof"], "the proof was not prepared from the witness")
    do {
        _ = try witness("chain", descriptor: "old")
        throw CheckFailure(description: "old target accepted")
    } catch WitnessSession.Failure.bundle(status: 1, reason: "invalid_abi") {
        print("Swift target refusal invalid_abi")
    }
}

func checkClose() throws {
    let reload = ["detach refused", "command reload", "resolve approve=0 entropy=0", "detach"]
    try script(refusals: 1, [done(), request("journal.load.v1"), done()])
    var transaction = try started()
    try transaction.close(using: localnet)
    try check(calls() == ["start"] + reload, "close did not reload")

    let missing = ["status": "step_error", "error": "noctium_client_NoRecord"]
    try script(refusals: 1, [done(), request("journal.load.v1"), missing, done()])
    transaction = try started()
    try transaction.close(using: localnet)
    try check(calls() == ["start"] + reload.dropLast() + ["command discard", "detach"], "missing record")

    for operation in ["chain.submit.v1", "approval.sign.v1", "funding.native.v1", "journal.persist.v1"] {
        try script(refusals: 1, [request(operation), ["status": "step_error"], request("journal.load.v1"), done()])
        transaction = try started()
        try transaction.close(using: localnet)
        try check(calls() == ["start", "detach refused", "failure"] + reload.dropFirst(), "close performed \(operation)")
    }

    try script(refusals: 2, [done(), request("chain.submit.v1"), ["status": "step_error"]])
    transaction = try started()
    try refuses(invalidState, "lost a refused handle") { try transaction.close(using: localnet) }
    try check(!calls().contains { $0.hasPrefix("resolve") }, "close dispatched another request")
    try transaction.close()
    try check(calls().last == "detach", "the refused handle was not retained")
}

func checkUnreleased() throws {
    try script(refusals: 2, [request("journal.load.v1")])
    do { _ = try recovered() }
    var kept = DevelopmentTransaction.takeUnreleased()
    try check(kept.count == 1 && DevelopmentTransaction.takeUnreleased().isEmpty, "a refused detach lost its handle")
    kept = []
    kept = DevelopmentTransaction.takeUnreleased()
    try check(kept.count == 1, "a second refused detach lost its handle")
    try kept[0].close()
    kept = []
    try check(DevelopmentTransaction.takeUnreleased().isEmpty, "a released client was kept")
}

do {
    let table = try JSONDecoder().decode(
        Table.self, from: Data(contentsOf: URL(fileURLWithPath: CommandLine.arguments[1]))
    )
    for operation in ["chain.submit.v1", "journal.persist.v1", "private_state.compare_exchange.v1"] {
        try script([request(operation), done()])
        let transaction = try started()
        let pending = try transaction.advance()
        noctium_fake_limit_resume()
        try refuses(limit, operation) { try transaction.resolve(pending, using: localnet) }
        let resumed = try transaction.resolve(pending, using: localnet)
        try check(resumed != pending && calls().filter { $0.hasPrefix("resolve") }.count == 1, operation)
        print("Swift resumed \(operation) after LIMIT with one dispatch")
    }
    try checkDecisions(table.decisions)
    try checkRefusals(table.stepErrors, table.observedPhases + table.submittedPhases)
    try checkApprovalIdentity()
    try checkActionsWithoutEntrypoint()
    try checkChangedData()
    try checkRecoveredTransaction()
    try checkProofInputs()
    try checkWitnessInputs()
    try checkClose()
    try checkUnreleased()
    print("Swift transaction bridge checks passed")
} catch {
    print("Swift transaction bridge check failed: \(error)")
    exit(1)
}
