import { BrowserClient, type BrowserProvedCall } from "./noctium_witness.js"

const encoder = new TextEncoder()
const decoder = new TextDecoder()
const encode = (value: unknown) => encoder.encode(JSON.stringify(value))
const parse = <T>(bytes: Uint8Array) => JSON.parse(decoder.decode(bytes)) as T
const hex = (bytes: ArrayLike<number>) => Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("")
const workerInstance = hex(crypto.getRandomValues(new Uint8Array(32)))
const sha256 = async (bytes: Uint8Array<ArrayBuffer>) =>
    hex(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)))

function check(condition: unknown, message: string): asserts condition {
    if (!condition) throw new Error(message)
}

type Identity = { attemptId: string, transactionId: string, baseRevision: string, journalDigest: string }
type RecordData = { identity: Identity, phase: string, journal: number[], cas?: Cas }
type Cas = { identity: Identity, revision: string, committed: boolean }
type Attempt = { body: string, digest: string, revision: bigint, bytes: Uint8Array, phase: string }
const maxRevision = 2n ** 64n - 1n

function checkAttemptRevision({revision}: Attempt) {
    check(typeof revision === "bigint" && revision > 0n && revision <= maxRevision,
        "Invalid stored journal revision")
}

type PrivateState = { revision: bigint, values: Record<string, { value: unknown }> }
type Request = {
    operation: string, requestId: string, hasPrivateArguments: boolean,
    expectedRevision?: string | null, immutableDigest?: string, intentSha256?: string,
}
type Transaction = { transaction: string, expectedState: string, afterHeight: string }
type Receipt = {
    blockHash: string, height: string, contractAddress: string, transactionId: string,
    contractStateSha256: string, event: string,
}
type Status = {
    status: string, error?: string, phase?: string, busy: boolean, durableAcknowledged?: boolean,
    attemptId?: string, transactionId?: string, privateCommitted?: boolean, privateAcknowledged?: boolean,
    receipt?: Receipt,
}
type ProofStats = {
    k: number, proofMs: number, publicIntentBytes: number,
    entrypoint: string, profile: string, manifestSha256: string, parametersSha256: string,
}
type Checkpoint = {
    submittedWorkerId: string, brokerDecision: string, declinedDecision: string,
    attemptId: string, recoveryContext: Uint8Array, transactionDigest: string, expectedState: string,
    transactionId: string, deployment: Receipt, proof: ProofStats, declinedBroadcasts: number, broadcasts: number,
}

const phases: Record<string, string[]> = {
    Prepared: ["Prepared", "Persisted", "Submitted", "Cancelled"],
    Persisted: ["Persisted", "Submitted", "Cancelled"],
    Submitted: ["Submitted", "Uncertain", "Accepted", "PartiallyAccepted", "Rejected"],
    Uncertain: ["Submitted", "Uncertain", "Accepted", "PartiallyAccepted", "Rejected"],
    Accepted: ["Accepted", "Committed", "Conflicted"],
    PartiallyAccepted: ["PartiallyAccepted"], Committed: ["Committed"], Conflicted: ["Conflicted"],
    Cancelled: ["Cancelled"], Rejected: ["Rejected"],
}

function sameIdentity(left: Identity, right: Identity) {
    return left.attemptId === right.attemptId && left.transactionId === right.transactionId
        && left.baseRevision === right.baseRevision && left.journalDigest === right.journalDigest
}

function result<T>(request: IDBRequest<T>) {
    return new Promise<T>((resolve, reject) => {
        request.onsuccess = () => resolve(request.result)
        request.onerror = () => reject(new Error("IndexedDB request failed"))
    })
}

export class Journal {
    private constructor(private db: IDBDatabase) {}

    readonly casCounts = { created: 0, cached: 0 }

    static async open(runId: string) {
        check(/^[0-9a-f]{32}$/.test(runId), "Missing browser localnet run identity")
        const request = indexedDB.open("noctium-localnet-" + runId, 1)
        request.onupgradeneeded = () => request.result.createObjectStore("journal")
        return new Journal(await result(request))
    }

    close() {
        this.db.close()
    }

    private async access<T>(
        mode: IDBTransactionMode,
        action: (store: IDBObjectStore) => Promise<T>,
    ) {
        const tx = this.db.transaction("journal", mode, { durability: "strict" })
        const finished = new Promise<void>((resolve, reject) => {
            tx.oncomplete = () => resolve()
            tx.onabort = () => reject(new Error("IndexedDB transaction aborted"))
        })
        try {
            const value = await action(tx.objectStore("journal"))
            await finished
            return value
        } catch (error) {
            try { tx.abort() } catch (closed) {
                if (!(closed instanceof DOMException && closed.name === "InvalidStateError")) throw closed
            }
            await finished.catch(() => {})
            throw error
        }
    }

    read<T>(key: string): Promise<T | undefined> {
        return this.access("readonly", async store => await result(store.get(key)) as T | undefined)
    }

    async saveTransaction(key: "deployment" | "checkpoint" | "acknowledged" | "initialRetry" | "followup" | "callbacks", record: unknown) {
        await this.access("readwrite", async store => { await result(store.add(record, key)) })
    }

    async registerWorker(id: string) {
        await this.access("readwrite", async store => { await result(store.add(id, "worker/" + id)) })
    }

    async checkpoint(checkpoint: Checkpoint) {
        await this.access("readwrite", async store => { await result(store.add(checkpoint, "checkpoint")) })
    }

    async reply(request: Request, bytes: Uint8Array) {
        if (request.operation === "journal.load.v1") {
            const attempt = await this.read<Attempt>("attempt/" + decoder.decode(bytes))
            if (!attempt) return { kind: "absent" }
            check(await sha256(attempt.bytes.slice()) === attempt.digest, "Invalid stored attempt")
            checkAttemptRevision(attempt)
            return { kind: "loaded", revision: attempt.revision.toString(), record: hex(attempt.bytes) }
        }
        const record = parse<RecordData>(bytes)
        const id = "attempt/" + record.identity.attemptId
        const casId = "cas/" + record.identity.attemptId
        const digest = await sha256(bytes.slice())
        let created = false
        let cached = false
        const reply = await this.access("readwrite", async store => {
            const previous = await result(store.get(id)) as Attempt | undefined
            if (previous) checkAttemptRevision(previous)
            const cas = await result(store.get(casId)) as Cas | undefined
            if (request.operation === "journal.persist.v1") {
                const body = request.immutableDigest
                check(body && /^[0-9a-f]{64}$/.test(body) && request.expectedRevision !== undefined,
                    "Missing journal version binding")
                const expected = request.expectedRevision === null ? null : BigInt(request.expectedRevision)
                let revision = 1n
                if (previous) {
                    check(previous.body === body && phases[previous.phase]?.includes(record.phase),
                        "Changed immutable journal or illegal phase")
                    // A lost first acknowledgement leaves the caller with null, never revision zero.
                    const predecessor = previous.revision === 1n ? null : previous.revision - 1n
                    // Only the writer advancing to Submitted receives permission to broadcast.
                    const retry = record.phase !== "Submitted" && expected === predecessor
                    if (previous.digest === digest && (expected === previous.revision || retry)) {
                        check(previous.bytes.length === bytes.length &&
                            previous.bytes.every((byte, i) => byte === bytes[i]), "Changed journal bytes")
                        revision = previous.revision
                    } else {
                        check(expected === previous.revision && previous.revision < maxRevision,
                            "Stale journal revision")
                        revision = previous.revision + 1n
                    }
                } else {
                    check(expected === null && ["Prepared", "Persisted", "Cancelled"].includes(record.phase),
                        "Unexpected first durable phase")
                }
                if (record.phase === "Committed" || record.phase === "Conflicted") {
                    check(cas && record.cas && sameIdentity(cas.identity, record.identity)
                        && sameIdentity(cas.identity, record.cas.identity)
                        && cas.revision === record.cas.revision && cas.committed === record.cas.committed
                        && cas.committed === (record.phase === "Committed"),
                    "Unknown private-state receipt")
                }
                if (previous?.revision !== revision)
                    await result(store.put({ revision, body, digest, bytes, phase: record.phase }, id))
                return { kind: "persisted", identity: record.identity, recordSha256: digest, revision: revision.toString() }
            }
            check(request.operation === "private_state.compare_exchange.v1", "Unknown journal operation")
            if (cas) {
                check(sameIdentity(cas.identity, record.identity), "Crossed private-state receipt")
                cached = true
                return { kind: "cas", ...cas }
            }
            check(previous?.digest === digest && record.phase === "Accepted", "CAS before durable acceptance")
            const journal = parse<{ namespace: string, writes: PrivateState["values"] }>(Uint8Array.from(record.journal))
            const key = "state/" + journal.namespace
            const state = await result(store.get(key)) as PrivateState | undefined
            const revision = state?.revision ?? 0n
            const committed = record.identity.baseRevision === `r${revision}`
            if (committed) {
                check(revision < 2n ** 64n - 1n, "Private state revision exhausted")
                await result(store.put({ revision: revision + 1n, values: { ...state?.values, ...journal.writes } }, key))
            }
            const receipt = { identity: record.identity, revision: `r${committed ? revision + 1n : revision}`, committed }
            await result(store.add(receipt, casId))
            created = true
            return { kind: "cas", ...receipt }
        })
        if (created) this.casCounts.created++
        if (cached) this.casCounts.cached++
        return reply
    }

    // Give the real recovery driver a separate copy with a competing writer.
    // Only the copy starts at r1. Normal recovery still needs to commit at r0.
    async checkStalePrivateRevision(attemptId: string, recover: (copy: Journal) => Promise<void>, submitted?: Attempt) {
        const key = "attempt/" + attemptId
        const original = submitted ?? await this.read<Attempt>(key)
        check(original?.phase === (submitted ? "Submitted" : "Uncertain") && (submitted
            ? submitted.revision === 2n : !await this.read("state/noctium") && !await this.read("cas/" + attemptId)),
        "Expected an uncommitted browser attempt")
        const record = parse<RecordData>(original.bytes)
        check(record.identity.attemptId === attemptId && record.identity.baseRevision === "r0",
            "Unexpected recovery identity")
        const runId = crypto.randomUUID().replaceAll("-", "")
        const copy = await Journal.open(runId)
        const values = { "cache/last": { value: "13" } }
        try {
            await copy.access("readwrite", async store => {
                await result(store.add(submitted ? { ...original, revision: 3n } : original, key))
                await result(store.add({ revision: 1n, values }, "state/noctium"))
            })
            let first: Attempt | undefined
            for (let i = 0; i < 2; i++) {
                await recover(copy)
                const state = await copy.read<PrivateState>("state/noctium")
                const cas = await copy.read<Cas>("cas/" + attemptId)
                const stored = await copy.read<Attempt>(key)
                check(state?.revision === 1n && JSON.stringify(state.values) === JSON.stringify(values),
                    "Stale recovery changed private state")
                check(stored?.phase === "Conflicted" && cas?.committed === false && cas.revision === "r1"
                    && sameIdentity(cas.identity, record.identity) && copy.casCounts.created === 1,
                    "Missing durable private revision conflict")
                if (first) check(first.revision === stored.revision && first.digest === stored.digest,
                    "Retry changed the durable conflict")
                first = stored
            }
        } finally {
            copy.close()
            await result(indexedDB.deleteDatabase("noctium-localnet-" + runId))
        }
        if (submitted) return
        const after = await this.read<Attempt>(key)
        check(after?.revision === original.revision && after.digest === original.digest
            && !await this.read("state/noctium") && !await this.read("cas/" + attemptId),
        "Competing writer affected original attempt")
    }

    async rejectBeforeMutation(attemptId: string) {
        const key = "attempt/" + attemptId
        const original = await this.read<Attempt>(key)
        check(original?.phase === "Accepted" && original.revision > 1n,
            "Missing durable acceptance for rejection checks")
        const record = parse<RecordData>(original.bytes)
        const request = (revision: bigint): Request => ({
            operation: "journal.persist.v1", requestId: "probe", hasPrivateArguments: true,
            expectedRevision: revision.toString(), immutableDigest: original.body,
        })
        const rejects = async (bytes: Uint8Array, revision: bigint, message: string) => {
            try {
                await this.reply(request(revision), bytes)
            } catch (error) {
                check(String(error).includes(message), "Wrong journal rejection: " + String(error))
                return
            }
            throw new Error("Expected journal rejection: " + message)
        }
        await rejects(encode({ ...record, staleProbe: true }), original.revision - 1n,
            "Stale journal revision")
        await rejects(encode({ ...record, phase: "Committed", cas: {
            identity: record.identity, revision: "r999", committed: true,
        } }), original.revision, "Unknown private-state receipt")
        const after = await this.read<Attempt>(key)
        check(after?.revision === original.revision && after.digest === original.digest
            && hex(after.bytes) === hex(original.bytes) && !await this.read("state/noctium")
            && !await this.read("cas/" + attemptId),
        "Rejected journal request changed durable or private state")
        return { status: "refused", reason: "stale-revision",
            expectedRevision: (original.revision - 1n).toString(), actualRevision: after.revision.toString() }
    }

    async rejectMismatchedReceipt(attemptId: string) {
        const key = "attempt/" + attemptId
        const original = await this.read<Attempt>(key)
        const cas = await this.read<Cas>("cas/" + attemptId)
        const state = await this.read<PrivateState>("state/noctium")
        check(original?.phase === "Committed" && cas?.committed && state?.revision === 1n,
            "Missing committed receipt for effect mismatch")
        const record = parse<RecordData>(original.bytes)
        check(record.cas && sameIdentity(record.cas.identity, cas.identity),
            "Committed record lost its private-state receipt")
        const forged = encode({ ...record, cas: { ...record.cas, committed: false } })
        try {
            await this.reply({ operation: "journal.persist.v1", requestId: "probe",
                hasPrivateArguments: true, immutableDigest: original.body,
                expectedRevision: original.revision.toString() }, forged)
            throw new Error("Mismatched receipt effects were accepted")
        } catch (error) {
            check(String(error).includes("Unknown private-state receipt"),
                "Wrong receipt-effect rejection: " + String(error))
        }
        const after = await this.read<Attempt>(key)
        const stateAfter = await this.read<PrivateState>("state/noctium")
        check(after?.revision === original.revision && after.digest === original.digest
            && hex(after.bytes) === hex(original.bytes) && stateAfter?.revision === state.revision
            && stateAfter.values["cache/last"]?.value === state.values["cache/last"]?.value,
        "Mismatched receipt changed durable or private state")
    }
}

type DriveOptions = {
    approve: boolean, intentSha256?: string,
    requests?: string[],
    signing?: string[],
    transaction?: (operation: string, transaction: Transaction) => Promise<void>,
    lostBroadcast?: () => Promise<never>,
    alter?: (reply: ProviderReply) => ProviderReply,
}

type ProviderReply = {
    kind: string, status?: string, chainParameters?: string, receipt?: { contractState: number[] },
}

export async function providerReply(operation: string, transaction?: Transaction, bytes?: Uint8Array,
    approval = false): Promise<ProviderReply> {
    const response = await fetch("./provider", {
        method: "POST",
        mode: "same-origin",
        redirect: "error",
        cache: "no-store",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ operation, transaction,
            privatePayload: bytes?.byteLength ? hex(bytes) : undefined,
            approved: approval ? true : undefined }),
    })
    check(response.ok, "Localnet provider failed: " + operation)
    return await response.json()
}

/** Read the chain's current ledger parameters. Call it again for every attempt. */
export async function chainParameters() {
    const { kind, chainParameters: encoded } = await providerReply("chain.parameters.v1")
    check(kind === "parameters" && encoded !== undefined && /^(?:[0-9a-f]{2})+$/.test(encoded),
        "Malformed chain parameters")
    return Uint8Array.from(encoded.match(/../g) ?? [], byte => parseInt(byte, 16))
}

async function drive(client: BrowserClient, journal: Journal, options: DriveOptions, command?: string) {
    if (command) client.command(command)
    for (let step = 0; step < 64; step++) {
        const status = parse<Status>(client.poll())
        const metadata = client.request()
        if (!metadata.byteLength) {
            if (!status.busy) return status
            continue
        }
        const request = parse<Request>(metadata)
        options.requests?.push(request.operation)
        const wallet = request.operation === "funding.native.v1" || request.operation === "approval.sign.v1"
        if (wallet) {
            check(request.intentSha256 && options.intentSha256, "missing_intent_sha256")
            check(request.intentSha256 === options.intentSha256, "intent_sha256_mismatch")
        }
        const bytes = request.hasPrivateArguments ? client.privateRequest() : new Uint8Array()
        try {
            let reply: unknown
            if (request.operation.startsWith("journal.") || request.operation === "private_state.compare_exchange.v1") {
                reply = await journal.reply(request, bytes)
            } else if (request.operation === "approval.sign.v1" && !options.approve) {
                reply = { kind: "failure" }
            } else {
                const transport = client.transactionRequest()
                const transaction = transport.byteLength ? parse<Transaction>(transport) : undefined
                if (transaction) await options.transaction?.(request.operation, transaction)
                const approval = request.operation === "funding.native.v1" || request.operation === "approval.sign.v1"
                const answer = await providerReply(request.operation, transaction, bytes, approval)
                if (options.lostBroadcast && request.operation === "chain.submit.v1") {
                    check(answer.kind === "submitted" && answer.status === "broadcast", "Call broadcast failed")
                    await options.lostBroadcast()
                }
                reply = options.alter ? options.alter(answer) : answer
            }
            if (request.operation === "approval.sign.v1" && options.signing) {
                const kind = (reply as ProviderReply).kind
                check(kind === "signed" || kind === "failure", "Unexpected signing outcome")
                options.signing.push(kind === "signed" ? "approve" : "deny")
            }
            const replyBytes = encode(reply)
            try { client.complete(request.requestId, replyBytes, wallet ? options.intentSha256 : undefined) } finally { replyBytes.fill(0) }
        } finally {
            bytes.fill(0)
        }
    }
    throw new Error("Browser client command exceeded its request bound")
}

function phase(status: Status, expected: string) {
    check(status.status === "step_done" && status.phase === expected,
        "Expected client phase " + expected + ": " + JSON.stringify(status))
}

async function descriptor() {
    const response = await fetch("./client.json")
    check(response.ok, "Missing pinned localnet client descriptor")
    return new Uint8Array(await response.arrayBuffer())
}

async function finalized(client: BrowserClient, journal: Journal, options: DriveOptions,
    allowCommitted = false) {
    const deadline = Date.now() + 90_000
    while (Date.now() < deadline) {
        const status = await drive(client, journal, options, "observe")
        check(status.status === "step_done", "The reported finality did not match the attempt")
        if (status.receipt) {
            check(status.phase === "AwaitingCas" || allowCommitted && status.phase === "Committed",
                "Unexpected finalized client phase: " + JSON.stringify(status))
            return status.receipt
        }
        await new Promise(resolve => setTimeout(resolve, 300))
    }
    throw new Error("Timed out waiting for localnet finality")
}

export async function refuseAlteredState(client: BrowserClient, journal: Journal, options: DriveOptions,
    attemptId: string, refusal?: (error: string) => void) {
    const key = "attempt/" + attemptId
    const before = await journal.read<Attempt>(key)
    let altered = 0
    const alter = (reply: ProviderReply) => {
        if (reply.status !== "finalized") return reply
        const state = reply.receipt?.contractState.slice()
        check(state?.length, "Finalized observation has no contract state")
        state.push(state.pop()! ^ 1)
        altered++
        return { ...reply, receipt: { ...reply.receipt, contractState: state } }
    }
    const deadline = Date.now() + 90_000
    while (Date.now() < deadline) {
        const status = await drive(client, journal, { ...options, alter }, "observe")
        if (!altered) {
            check(status.status === "step_done" && !status.receipt, "Unexpected pending observation")
            await new Promise(resolve => setTimeout(resolve, 300))
            continue
        }
        const after = await journal.read<Attempt>(key)
        check(altered === 1 && status.status === "step_error" && status.error === "noctium_client_Receipt"
            && !status.receipt, "Altered finalized state was accepted")
        check(before && after?.revision === before.revision && after.digest === before.digest
            && !await journal.read("state/noctium") && !await journal.read("cas/" + attemptId),
        "Altered finalized state changed durable or private state")
        refusal?.(status.error)
        return true
    }
    throw new Error("Timed out waiting for a finalized observation")
}

export async function submitLocalnet(proved: BrowserProvedCall, runId: string, attemptId: string, proof: ProofStats,
    lostBroadcast?: () => Promise<never>) {
    const nativeDescriptor = await descriptor()
    const manifest = await (await fetch("./bundle/manifest.json")).arrayBuffer()
    check(await sha256(new Uint8Array(manifest)) === proof.manifestSha256, "Changed recovery manifest")
    const entries = parse<{ entries: {role: string, sha256: string}[] }>(new Uint8Array(manifest)).entries
    const measured = { ...proof, verifierKeySha256: entries.find(row => row.role === "verifierKey")?.sha256,
        circuitSha256: entries.find(row => row.role === "circuit")?.sha256 }
    const journal = await Journal.open(runId)
    try {
        const setup = encode({ hostContext: {
            protocolVersion: 1, namespace: "deployment", baseRevision: "r0",
            attemptId: hex(crypto.getRandomValues(new Uint8Array(32))),
            capabilities: [{ id: "setup", namespace: "deployment", keyPrefix: "cache/",
                operations: ["private_state.compare_exchange.v1"] }],
            operations: [], providers: [], commitCapability: "setup",
        }, stages: [] })
        const deploy = proved.startDeploymentClient(nativeDescriptor, setup)
        let deployment: Receipt
        try {
            const intentSha256 = proved.deploymentIntentSha256()
            check(intentSha256 && /^[0-9a-f]{64}$/.test(intentSha256), "Missing deployment intent")
            const approve = { approve: true, intentSha256 }
            phase(await drive(deploy, journal, approve, "prepare"), "Prepared")
            phase(await drive(deploy, journal, approve, "submit"), "Submitted")
            deployment = await finalized(deploy, journal, approve)
            check(deployment.event === "Deploy", "Wrong deployment receipt")
            phase(await drive(deploy, journal, approve, "commit"), "Committed")
        } finally {
            deploy.free()
        }

        const intentSha256 = proved.intentSha256()
        const call = proved.startCallClient(nativeDescriptor)
        try {
            const requests: string[] = []
            const signing: string[] = []
            const denied = await drive(call, journal, { approve: false, intentSha256, requests, signing }, "prepare")
            check(denied.status === "step_error" && requests.at(-1) === "approval.sign.v1"
                && !requests.includes("chain.submit.v1") && !requests.includes("private_state.compare_exchange.v1")
                && !await journal.read("attempt/" + attemptId) && !await journal.read("state/noctium"),
            "Declined approval submitted or changed private state")

            const prepared = await drive(call, journal, { approve: true, intentSha256, signing }, "prepare")
            phase(prepared, "Prepared")
            const [declinedDecision, brokerDecision] = signing
            check(signing.length === 2 && declinedDecision === "deny" && brokerDecision === "approve",
                "Missing refusal or signed retry")
            const transactionId = prepared.transactionId
            check(transactionId, "Missing prepared transaction ID")
            const broadcasts: Transaction[] = []
            const recoveryContext = call.recoveryContext()
            try {
                const submitted = await drive(call, journal, {
                    approve: true,
                    ...(lostBroadcast ? { lostBroadcast } : {}),
                    transaction: async (operation, binding) => {
                        check(operation === "chain.submit.v1" && broadcasts.length === 0, "Unexpected transaction request")
                        broadcasts.push(binding)
                        await journal.checkpoint({ submittedWorkerId: workerInstance, attemptId, recoveryContext, transactionId,
                            brokerDecision, declinedDecision,
                            broadcasts: broadcasts.length, declinedBroadcasts: requests.filter(op => op === "chain.submit.v1").length,
                            transactionDigest: await sha256(encoder.encode(binding.transaction)),
                            expectedState: binding.expectedState, deployment, proof: measured })
                    },
                }, "submit")
                phase(submitted, "Submitted")
                check(submitted.transactionId === transactionId && submitted.durableAcknowledged && call.detachable(),
                    "Missing durable submission acknowledgement")
                check(!await journal.read("state/noctium"), "Private state committed before finality")
                const [transaction] = broadcasts
                check(transaction, "Missing broadcast")
                const beforeRestart = await providerReply("chain.observe.v1", transaction)
                check(beforeRestart.kind === "observed" && beforeRestart.status === "pending",
                    "Call finalized before the browser restart checkpoint")
            } finally {
                recoveryContext.fill(0)
            }
        } finally {
            call.free()
        }
        return { restart: true }
    } finally {
        journal.close()
    }
}

export async function resumeLocalnet(runId: string) {
    const report = await recoverTransaction(runId)
    return { ...report, result: 14, localnet: { ...report.localnet, pendingBeforeRestart: true } }
}

export async function recoverTransaction(runId: string) {
    const nativeDescriptor = await descriptor()
    const journal = await Journal.open(runId)
    try {
        const checkpoint = await journal.read<Checkpoint>("checkpoint")
        check(checkpoint, "Missing durable browser checkpoint")
        let call: BrowserClient
        try {
            call = BrowserClient.recover(
                nativeDescriptor, checkpoint.recoveryContext, checkpoint.transactionId)
        } finally {
            checkpoint.recoveryContext.fill(0)
        }
        try {
            const requests: string[] = []
            const observe = {
                approve: false, requests,
                transaction: async (operation: string, binding: Transaction) => {
                    check(operation === "chain.observe.v1"
                        && await sha256(encoder.encode(binding.transaction)) === checkpoint.transactionDigest
                        && binding.expectedState === checkpoint.expectedState, "Recovered transaction changed")
                },
            }
            const restored = await drive(call, journal, observe)
            phase(restored, "Submitted")
            check(restored.transactionId === checkpoint.transactionId && requests[0] === "journal.load.v1",
                "Worker did not recover the submitted attempt")
            let reason: string | undefined
            const alteredStateRefused = await refuseAlteredState(call, journal, observe, checkpoint.attemptId,
                error => { if (error === "noctium_client_Receipt") reason = "finalized-state-mismatch" })
            const privateCommitsBeforeFinality = journal.casCounts.created
            const receipt = await finalized(call, journal, observe)
            const exactState = hex(call.receiptState()) === checkpoint.expectedState
            check(receipt.transactionId === checkpoint.transactionId && receipt.event === "Call"
                && receipt.contractAddress === checkpoint.deployment.contractAddress
                && BigInt(receipt.height) > BigInt(checkpoint.deployment.height)
                && exactState,
            "Finalized state or receipt identity differs from the proved call")
            check(!await journal.read("state/noctium"), "Private state committed before acceptance handling")
            let stores = 0
            for (; stores < 2; stores++) {
                const committed = await drive(call, journal, observe, "commit")
                phase(committed, "Committed")
                check(committed.privateCommitted && committed.privateAcknowledged, "Private write was not acknowledged")
                const state = await journal.read<PrivateState>("state/noctium")
                check(state?.revision === 1n && state.values["cache/last"]?.value === "14",
                    "Wrong private-state value or duplicate write")
            }
            const privateCommits = requests.filter(
                operation => operation === "private_state.compare_exchange.v1").length
            check(!requests.includes("chain.submit.v1") && privateCommits === 1,
                "Restart repeated broadcast or private CAS")
            const { policy } = parse<{ policy: { maxDust: string } }>(nativeDescriptor)
            return { passed: true, callbacks: 5, ...checkpoint.proof,
                submittedWorkerId: checkpoint.submittedWorkerId, recoveredWorkerId: workerInstance,
                localnet: { deployment: checkpoint.deployment, receipt, approvalDenied: checkpoint.declinedDecision === "deny",
                    approval: { brokerDecision: checkpoint.brokerDecision, declinedDecision: checkpoint.declinedDecision,
                        declinedBroadcasts: checkpoint.declinedBroadcasts, privateCommitsBeforeFinality },
                    alteredStateRefusal: { reason, privateCommits: privateCommitsBeforeFinality },
                    submittedSha256: checkpoint.transactionId, recoveredSha256: restored.transactionId,
                    alteredStateRefused, maxDust: policy.maxDust, recoveredWithoutReproof: requests[0] === "journal.load.v1" && restored.transactionId === receipt.transactionId,
                    broadcasts: checkpoint.broadcasts, privateCommits, storeRetries: stores - 1, exactState } }
        } finally {
            call.free()
        }
    } finally {
        journal.close()
    }
}

function gate(workerId: string, stage: "ready" | "stale", command: "commit" | "recover") {
    self.postMessage({ stage, workerId })
    return new Promise<void>((resolve, reject) => {
        const timeout = setTimeout(() => {
            self.removeEventListener("message", receive)
            reject(new Error("Timed out waiting for browser race gate: " + command))
        }, 60_000)
        function receive(event: MessageEvent) {
            if (event.data?.command !== command) return
            clearTimeout(timeout)
            self.removeEventListener("message", receive)
            resolve()
        }
        self.addEventListener("message", receive)
    })
}

export async function raceLocalnet(runId: string, workerId: string) {
    check(workerId === "a" || workerId === "b", "Missing browser race worker identity")
    const nativeDescriptor = await descriptor()
    const journal = await Journal.open(runId)
    try {
        const checkpoint = await journal.read<Checkpoint>("checkpoint")
        check(checkpoint, "Missing durable browser checkpoint")
        const requests: string[] = []
        let sealedAfterSha256 = ""
        let cachedSha256: string | undefined
        let cachedBroadcasts = 0
        let cachedPrivateCommits = 0
        let storeRetries = 0
        const observe = {
            approve: false, requests,
            transaction: async (operation: string, binding: Transaction) => {
                sealedAfterSha256 = await sha256(encoder.encode(binding.transaction))
                check(operation === "chain.observe.v1"
                    && sealedAfterSha256 === checkpoint.transactionDigest
                    && binding.expectedState === checkpoint.expectedState,
                "Recovered sealed transaction bytes changed")
            },
        }
        const recoveryContext = checkpoint.recoveryContext.slice()
        const recover = () => BrowserClient.recover(
            nativeDescriptor, recoveryContext, checkpoint.transactionId)
        checkpoint.recoveryContext.fill(0)
        let call: BrowserClient | null = null
        let receipt: Receipt
        let stale = false
        let reloadedFromCachedReceipt = false
        try {
            call = recover()
            const loaded = await drive(call, journal, observe)
            check(loaded.status === "step_done" && loaded.attemptId
                && loaded.transactionId === checkpoint.transactionId
                && requests[0] === "journal.load.v1", "Competing worker did not load the same attempt")
            receipt = await finalized(call, journal, observe)
            check(receipt.transactionId === checkpoint.transactionId && receipt.event === "Call"
                && receipt.contractAddress === checkpoint.deployment.contractAddress
                && hex(call.receiptState()) === checkpoint.expectedState,
            "Competing worker accepted a different final state")
            const staleWriter = workerId === "a" ? await journal.rejectBeforeMutation(loaded.attemptId) : undefined
            check(!await journal.read("state/noctium"), "Private state changed before commit gate")
            await journal.registerWorker(workerId)
            await gate(workerId, "ready", "commit")
            const workerIds = await Promise.all(["a", "b"].map(id => journal.read<string>("worker/" + id)))
            check(workerIds[0] === "a" && workerIds[1] === "b", "Missing competing worker")
            try {
                const committed = await drive(call, journal, observe, "commit")
                phase(committed, "Committed")
                check(committed.privateCommitted && committed.privateAcknowledged,
                    "Competing worker did not acknowledge private state")
            } catch (error) {
                const reason = String(error)
                check(reason.includes("Stale journal revision")
                    || reason.includes("Changed immutable journal or illegal phase"),
                    "Unexpected competing commit failure: " + String(error))
                stale = true
                call.free()
                call = null
                await gate(workerId, "stale", "recover")
                call = recover()
                const loadedAfterRace = await drive(call, journal, observe)
                phase(loadedAfterRace, "Committed")
                const before = journal.casCounts.created
                const offset = requests.length
                const recoveredReceipt = await finalized(call, journal, observe, true)
                check(hex(encode(recoveredReceipt)) === hex(encode(receipt)),
                    "Reload changed the finalized receipt bytes")
                const committed = await drive(call, journal, observe, "commit")
                phase(committed, "Committed")
                check(committed.privateCommitted && committed.privateAcknowledged,
                    "Cached private-state receipt did not recover")
                storeRetries++
                cachedSha256 = recoveredReceipt.transactionId
                cachedBroadcasts += requests.slice(offset).filter(op => op === "chain.submit.v1").length
                cachedPrivateCommits += journal.casCounts.created - before
                reloadedFromCachedReceipt = true
            }
            const state = await journal.read<PrivateState>("state/noctium")
            const cas = await journal.read<Cas>("cas/" + loaded.attemptId)
            const attempt = await journal.read<Attempt>("attempt/" + loaded.attemptId)
            check(state?.revision === 1n && state.values["cache/last"]?.value === "14"
                && cas?.committed && cas.revision === "r1" && attempt
                && sameIdentity(cas.identity, parse<RecordData>(attempt.bytes).identity),
            "Competing workers changed private state more than once")
            if (journal.casCounts.created === 1) await journal.rejectMismatchedReceipt(loaded.attemptId)
            if (journal.casCounts.cached > 0 || workerId === "a") {
                const reloaded = await drive(call, journal, observe, "reload")
                phase(reloaded, "Committed")
                const before = journal.casCounts.created
                const offset = requests.length
                const recoveredReceipt = await finalized(call, journal, observe, true)
                check(hex(encode(recoveredReceipt)) === hex(encode(receipt)),
                    "Cached worker reload changed the finalized receipt bytes")
                const committed = await drive(call, journal, observe, "commit")
                phase(committed, "Committed")
                check(committed.privateCommitted && committed.privateAcknowledged
                    && (await journal.read<PrivateState>("state/noctium"))?.revision === 1n,
                "Cached worker reload changed the private revision")
                storeRetries++
                cachedSha256 = recoveredReceipt.transactionId
                cachedBroadcasts += requests.slice(offset).filter(op => op === "chain.submit.v1").length
                cachedPrivateCommits += journal.casCounts.created - before
                reloadedFromCachedReceipt ||= journal.casCounts.cached > 0 && journal.casCounts.created === 0
            }
            check(!requests.includes("chain.submit.v1"), "Competing worker repeated the original broadcast")
            check(cachedBroadcasts === 0 && cachedPrivateCommits === 0, "Cached recovery repeated a write")
            return { passed: true, workerId, workerIds, broadcasts: checkpoint.broadcasts, staleWriter, sealedAfterSha256, cachedSha256,
                cachedBroadcasts, cachedPrivateCommits, storeRetries, submittedSha256: checkpoint.transactionId, deployment: checkpoint.deployment,
                receipt, receiptSha256: await sha256(encode(receipt)),
                transactionDigest: checkpoint.transactionDigest, privateRevision: "r1",
                casCreated: journal.casCounts.created, casCached: journal.casCounts.cached,
                stale, reloadedFromCachedReceipt, rejectionChecks: workerId === "a",
                mismatchedReceiptRejected: journal.casCounts.created === 1,
                ...checkpoint.proof }
        } finally {
            call?.free()
            recoveryContext.fill(0)
        }
    } finally {
        journal.close()
    }
}
