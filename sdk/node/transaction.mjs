import { randomBytes } from "node:crypto"
import { setTimeout as delay } from "node:timers/promises"
import { isMainThread } from "node:worker_threads"
import { approvals, preparationInterrupted, transact } from "../typescript/dist/transaction.js"
import { protocolVersions, SdkError } from "../typescript/dist/index.js"

// Worker-only. The injected Rust Localnet owns network policy, signing keys and journal CAS.
// Neither approval callbacks nor the checkpoint store return checked client replies.
export function nativeAttempt({client, localnet, profile, attemptId, contractAddress, event,
  approve, checkpoint, dropSubmitAcknowledgement = false}) {
  if (isMainThread) throw new SdkError("unavailable_capability")
  const decide = approvals(profile, attemptId, approve, contractAddress, event)
  let dropped = false
  async function step(command, signal) {
    let pending = command === "restore" ? client.advance() : client.command(command)
    for (let i = 0; i < 2048; i++) {
      if (signal?.aborted) throw preparationInterrupted
      const request = JSON.parse(pending.toString("utf8"))
      if (request.status !== "need_host") return request
      if (request.profile !== profile || request.abiVersion !== protocolVersions.abiVersion) throw new SdkError("invalid_reply")
      const {operation} = request
      const sign = operation === "approval.sign.v1"
      const fund = operation === "funding.native.v1"
      if (sign || fund) {
        try {
          const approved = command === "prepare" && await decide(request, signal)
          if (!approved) throw new SdkError("signing_refused")
        } catch (error) {
          if (signal?.aborted) throw preparationInterrupted
          client.reportServiceFailure(pending)
          throw error
        }
        if (signal?.aborted) throw preparationInterrupted
      }
      if (operation === "chain.submit.v1") {
        if (command !== "submit") throw new SdkError("invalid_reply")
        if (dropSubmitAcknowledgement && !dropped) {
          dropped = true
          pending = client.resolveWithDroppedSubmitAcknowledgement(pending, localnet)
          continue
        }
      }
      const entropy = (sign || fund) ? randomBytes(32) : Buffer.alloc(0)
      try { pending = client.resolve(pending, localnet, {approveSigning: sign, entropy}) }
      finally { entropy.fill(0) }
    }
    throw new SdkError("provider_failed")
  }
  const driver = {
    profile, attemptId, contractAddress, event, step, wait: () => delay(500),
    async checkpoint(transactionId) {
      const context = client.recoveryContext()
      try { await checkpoint({attemptId, transactionId, contractAddress, event, context}) }
      finally { context.fill(0) }
    }
  }
  return {
    submit: options => transact(driver, undefined, options),
    recover: (transactionId, options) => transact(driver, transactionId, options)
  }
}
