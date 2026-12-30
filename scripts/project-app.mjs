import { openProject } from "../sdk/node/project.mjs"
import { assemble, cache, client, compile, profile } from "./project-build.ts"
import { createHash } from "node:crypto"
import { mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs"
import { join } from "node:path"
import { setTimeout as delay } from "node:timers/promises"
import { scratch } from "./project-host.ts"

function sameSource(expected, actual) {
  if (!expected || actual !== expected) throw Error("Restore Contract.lean or rebuild the generated client.")
}

export function projectHost(project, approve, session = openProject({ project, client, parameters: cache })) {
  const approvals = new Map()
  return async request => {
    const { callId, binding, source } = request
    if (request.action === "read") {
      if (!callId) return session.read()
      try {
        const view = await session.read()
        const approvedTransaction = approvals.get(callId)
        approvals.delete(callId)
        return { ...view, approvedTransaction }
      } catch (error) {
        if (error.message.startsWith("Unsettled attempt.")) await delay(1000)
        else approvals.delete(callId)
        throw error
      }
    }
    if (binding.profile !== profile) throw Error("Rebuild for the local project profile.")
    if (request.action === "deploy") {
      mkdirSync(scratch, { recursive: true })
      const work = mkdtempSync(join(scratch, "project-app-"))
      try {
        const compiled = await compile(project, work, copied =>
          sameSource(source, createHash("sha256").update(readFileSync(copied)).digest("hex")))
        if (compiled.name !== binding.contract || !compiled.sizes.has(binding.entrypoint))
          throw Error("Rebuild the generated client for this contract and operation.")
        const bundles = assemble(work, compiled)
        return await session.deploy({ bundles, authority: "locked", inputs: request.inputs, approve })
      } finally { rmSync(work, { recursive: true, force: true }) }
    }
    if (request.action !== "call" || !callId) throw Error("Choose a generated operation or read.")
    return session.call(binding.entrypoint, {
      inputs: request.inputs,
      approve: async quote => {
        sameSource(source, quote.source)
        if (await approveCall(request.address, quote, approve) !== true) return false
        if (approvals.size >= 64) approvals.delete(approvals.keys().next().value)
        approvals.set(callId, quote.transaction)
        return true
      }
    })
  }
}

export function approveCall(address, quote, approve) {
  if (!address || quote.address !== address) throw Error("Wrong contract address. Read the original deployment.")
  return approve(quote)
}
