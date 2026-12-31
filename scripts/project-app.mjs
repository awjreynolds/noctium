import { openProject } from "../sdk/node/project.mjs"
import { assemble, cache, client, compile, profile } from "./project-build.ts"
import { createHash } from "node:crypto"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { buildForComparison, inScratch } from "./project-session.ts"

const digest = file => createHash("sha256").update(readFileSync(file)).digest("hex")
const present = async (project, work) => assemble(work, await compile(project, work))

function sameSource(expected, ...actual) {
  if (!expected || !actual.includes(expected)) throw Error("Restore Contract.lean or rebuild the generated client.")
}

export function projectHost(project, approve, session = openProject({ project, client, parameters: cache }), bundles = present) {
  const approvals = new Map()
  return async request => {
    const { callId, binding, source } = request
    const read = async () => {
      const view = await inScratch(work => session.read({ build: async () =>
        digest(join(project, "Contract.lean")) === source ? buildForComparison(() => bundles(project, work)) : [] }))
      if (view.otherCompiler) throw Error(view.otherCompiler)
      return view
    }
    if (request.action === "read") {
      if (!callId) return read()
      try {
        const view = await read()
        const approvedTransaction = approvals.get(callId)
        approvals.delete(callId)
        return { ...view, approvedTransaction }
      } catch (error) {
        const transaction = approvals.get(callId)
        if (!error.message.startsWith("Unsettled attempt.")) approvals.delete(callId)
        if (transaction) throw Error(error.message + " Transaction " + transaction + ".")
        throw error
      }
    }
    if (binding.profile !== profile) throw Error("Rebuild for the local project profile.")
    if (request.action === "deploy") {
      return inScratch(async work => {
        const compiled = await compile(project, work, copied => sameSource(source, digest(copied)))
        if (compiled.name !== binding.contract || !compiled.sizes.has(binding.entrypoint))
          throw Error("Rebuild the generated client for this contract and operation.")
        const bundles = assemble(work, compiled)
        return session.deploy({ bundles, authority: "locked", inputs: request.inputs, approve })
      })
    }
    if (request.action !== "call" || !callId) throw Error("Choose a generated operation or read.")
    return inScratch(work => session.call(binding.entrypoint, {
      inputs: request.inputs,
      build: () => buildForComparison(() => bundles(project, work)),
      approve: async quote => {
        sameSource(source, quote.source, quote.equalSource)
        if (await approveCall(request.address, quote, approve) !== true) return false
        if (approvals.size >= 64) approvals.delete(approvals.keys().next().value)
        approvals.set(callId, quote.transaction)
        return true
      }
    })).catch(error => {
      const transaction = approvals.get(callId)
      if (transaction) throw Error("Transaction " + transaction + ". " + error.message)
      throw error
    })
  }
}

export function approveCall(address, quote, approve) {
  if (!address || quote.address !== address) throw Error("Wrong contract address. Read the original deployment.")
  return approve(quote)
}
