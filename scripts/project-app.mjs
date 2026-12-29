import { openProject } from "../sdk/node/project.mjs"
import { assemble, cache, client, compile } from "./project-build.ts"
import { mkdirSync, mkdtempSync, rmSync } from "node:fs"
import { join } from "node:path"
import { scratch } from "./project-host.ts"

export function projectHost(project, approve) {
  const session = openProject({ project, client, parameters: cache })
  let approvedTransaction
  return async request => {
    if (request.action === "read") {
      const view = await session.read()
      return { ...view, approvedTransaction }
    }
    if (request.action === "deploy") {
      mkdirSync(scratch, { recursive: true })
      const work = mkdtempSync(join(scratch, "project-app-"))
      try {
        const bundles = assemble(work, await compile(project, work))
        return await session.deploy({ bundles, authority: "locked", inputs: request.inputs, approve })
      } finally { rmSync(work, { recursive: true, force: true }) }
    }
    if (request.action !== "call") throw Error("Choose a generated operation or read.")
    approvedTransaction = undefined
    return session.call(request.operation, {
      inputs: request.inputs,
      approve: async quote => {
        if (await approveCall(request.address, quote, approve) !== true) return false
        approvedTransaction = quote.transaction
        return true
      }
    })
  }
}

export function approveCall(address, quote, approve) {
  if (!address || quote.address !== address) throw Error("Wrong contract address. Read the original deployment.")
  return approve(quote)
}
