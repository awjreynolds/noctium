import { client } from "./CheckIn.arrive.js"
import { source } from "./revision.js"
import type { ProjectHost } from "@noctium/sdk"

export async function checkIn(host: ProjectHost, action: "deploy" | "arrive" | "read", address: string) {
  const desk = client.project(host, source)
  if (action === "deploy") return desk.deploy({})
  const current = await desk.read(address)
  if (action === "read" || current.state.visitor !== 0n) return current
  return desk.call(address, { number: 42n }, state => state.visitor === 42n)
}
