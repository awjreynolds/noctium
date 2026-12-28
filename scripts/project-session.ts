import { mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs"
import { join } from "node:path"
import { createInterface } from "node:readline/promises"
import { openProject } from "../sdk/node/project.mjs"
import type { Authority, ProjectView, Quote } from "../sdk/node/project.mjs"
import { assemble, client, compile, installedParameters, networkPins } from "./project-build.ts"
import { scratch } from "./project-host.ts"
import { nodeStatus, startNode, stopNode } from "./project-local-node.mjs"

const INPUTS = 3
const usage = "Usage: noctium node start | stop | status\n" +
  "       noctium deploy [--new] --authority locked | <threshold> <key>...\n" +
  "       noctium call <operation>\n" +
  "       noctium read\n" +
  "Run deploy, call and read in the project directory. Pass inputs as one JSON object on descriptor 3, " +
  "for example: printf '%s' '{\"amount\":\"1\"}' | noctium call mint 3<&0 </dev/tty"

function authorityText({ threshold, committee, counter }: Authority) {
  return (committee.length ? threshold + " of " + committee.join(" ") : "locked") + " at counter " + counter
}

async function approve(quote: Quote) {
  if (!process.stdin.isTTY) throw Error("Approval needs a terminal on standard input. Nothing sent.")
  process.stderr.write(["LOCAL DEVELOPMENT ONLY", "fee account " + quote.account,
    "replacement authority " + authorityText(quote.authority), "transaction " + quote.transaction,
    "DUST cost " + quote.dust + ", cap " + quote.cap].join("\n") + "\n")
  const terminal = createInterface({ input: process.stdin, output: process.stderr })
  try { return await terminal.question("Type yes to send this transaction: ") === "yes" }
  finally { terminal.close() }
}

function print(view: ProjectView) {
  const lines = ["address " + view.address, "authority " + authorityText(view.authority),
    "finalized height " + view.finalized.height,
    ...Object.entries(view.state).map(([field, value]) => field + " " + JSON.stringify(value))]
  console.log(lines.join("\n"))
}

async function node(action: string | undefined) {
  const pins = await networkPins()
  const actions = { start: () => startNode(pins), stop: () => stopNode(), status: () => nodeStatus(pins) }
  if (!action || !Object.hasOwn(actions, action)) throw Error(usage)
  const { state, height } = await actions[action]()
  console.log("node " + state + (height === undefined ? "" : ", finalized height " + height))
}

async function deploy(words: string[], project: string, session: ReturnType<typeof openProject>) {
  const archive = words.includes("--new")
  const [flag, ...authority] = words.filter(word => word !== "--new")
  if (flag !== "--authority" || !authority.length) throw Error(usage)
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "deploy-"))
  try {
    const bundles = assemble(work, await compile(project, work))
    return await session.deploy({ archive, authority: authority.join(" "), bundles, approve, inputs: readFileSync(INPUTS) })
  } finally { rmSync(work, { recursive: true, force: true }) }
}

export async function session([command, ...words]: string[]) {
  if (words.some(word => ["-h", "--help"].includes(word))) return console.log(usage)
  if (command === "node" && words.length === 1) return node(words[0])
  if (command === "node" || (command === "read" && words.length) || (command === "call" && words.length !== 1)) throw Error(usage)
  const project = process.cwd()
  const open = openProject({ project, client, parameters: await installedParameters() })
  if (command === "deploy") print(await deploy(words, project, open))
  else if (command === "call") print(await open.call(words[0]!, { approve, inputs: readFileSync(INPUTS) }))
  else print(await open.read())
}
