import { spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, readFileSync, rmSync } from "node:fs"
import { join } from "node:path"
import { createInterface } from "node:readline/promises"
import { openProject, previewLimits } from "../sdk/node/project.mjs"
import type { Authority, Bundles, ProjectView, Quote } from "../sdk/node/project.mjs"
import { assemble, cache, client, compile, installedParameters, networkPins } from "./project-build.ts"
import { scratch } from "./project-host.ts"
import { nodeStatus, startNode, stopNode } from "./project-local-node.mjs"

const INPUTS = 3
const usage = "Usage: noctium node start | stop | status\n" +
  "       noctium deploy [--new] --authority locked | <threshold> <key>...\n" +
  "       noctium preview <operation>\n" +
  "       noctium upgrade --authority 1 dev-owner\n" +
  "       noctium call <operation>\n" +
  "       noctium read\n" +
  "Run deploy, upgrade, preview, call and read in the project directory. Pass inputs as one JSON object on descriptor 3, " +
  "for example: printf '%s' '{\"amount\":\"1\"}' | noctium call mint 3<&0 </dev/tty"

function authorityText({ threshold, committee, counter }: Authority) {
  return (committee.length ? threshold + " of " + committee.join(" ") : "locked (nobody can change this contract)") + " at counter " + counter
}

export function quoteText(quote: Quote) {
  return ["LOCAL DEVELOPMENT ONLY", "fee account " + quote.account,
    ...(quote.changes ?? []).map(row => row.operation + " " + row.priorVerifierSha256 + " -> " + row.nextVerifierSha256),
    ...(quote.changes ? ["Check the meaning of stored values. An expired signature stays valid until the counter changes.",
      "This check compares inputs and answers, not rules. A call that passed before can be refused now."] : []),
    ...(quote.callers?.length ? ["CALLER INTERFACE CHANGED. Check every program that calls this contract.", ...quote.callers] : []),
    "replacement authority " + authorityText(quote.authority), "transaction " + quote.transaction,
    "DUST cost " + quote.dust + ", cap " + quote.cap].join("\n") + "\n"
}

async function approve(quote: Quote) {
  if (!process.stdin.isTTY) throw Error("Approval needs a terminal on standard input. Nothing sent.")
  process.stderr.write(quoteText(quote))
  const terminal = createInterface({ input: process.stdin, output: process.stderr })
  try { return await terminal.question("Type yes to send this transaction: ") === "yes" }
  finally { terminal.close() }
}

function print(view: ProjectView) {
  if (!view.managed) console.error("The node on 127.0.0.1:9944 is not the managed local node. This read did not check its containers.")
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

export async function inScratch<Result>(use: (work: string) => Promise<Result>) {
  mkdirSync(scratch, { recursive: true })
  const work = mkdtempSync(join(scratch, "build-"))
  try { return await use(work) } finally { rmSync(work, { recursive: true, force: true }) }
}

export async function buildForComparison(build: () => Promise<Bundles>) {
  console.error("Contract.lean changed since the deployment. Comparing its build with the deployed contract.")
  try { return await build() } catch (error) {
    console.error(error.message)
    throw error
  }
}

async function change(command: string, words: string[], project: string, session: ReturnType<typeof openProject>) {
  if (command === "upgrade" && words.join(" ") !== "--authority 1 dev-owner") throw Error(usage)
  const archive = words[0] === "--new"
  const [flag, ...authority] = archive ? words.slice(1) : words
  if (flag !== "--authority" || !authority.length) throw Error(usage)
  return inScratch(async work => {
    const bundles = assemble(work, await compile(project, work))
    if (command === "upgrade") return session.upgrade({ authority: authority.join(" "), bundles, approve })
    return session.deploy({ archive, authority: authority.join(" "), bundles, approve, inputs: readFileSync(INPUTS) })
  })
}

function checkNetwork(project: string) {
  const { status, stdout, error } = spawnSync(client, ["--project-network", project], { encoding: "utf8" })
  if (error) throw error
  if (status !== 0) throw Error(stdout ? JSON.parse(stdout).refusal : "The project client cannot check the network file.")
}

type Preview = Awaited<ReturnType<ReturnType<typeof openProject>["preview"]>>

export function previewText({ height, changes, tokens }: Preview) {
  const lines = ["finalized height " + height]
  for (const [field, change] of Object.entries(changes))
    lines.push(field + " " + JSON.stringify(change.before) + " -> " + JSON.stringify(change.after))
  lines.push(...tokens)
  if (lines.length === 1) lines.push("No public changes.")
  return lines.join("\n")
}

export async function session([command, ...words]: string[]) {
  if (words.some(word => ["-h", "--help"].includes(word))) return console.log(usage)
  if (command === "node" && words.length === 1) return node(words[0])
  if (command === "node" || (command === "read" && words.length) || (["call", "preview"].includes(command) && words.length !== 1)) throw Error(usage)
  const project = process.cwd()
  if (command !== "read") checkNetwork(project)
  const open = openProject({ project, client, parameters: ["read", "preview"].includes(command) ? cache : await installedParameters() })
  const present = (work: string) => () => buildForComparison(async () => assemble(work, await compile(project, work)))
  if (command === "deploy" || command === "upgrade") print(await change(command, words, project, open))
  else if (command === "call") print(await inScratch(work => open.call(words[0]!, { approve, inputs: readFileSync(INPUTS), build: present(work) })))
  else if (command === "preview") {
    console.log("Preview only. State can change before a later call. A call needs separate approval.")
    console.log(previewLimits)
    console.log(previewText(await inScratch(work => open.preview(words[0]!, { inputs: readFileSync(INPUTS), build: present(work) }))))
  } else print(await open.read())
}
