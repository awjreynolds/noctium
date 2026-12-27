import { createHash } from "node:crypto"
import { execFileSync } from "node:child_process"
import { existsSync, readFileSync, realpathSync, statSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

export const scripts = import.meta.dirname
export const root = resolve(scripts, "..")
export const release = process.execPath === join(root, "libexec/node")
export const releaseDigest = release ? createHash("sha256").update(readFileSync(join(root, "SHA256SUMS"))).digest("hex") : undefined
export const cli = join(root, release ? "bin/noctium" : ".lake/build/bin/noctium")
export const lean = release ? join(root, "toolchain/bin/lean") : "lean"
export const bin = join(root, release ? "libexec" : "runtime/target/debug")
export const runnerPath = join(bin, "noctium-replay")
export const scratch = release ? realpathSync(tmpdir()) : join(root, "build/experiments")
export const library = () => release ? join(root, "noctium/.lake/build/lib/lean") :
  execFileSync("lake", ["env", "printenv", "LEAN_PATH"], { encoding: "utf8" }).trim()
if (release) {
  delete process.env.LEAN_SYSROOT
  process.env.LEAN_PATH = library()
}

const choices = "Choose who may replace circuits with noctium authority <project> followed by " +
  "'locked' (nobody), '1 <public-key>' (one signer), or '<threshold> <public-key> ...' " +
  "(a committee requiring that many signatures). Use schnorr: followed by 64 lowercase hex digits " +
  "or ecdsa: followed by a compressed public key in lowercase hex. Never supply secrets."
const status = "Declared choice only. Checking the deployed contract requires a chain readback."

function parse([first, ...committee]: string[]) {
  if (first === "locked" && !committee.length) return { choice: "locked", committee, threshold: 1, status,
    cost: "Nobody can replace circuits. The contract may stop working if its proof system version is retired. Plan a migration before deployment." }
  const threshold = Number(first)
  if (!/^[1-9][0-9]{0,9}$/.test(first) || threshold > committee.length ||
      new Set(committee).size !== committee.length ||
      committee.some(key => !/^(schnorr:|ecdsa:0[23])[0-9a-f]{64}$/.test(key))) throw Error(choices)
  const choice = committee.length === 1 ? "one signer" : threshold + " of " + committee.length + " committee members"
  return { choice, committee, threshold, status,
    cost: "Users must trust this authority to replace circuits. Any key replacement voids the report." }
}

export function declaration(project: string) {
  const file = join(project, "authority.txt")
  if (!existsSync(file)) return { choice: "missing", status, cost: choices }
  return parse(readFileSync(file, "utf8").trim().split(/\s+/))
}

export function authority(project: string, words: string[], deploy = false) {
  if (["--help", "-h"].includes(project)) return console.log(choices)
  if (!project) throw Error(choices)
  if (!statSync(join(project, "Contract.lean"), { throwIfNoEntry: false })?.isFile())
    throw Error("Expected a project with Contract.lean")
  if (words.length) {
    parse(words)
    const file = join(project, "authority.txt")
    if (existsSync(file)) throw Error("File exists: " + file)
    writeFileSync(file, words.join(" ") + "\n", { flag: "wx" })
  }
  const row = declaration(project)
  console.log("Declared circuit replacement authority:", row.choice)
  console.log(row.cost)
  console.log(row.status)
  if (!("committee" in row)) {
    if (deploy) throw Error("Deployment refused without an authority choice")
    return
  }
  if (deploy && row.committee.length)
    throw Error("The localnet client only deploys locked contracts. Deployment refused until Rust supports the declared signers.")
  for (const key of row.committee) console.log(key)
}
