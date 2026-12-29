import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { lstatSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, renameSync, rmSync, writeFileSync } from "node:fs"
import { homedir, tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { root, runnerPath } from "./project-host.ts"

type Pin = { size: number, sha256: string, url: string }
type Pins = Record<string, Pin>
export const cache = join(homedir(), "Library/Caches/noctium/parameters")

export function checked(file: string, name: string, pin: Pin) {
  const stat = lstatSync(file, { throwIfNoEntry: false })
  if (!stat?.isFile()) throw Error("missing regular parameter file " + file)
  if (stat.size !== pin.size) throw Error("wrong length for " + name + ", expected " + pin.size + " bytes")
  const bytes = readFileSync(file)
  if (bytes.length !== pin.size || createHash("sha256").update(bytes).digest("hex") !== pin.sha256)
    throw Error("parameter digest mismatch for " + name)
  return bytes
}

async function download(pin: Pin, file: string) {
  if (new URL(pin.url).origin !== "https://srs.midnight.network") throw Error("unexpected parameter origin")
  const response = await fetch(pin.url, { redirect: "manual", signal: AbortSignal.timeout(120000) })
  if (response.status !== 200 || !response.body) throw Error("expected HTTP 200, received " + response.status)
  let size = 0
  for await (const bytes of response.body) {
    size += bytes.length
    if (size > pin.size) throw Error("download exceeds " + pin.size + " bytes")
    writeFileSync(file, bytes, { flag: "a", mode: 0o600 })
  }
  if (size !== pin.size) throw Error("wrong length, expected " + pin.size + " bytes")
}

export async function prepare(pins: Pins, destination: string, offline: boolean, source?: string) {
  const missing = Object.entries(pins).filter(([name, pin]) => {
    if (source !== undefined) return true
    const file = join(destination, name)
    if (!lstatSync(file, { throwIfNoEntry: false })) return true
    checked(file, name, pin)
    return false
  })
  if (source === undefined && missing.length) {
    if (offline) throw Error("offline, missing " + missing[0][0] + ". Run noctium parameters import DIR")
    for (const [name, pin] of missing) console.error("Fetching " + name + " (" + pin.size + " bytes) from " + pin.url)
  }
  for (const [name, pin] of missing) {
    const target = join(destination, name)
    mkdirSync(dirname(target), { recursive: true, mode: 0o700 })
    const dir = mkdtempSync(join(dirname(target), ".incoming-"))
    const file = join(dir, "part")
    try {
      if (source === undefined) await download(pin, file)
      else writeFileSync(file, checked(join(source, name), name, pin), { flag: "wx", mode: 0o600 })
      checked(file, name, pin)
      renameSync(file, target)
    } catch (error) {
      throw Error(name + ": " + error.message)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  }
}

async function main([command, action, source, ...extra]: string[]) {
  const pins: Pins = JSON.parse(readFileSync(join(root, "profiles/pins.json"), "utf8")).parameters
  const offline = process.env.NOCTIUM_OFFLINE !== undefined
  if (command === "parameters" && !extra.length &&
      (action === "import" ? source : ["fetch", "check"].includes(action) && source === undefined)) {
    await prepare(pins, cache, offline || action === "check", source)
    console.log("Verified proving parameters in " + cache)
  } else if (command === "prove-one" && action && !source && !extra.length) {
    await prepare(pins, cache, offline)
    const work = mkdtempSync(join(realpathSync(tmpdir()), "noctium-proof-"))
    try {
      for (const [name, pin] of Object.entries(pins)) {
        const file = join(work, name)
        mkdirSync(dirname(file), { recursive: true })
        writeFileSync(file, checked(join(cache, name), name, pin), { flag: "wx" })
      }
      const result = spawnSync(runnerPath, ["prove-one", action], { stdio: "inherit",
        env: { ...process.env, MIDNIGHT_PP: work, MIDNIGHT_PARAM_SOURCE: "file:///unavailable/" } })
      if (result.error) throw result.error
      process.exitCode = result.status ?? 1
    } finally {
      rmSync(work, { recursive: true, force: true })
    }
  } else throw Error("usage: noctium parameters fetch | check | import DIR, or noctium prove-one DIR")
}

if (import.meta.main) main(process.argv.slice(2)).catch(error => {
  console.error("noctium: " + error.message)
  process.exitCode = 1
})
