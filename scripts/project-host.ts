import { createHash } from "node:crypto"
import { execFileSync } from "node:child_process"
import { readFileSync, realpathSync } from "node:fs"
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
  execFileSync("lake", ["env", "printenv", "LEAN_PATH"], { cwd: root, encoding: "utf8" }).trim()
if (release) {
  delete process.env.LEAN_SYSROOT
  process.env.LEAN_PATH = library()
}
