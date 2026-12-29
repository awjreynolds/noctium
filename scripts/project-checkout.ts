import { execFileSync } from "node:child_process"
import { join } from "node:path"
import { scripts } from "./project-host.ts"

function metadata(script: string, ...args: string[]) {
  return JSON.parse(execFileSync("python3", ["-B", join(scripts, script), ...args], { encoding: "utf8" }))
}

export const checkoutPins = () => metadata("project_pins.py")
export const checkoutCompiler = (target: string) => metadata("compiler_identity.py", "built", target).compilerDigest
