import { execFileSync } from "node:child_process"
import { join } from "node:path"
import { scripts } from "./project-host.ts"

function metadata(script: string, ...args: string[]) {
  return JSON.parse(execFileSync("python3", ["-B", join(scripts, script), ...args], { encoding: "utf8" }))
}

export function checkout(target: string) {
  return { pins: metadata("project_pins.py"), compilerDigest: metadata("compiler_identity.py", "built", target).compilerDigest }
}
