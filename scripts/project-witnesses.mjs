import { spawnSync } from "node:child_process"
import { readFileSync, writeFileSync } from "node:fs"
import { pathToFileURL } from "node:url"
import { deserialize, serialize } from "node:v8"

const field = 52435875175126190479447740508185965837690552500527637822603658699938581184513n

function encode(type, value, label) {
  if (type === "Bool" && typeof value === "boolean") return value
  if (type.startsWith("Bytes<") && value instanceof Uint8Array) {
    if (value.length !== Number(type.slice(6, -1))) throw Error(label + " returned the wrong byte length.")
    return { kind: "bytes", values: Array.from(value) }
  }
  if ((type === "Native" || type.startsWith("UIntRange<")) && typeof value === "bigint") {
    const bound = type === "Native" ? field : BigInt(type.slice(10, -1))
    if (value < 0n || value >= bound) throw Error(label + " returned a value outside the range of " + type + ".")
    return String(value)
  }
  throw Error(label + " returned the wrong type for " + type + ".")
}

function decode(type, value) {
  if (type === "Bool") return value
  if (type.startsWith("Bytes<")) return Uint8Array.from(value.values)
  return BigInt(value)
}

async function run() {
  const { file, provider, args } = JSON.parse(readFileSync(0, "utf8"))
  const { name, parameters, operation, capability } = provider
  const module = await import(pathToFileURL(file).href)
  if (!Object.hasOwn(module, name) || typeof module[name] !== "function") process.exit(3)
  const values = Object.fromEntries(parameters.map(({ name, type }) => [name, decode(type, args[name])]))
  const reply = await module[name](values, { operation, capability })
  writeFileSync(3, serialize(reply))
  process.exit(0)
}

if (import.meta.main) {
  setInterval(() => {}, 60000)
  run().catch(() => process.exit(1))
}

function answer(file, provider, args, timeout) {
  const label = "Wallet callback " + provider.name
  const result = spawnSync(process.execPath, [import.meta.filename], {
    input: JSON.stringify({ file, provider, args }), stdio: ["pipe", "ignore", "ignore", "pipe"],
    timeout, killSignal: "SIGKILL", maxBuffer: 1024 * 1024
  })
  if (result.error?.code === "ETIMEDOUT") throw Error(label + " timed out.")
  if (result.status === 3) throw Error(label + " is missing.")
  let reply
  try {
    if (result.status !== 0) throw Error()
    reply = deserialize(result.output[3])
  } catch {
    throw Error(label + " failed.")
  }
  return encode(provider.resultType, reply, label)
}

export function answerWitnesses(calls, operations, file, timeout = 5000) {
  const names = new Set()
  for (const call of calls) {
    const operation = operations.find(op => op.entry.name === call.operation)
    for (const request of call.walletCalls ?? []) {
      const provider = operation.providers?.find(p => p.name === request.name)
      if (!provider) continue
      names.add(provider.name)
      const binding = operation.bindings[request.ordinal]
      if (binding?.name !== provider.name || binding.ordinal !== String(request.ordinal) ||
          binding.resultType !== provider.resultType || binding.inputs.length !== 1 ||
          !Object.hasOwn(call.inputs, binding.inputs[0]))
        throw Error("Wallet callback " + provider.name + " has an invalid input binding.")
      call.inputs[binding.inputs[0]] = answer(file, provider, request.arguments, timeout)
    }
  }
  return [...names]
}
