// The files the published package takes from this checkout, as [source, package path].
// The native addon and WASM client are built straight into the staging directory.
export const packageFiles = Object.freeze([
  ["LICENSE", "LICENSE"],
  ["sdk/typescript/README.md", "README.md"],
  ...["index", "binding", "transaction", "transaction-host"].flatMap(module =>
    [".js", ".d.ts"].map(extension => {
      const file = "typescript/dist/" + module + extension
      return ["sdk/" + file, file]
    })),
  ["sdk/node/index.mjs", "node/index.mjs"],
  ...["node", "web"].flatMap(host =>
    ["proof.mjs", "proof.d.mts", "proof-worker.mjs", "transaction.mjs"].map(file =>
      ["sdk/" + host + "/" + file, host + "/" + file]))
])

// Recovery tests lose replies through their own host services. A shipped switch
// that drops one would let an application discard a live transaction's outcome.
const faultSwitch = /(?:drop(?:ped)?|discard(?:ed)?|los[et]|inject)_?(?:submit|submission|ack|reply|fault)/i

/** Refuse a file that carries a fault-injection switch. */
export function refuseFaultSwitch(name, bytes) {
  const found = faultSwitch.exec(bytes.toString("latin1"))
  if (found) throw Error("fault injection switch " + found[0] + " in SDK file " + name)
}
